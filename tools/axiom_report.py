#!/usr/bin/env python3
"""Write audit/axioms.md: the axioms each declaration named in audit/claims.json depends on.

Every `accept`, `refute` and `witness` declaration of every clause of the inventory is passed
to `#print axioms` in a Lean file that imports the two library roots; the file is written to a
temporary directory and run with `lake env lean --json` from the repository root, so the
libraries must be built first. The exit status is 1 when a declaration depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` included) or cannot be found,
and 2 when Lean's output cannot be read.

Run from anywhere in the repository (through `tools/orchestration/lrun` on a shared machine):

    python3 tools/axiom_report.py
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CLAIMS = ROOT / "audit" / "claims.json"
REPORT = ROOT / "audit" / "axioms.md"
LIBRARY_ROOTS = ("MVFBSDE", "MVFBSDEContinuous")
ROLES = ("accept", "refute", "witness")
STANDARD = ("propext", "Classical.choice", "Quot.sound")
COMMAND = "tools/orchestration/lrun python3 tools/axiom_report.py"

DEPENDS = re.compile(r"^'(?P<name>.+)' depends on axioms: \[(?P<axioms>.*)\]$", re.S)
NO_AXIOMS = re.compile(r"^'(?P<name>.+)' does not depend on any axioms$", re.S)


def git(*args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=ROOT, check=True, capture_output=True, text=True
    ).stdout.strip()


def rows_from_inventory() -> list[tuple[str, str, str, str]]:
    """(claim id, clause name, role, declaration) for each declaration, in inventory order."""
    data = json.loads(CLAIMS.read_text(encoding="utf-8"))
    rows = []
    for claim in data["claims"]:
        for clause in claim.get("clauses", []):
            for role in ROLES:
                name = clause.get(role)
                if name:
                    rows.append((claim["id"], clause.get("name", ""), role, name))
            for lemma in clause.get("class_lemmas") or []:
                if lemma.get("theorem"):
                    rows.append((claim["id"], clause.get("name", ""), "setting", lemma["theorem"]))
            for cover in clause.get("refutation_covers") or []:
                if cover.get("theorem"):
                    rows.append((claim["id"], clause.get("name", ""), "covers", cover["theorem"]))
    settings = ROOT / "audit" / "verify" / "refutation-settings.json"
    if settings.exists():
        seen = {r[3] for r in rows}
        for refutation, entry in json.loads(settings.read_text(encoding="utf-8")).items():
            for key, name in entry.items():
                if key != "note" and name and name not in seen:
                    seen.add(name)
                    rows.append(("audit/verify/refutation-settings.json",
                                 refutation.rsplit(".", 1)[-1], "setting", name))
    return rows


def run_lean(names: list[str]) -> dict[str, list[str] | None]:
    """Map each name to its axioms, or to None when Lean reports no axiom list for it."""
    header = "".join(f"import {root}\n" for root in LIBRARY_ROOTS)
    first = header.count("\n") + 1
    body = "".join(f"#print axioms {name}\n" for name in names)
    line_of = {first + i: name for i, name in enumerate(names)}
    result: dict[str, list[str] | None] = {name: None for name in names}
    with tempfile.TemporaryDirectory(prefix="axiom-report-") as tmp:
        path = Path(tmp) / "AxiomReport.lean"
        path.write_text(header + body, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", "--json", str(path)],
            cwd=ROOT, capture_output=True, text=True,
        )
    errors: list[tuple[int | None, str]] = []
    for raw in proc.stdout.splitlines():
        raw = raw.strip()
        if not raw.startswith("{"):
            continue
        try:
            msg = json.loads(raw)
        except json.JSONDecodeError:
            continue
        line = msg.get("pos", {}).get("line")
        text = msg.get("data", "").strip()
        name = line_of.get(line)
        if msg.get("severity") == "error":
            errors.append((line, text))
            continue
        if name is None:
            continue
        if m := DEPENDS.match(text):
            if m["name"] == name:
                result[name] = [a.strip() for a in m["axioms"].split(",") if a.strip()]
        elif m := NO_AXIOMS.match(text):
            if m["name"] == name:
                result[name] = []
    for line, text in errors:
        print(f"Lean error at line {line}: {text}", file=sys.stderr)
    # An error outside the `#print axioms` lines (a failed import, say) leaves the report
    # meaningless; errors on those lines are unknown names, reported as not found.
    if any(line not in line_of for line, _ in errors) or (proc.returncode != 0 and not errors):
        print(proc.stderr, file=sys.stderr)
        sys.exit(2)
    return result


def toolchain_and_mathlib() -> tuple[str, str]:
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(
        (p.get("rev", "?") for p in manifest.get("packages", []) if p.get("name") == "mathlib"),
        "?",
    )
    return toolchain, mathlib


def cell(text: str) -> str:
    return text.replace("|", "\\|")


def main() -> int:
    rows = rows_from_inventory()
    names = list(dict.fromkeys(name for *_, name in rows))
    axioms = run_lean(names)

    commit = git("rev-parse", "HEAD")
    dirty = git("status", "--porcelain", "--", "*.lean", "lakefile.toml", "lake-manifest.json",
                "lean-toolchain", "audit/claims.json")
    toolchain, mathlib = toolchain_and_mathlib()

    def outside(name: str) -> list[str] | None:
        found = axioms[name]
        return None if found is None else [a for a in found if a not in STANDARD]

    missing = [n for n in names if axioms[n] is None]
    nonstandard = [n for n in names if axioms[n] is not None and outside(n)]
    by_role = {role: sum(1 for r in rows if r[2] == role) for role in ROLES}
    extra = sum(1 for r in rows if r[2] in ("setting", "covers"))

    summary = (
        f"**Summary:** {len(rows)} rows ({by_role['accept']} accept, {by_role['refute']} refute, "
        f"{by_role['witness']} witness, {extra} setting theorems and covered readings), "
        f"{len(names)} distinct declarations; "
        f"{len(names) - len(missing) - len(nonstandard)} depend on no axiom outside "
        f"{', '.join(f'`{a}`' for a in STANDARD)}, {len(nonstandard)} depend on another axiom, "
        f"{len(missing)} not found."
    )
    lines = [
        "# Axioms of the declarations named in the inventory",
        "",
        "Generated by `tools/axiom_report.py`; do not edit by hand. For every `accept`, `refute`",
        "and `witness` declaration of `audit/claims.json`, and every theorem named in a clause's",
        "`class_lemmas` (the setting of a counterexample) or `refutation_covers`, the axioms",
        "`#print axioms` reports.",
        "This certifies the logical trust base only, not that a statement says what the paper",
        "says.",
        "",
        f"- Commit: `{commit}`" + (" (with uncommitted changes to Lean inputs)" if dirty else ""),
        f"- Lean toolchain: `{toolchain}`",
        f"- Mathlib revision: `{mathlib}`",
        f"- Regenerate (after `tools/orchestration/lrun lake build`): `{COMMAND}`",
        "",
        summary,
        "",
    ]
    if nonstandard or missing:
        lines.append("**Outside the standard axioms:**")
        lines.append("")
        for n in nonstandard:
            lines.append(f"- `{n}`: {', '.join(f'`{a}`' for a in outside(n))}")
        for n in missing:
            lines.append(f"- `{n}`: not found")
        lines.append("")
    lines += [
        "| Claim | Clause | Role | Declaration | Axioms |",
        "|---|---|---|---|---|",
    ]
    for claim, clause, role, name in rows:
        found = axioms[name]
        if found is None:
            ax = "**not found**"
        elif not found:
            ax = "none"
        else:
            ax = ", ".join(f"**`{a}`**" if a not in STANDARD else f"`{a}`" for a in found)
        lines.append(f"| `{cell(claim)}` | {cell(clause)} | {role} | `{cell(name)}` | {ax} |")
    REPORT.write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(summary)
    for n in nonstandard:
        print(f"outside the standard axioms: {n}: {', '.join(outside(n))}", file=sys.stderr)
    for n in missing:
        print(f"not found: {n}", file=sys.stderr)
    return 1 if (nonstandard or missing) else 0


if __name__ == "__main__":
    sys.exit(main())
