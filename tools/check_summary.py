#!/usr/bin/env python3
"""Summarise `machinechecked check --json` as a Markdown table of statement numbers and statuses.

  python3 tools/check_summary.py check.json

Only numbers, statuses and the names of linked Lean declarations are printed: no text of the paper.
"""
import collections
import json
import sys

data = json.load(open(sys.argv[1]))
claims = data.get("claims", [])
counts = collections.Counter(c.get("status", "?") for c in claims)
print(f"## MachineChecked {data.get('version', '')}: {len(claims)} statements\n")
for status, n in counts.most_common():
    print(f"- {n} × {status}")
print("\n| Statement | Status | Lean |\n|---|---|---|")
for c in claims:
    links = ", ".join(f"`{link.get('name')}`" for link in c.get("links", []))
    print(f"| {c.get('number', '?')} | {c.get('status', '?')} | {links} |")
if data.get("error"):
    print(f"\n**Error:** {data['error']}")
