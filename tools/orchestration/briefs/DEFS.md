# Definitions brief: the Lean setting of the discrete part (Sections 2–3, Appendix A.1)

You write the Lean definitions every statement of the discrete part of the paper will be built
on: the setting, Assumption (H.1), the solution space, the scheme, the λ-family and the error
estimator. Nothing else in the project can start until they exist, and every later statement
inherits their mistakes, so they must say exactly what the paper says, with every deviation
recorded. You are `claude-author`: you write statements; you do not review them.

Read first, in this order:
1. `tools/orchestration/briefs/COMMON.md` (rules; `$S` is defined there).
2. `tools/orchestration/briefs/DESIGN.md`: the orchestrator's decisions on how the paper is read. They bind
   you. If one turns out to be wrong or unworkable in Lean, do not silently deviate: say so in
   your report with the reason and what you did instead.
3. The readers' digests: `audit/notes/intro.md` (notation), `sec2.md`, `sec3.md`,
   `appA1.md` ("Modelling notes" and "Risks"), and the JSON entries of the definitions
   (`intro.json`, `sec2.json`, `sec3.json`: entries with scope `definition`, with their
   `ambiguities` and `suspect` lists).
4. The paper itself (arXiv v3 LaTeX, path in the common brief): the notation paragraph (lines
   729–834), Section 2 up to the λ-family (835–1165), Proposition 2.1's statement (1203–1280),
   the estimator (1533–1575), Theorems 3.1 and 3.2 (1645–1685, 2095–2134). The digests are
   other readers' restatements: where they and the paper disagree, the paper wins and you
   report the disagreement.
5. The repository's `CLAUDE.md`, and `/home/user/machinechecked/docs/ASSURANCE.md` (what a
   definition claim, a specification and a review are).

## Where you work

- Your own Git worktree: run `tools/orchestration/mkwt defs` once; it prints the directory
  (`/home/user/rsz-wt/defs`, branch `wip/defs`). Edit and build only there. Never touch
  `/home/user/mvfbsde-aposteriori-lean` itself.
- Build with `tools/orchestration/lrun lake build` (the wrapper limits concurrent Lean builds on this
  machine; use it for every `lake`/`lean` command). Mathlib is already built; your modules take
  seconds to minutes. The disk has under 1 GB free: do not copy `.lake`, do not run
  `lake exe cache get`, do not clone anything.
- Commit on `wip/defs` as you go (`git add` + `git commit`; do not push, do not touch other
  branches). The orchestrator merges.

## What to write

Lean modules under `MVFBSDE/` (plain modules, not under `MVFBSDE/PaperSpec` or
`MVFBSDE/Acceptance`, which are for propositions and proofs), imported by `MVFBSDE.lean`.
Suggested split, one idea per file: `Basic` (vectors, matrices, the triple space, squared-L²
quantities), `Wasserstein` (`P_2`, `W_2`, laws), `Setting` (filtration, grid, conditional
expectation at grid times, the driving martingale), `Generator` (the coefficients and the
predicates of DESIGN items 9–11), `SolutionSpace` (`S_N`, `S_N^0`, strong orthogonality,
equality of tuples), `Scheme` (the scheme (2.1), the λ-family (2.3) with its sources, the
notion of solution), `Estimator` (the estimator (3.1), the error quantity on the left of
Proposition 2.1 and Theorems 3.1–3.2).

Requirements:

- **Definitions only.** No theorem of the paper, no long proofs. Prove only what a definition
  needs to typecheck, plus a handful of short sanity lemmas that would catch a wrong definition
  (for example: the estimator of a tuple that solves the scheme with exact initial and terminal
  data is zero; the error quantity of a tuple against itself is zero; the zero tuple lies in the
  solution space; `W_2` of a measure to itself is zero; the conditional-covariance condition in
  dimension one says `E_i[(ΔW_i)²] = τ`). No `sorry`, no `axiom`, no `native_decide`.
- **Mathlib only** (`import Mathlib.…` of specific modules, never `import Mathlib`).
- **Types** (DESIGN item 7). Use `EuclideanSpace ℝ (Fin k)` for `ℝ^k`. For `ℝ^{m×d}`-valued
  quantities (`Z`, `σ`) you need the Frobenius norm and trace inner product with full instances
  (inner product space, Borel σ-algebra, completeness) so that `L²`, conditional expectations
  and laws work: a Euclidean space over the index pairs (`EuclideanSpace ℝ (Fin m × Fin d)`)
  with explicit maps to and from `Matrix` is the expected route; say what you chose and why.
  The triple `θ = (x, y, z)` and the laws on `ℝ^{n+m+md}` must carry the Euclidean product norm
  (a flattened Euclidean space over `Fin n ⊕ Fin m ⊕ (Fin m × Fin d)`, or `WithLp 2` of a
  product), never the sup norm. `audit/notes/substrate.md` has a
  colleague's `#check` output for relevant Mathlib declarations (their survey is still running).
- **`W_2` as printed**: on probability measures with finite second moment, the infimum over
  couplings; state it so that it is evidently the standard definition. Mathlib has none.
- **No junk values that change meaning.** Where Lean totalises an operation (Bochner integral of
  a non-integrable function, division, `sInf` of an empty or unbounded set, `toReal` of `∞`),
  either the definition's hypotheses exclude the junk case or you use the extended-real form
  (DESIGN item 12). MachineChecked warns about each such operation in a statement.
- **Printed and added hypotheses stay separable** (DESIGN items 10, 11, 16): one predicate for
  each item of (H.1) as printed, a separate one for adaptedness, so that a later statement can
  be given with exactly the printed hypotheses or with the added one.
- **Docstrings**: mathlib style, one or two sentences on the mathematical object, citing the
  paper by statement or equation number ("Definition 2.1", "(2.3)", "(H.1)(2)"), in your own
  words. Do not narrate history, proofs or audit status. Lines at most 100 columns. Names in
  `lowerCamelCase`/`UpperCamelCase` per Mathlib; everything inside `namespace MVFBSDE`.
- **Universe and generality**: definitions take the probability space, filtration, dimensions,
  `T`, `N` as parameters (structures or explicit arguments), so that statements can quantify
  over them in the printed order (DESIGN item 15).

## The ledger and the inventory

- Write `audit/READINGS.md` in your worktree: a table with one row per deviation from the
  printed text or per choice among readings: where (statement or equation number and line),
  what the paper prints (in your words), what the Lean says, why, and its kind (R, D or C as in
  DESIGN). Every DESIGN item that touches a definition has a row; so does every further choice
  you had to make. This file is what reviewers will hold the definitions against, so nothing
  may be missing from it.
- In `audit/claims.json` (your worktree's copy), give each inventory entry of scope
  `definition` in Sections 1–3 that your Lean defines its clause:
  `"clauses": [{"name": "definition", "spec": null, "defs": ["MVFBSDE.Name", …]}]`. Change
  nothing else in the inventory. Then run, in the worktree,
  `tools/orchestration/lrun machinechecked check` and fix what it reports about your entries
  (a definition it cannot find, a module missing from `modules` in `machinechecked.toml`). Its
  advisory warnings about source regions are not yours to fix.

## Checks before you report

- `tools/orchestration/lrun lake build` passes with no warnings from your files.
- Re-read each definition against the paper's text once more, adversarially: index ranges,
  which σ-algebra, which norm, almost-sure qualifiers, the direction of every inequality, the
  case conditions on `m` and `n`, every sign in the λ-family, the four terms of the estimator.
- MachineChecked feedback file `$S/rsz/mc-feedback/defs.md`, as the common brief says: in
  particular anything you checked about a definition's meaning by hand that the tool could have
  shown or checked.

Final message (at most 300 words): the modules and the main definitions' names; each place you
departed from DESIGN and why; the open questions for the orchestrator; the result of the build
and of `machinechecked check`.
