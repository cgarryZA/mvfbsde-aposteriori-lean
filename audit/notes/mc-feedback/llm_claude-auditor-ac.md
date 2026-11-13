## Elaborated statement text drops explicit sigma-algebra arguments of measurability predicates
kind: bug
what: In `review show --json`, the `text` of a statement, value, structure field or expansion renders `StronglyMeasurable[m] X` (and `Measurable[m] f`) as `StronglyMeasurable X`, losing which sigma-algebra is meant. Only `lean_source` keeps it, and `lean_source` is absent for inductive/structure declarations.
why: Adaptedness is exactly "measurable for the sub-sigma-algebra F_t"; a reviewer cannot tell adaptedness from plain measurability, so a statement that silently uses the ambient sigma-algebra would pass review.
done when: elaborated text shows non-instance measurable-space arguments (e.g. `pp.explicit` for those arguments, or Mathlib's `[m]` notation), and structure fields carry their source.
example: `structure IsAdaptedSeq (F : Filtration ℕ m0) (U : ℕ → Ω → ℝ) : Prop where meas : ∀ i, StronglyMeasurable[F i] (U i)` is shown as `∀ i, StronglyMeasurable (U i)`.
context (private, will not be published): grid martingale and generator adaptedness predicates in the non-uniform partition units.

## `decide ... narrower` requires --detail, not documented in the agent commands
kind: docs
what: `review decide UNIT narrower comparison.md --coverage partial` is refused ("needs --detail"); AGENTS.md documents --detail only for faithful-with-representation-choices / broader / cannot determine.
why: batch reviewers lose a round-trip per problem verdict.
done when: AGENTS.md and REVIEWING.md list which verdicts require --detail (and `review decide --help` says so).
example: `machinechecked review decide def:foo narrower c.md --coverage partial` -> refused.
context (private, will not be published): both specification units.

## One passage serving many definition units: no way to lock a shared reading once
kind: enhancement
what: Twenty units (a structure, its constructor, its fields and two statements) all had the same single passage (a one-sentence footnote), so the same setting had to be rewritten and locked twenty times by script.
why: for prose claims formalised through many auxiliary definitions, a shared reading of the passage, referenced by each unit's short reading, would save time and keep readings consistent.
done when: `review lock` accepts a shared reading file referenced by several units (each still locked separately), or `read` groups units with identical passages.
example: footnote "results also hold on irregular grids" serving `Grid`, `Grid.mk`, `Grid.step`, `schemeOn`, `estimateOn`.
context (private, will not be published): non-uniform footnote units.

## Comparing an analogue against the uniform statement had to be done by hand
kind: enhancement
what: For a "similar results hold for X" claim, the review page shows only the footnote; the uniform statements it generalises (and their constant-dependence remarks) had to be located in the LaTeX by hand.
why: judging an analogue needs the source statement next to it.
done when: a claim's inventory can name related printed statements (e.g. "generalises Theorem 3.1"), and `review read` includes them as context passages.
example: claim "the bound also holds for variable steps" linked to "Theorem 2 (fixed step)".
context (private, will not be published): Theorems 3.1/3.2 and Remark 3.1 read for the footnote.
