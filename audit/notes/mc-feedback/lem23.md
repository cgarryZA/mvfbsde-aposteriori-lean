## Report hypotheses of a statement that its accepted proof never uses
kind: enhancement
what: When an acceptance theorem is kernel-checked, nothing tells the auditor which hypotheses of
the specification the proof actually consumed. I found by hand that a full-rank hypothesis and
a case split of the printed proof were unnecessary.
why: An unused hypothesis is either harmless over-assumption by the paper or a sign that the
Lean statement lost the place where it matters; both are worth a reviewer's attention.
done when: `check` (or a `proof report` command) lists, per accepted clause, the binders of the
specification that the proof term does not depend on (e.g. by re-elaborating the proof with
each hypothesis cleared, or by inspecting the term).
example: `def spec : Prop := ∀ (x : ℝ), 0 < x → Even 4 → x ^ 2 ≥ 0`, accepted by a proof that
never uses `0 < x` or `Even 4`: report "unused: 0 < x, Even 4".
context (private, will not be published): Lemma 2.3's proof does not need G of full rank.

## Map printed proof steps to the Lean lemmas that carry them
kind: enhancement
what: I wrote a table by hand from the inventory's `proof-step` units of a proof to the Lean
lemmas that discharge each step, and a classification of each step (typo, routine omission,
gap, false step).
why: Reviewers of proof steps and of formal proofs need this correspondence; kept in prose it
drifts from the code.
done when: a proof-step unit can carry `lean = ["Decl.name", ...]` and a `finding` kind, and
`check` verifies the names exist and renders the table.
example: unit `step:main:induction` with `lean = ["Foo.bar_succ"]`, finding `routine-omission`.
context (private, will not be published): audit/notes/lem23-proof.md.

## A proof that departs from the printed route
kind: docs
what: There is no guidance on how to record that a formal proof uses a different route than
the printed one (here no reduction to a square system), so that some printed steps carry no
Lean lemma.
why: A reviewer of the proof steps should know which printed steps were checked by the
formalisation and which were bypassed and remain checked by reading only.
done when: ASSURANCE.md says how bypassed steps are marked and `check` reports them separately
from formalised ones.
example: printed proof splits into cases A and B; Lean proves both at once; steps of case B
show "bypassed".
context (private, will not be published): Lemma 2.3, case m >= n.
