## Docstring number check ignores a declared second numbering
kind: bug
what: The docstring check warns "cites Theorem 4.3: the paper's 4.3 is Corollary 4.3" for docstrings that cite a statement in both printings ("Theorem 4.2 of the preprint, Theorem 4.3 of the journal version"), which project rules require. A number given explicitly as the journal's is checked against the preprint's numbering.
why: The real numbering mistakes are lost among dozens of false warnings on every declaration that follows the two-number convention.
done when: A project can declare a second numbering (a map, or a phrase like "of the journal version"), and numbers cited in that context are checked against it, not against the audited version.
example: Docstring "Lemma 2.1 (Lemma 3.4 of the journal version)" in a paper whose preprint has no Lemma 3.4 gives a warning today.
context (private, will not be published): every Section 4 declaration of this project gets the warning.

## Show what a proved clause still lacks before it counts
kind: enhancement
what: After an `accept` theorem is added and checks, the claim still reads "formal: open" (as an earlier proved clause of the same section does), and the list of reasons is buried among hundreds of findings. A per-claim summary is missing: "proved; open because: proposition X not reviewed, definition Y not reviewed".
why: An author cannot tell from the status line whether a proof landed, or what has to happen next.
done when: `check` (or `check --claim ID`) prints, for each claim, its clauses with proved/refuted state and the remaining blocking obligations.
example: Claim `P:thm:main`, clause "corrected" accepted by `Acc.main`, status "formal: open", reason "spec `Spec.main` has no current review".
context (private, will not be published): Theorem 4.2's four corrected clauses, after this commit.

## Classify printed proof steps in the inventory
kind: enhancement
what: Proof-step entries (`proof-step` scope) have no field for a classification (typo, routine omission, justified formally, gap, false step with counterexample) or a link to the declaration that confirms or refutes the step. The classification went into a free-form note file by hand.
why: Step verdicts are what a reader of the audit most wants to see beside the paper; a note file is not shown with the passage and is not checked.
done when: A proof-step entry can carry a verdict from a fixed list and optional Lean declarations (a lemma that proves the step, or a refutation of its intermediate claim), shown by the reader next to the step.
example: Step `P:proof:main-step-3` gets verdict "false step", refutation `Acc.step3_counterexample`.
context (private, will not be published): the summarizing step of Theorem 4.2's proof, false because terminal values are not in the error measure.

## Proof routes that differ from the printed one
kind: enhancement
what: Nothing records that an accepted proof takes a route other than the printed one (here: one bound through an efficiency theorem instead of the printed residual estimates), nor which other accepted claims it depends on.
why: A reviewer checking the paper's argument needs to know whether the Lean proof follows it; the dependency of one claim's proof on others is the audit's real dependency graph.
done when: `check` derives, for each accepted clause, the accepted claims its proof uses (from the declaration graph) and shows them; a clause can be tagged "printed route" or "other route".
example: `Acc.main` uses `Acc.lemma2` and `Acc.prop1`; the printed proof cites only `lemma2`.
context (private, will not be published): Theorem 4.2's corrected bound of the estimator uses Theorem 3.1 and Proposition 4.1.
