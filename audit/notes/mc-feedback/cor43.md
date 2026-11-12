## Mark a printed proof step as "holds without the hypothesis the correction adds"
kind: enhancement
what: When a claim has an "as printed" clause and a corrected clause with an extra hypothesis, there is no way to record that a particular printed proof step (or a lemma used by the corrected proof) holds without that hypothesis. Such a step narrows where the as-printed clause can fail, and the information currently lives only in prose notes.
why: An auditor deciding whether an as-printed clause is false needs to know which links of the proof are hypothesis-free; a structured record would let the tool show the remaining gap.
done when: the inventory accepts, per proof step, a field naming the Lean declaration that proves it and the hypotheses it does not need, and the report lists these beside the as-printed clause.
example: Theorem 7 assumes P; the corrected clause adds Q. Step 2 ("the functional equals the loss") is proved by `foo_eq_loss` with neither P nor Q; the report should show "step 2: holds without Q (foo_eq_loss)".
context (private, will not be published): the estimator of the deep-solver output equals its terminal loss with no hypothesis at all; only the membership and the application of the main theorem need adaptedness.

## Status "undecided" for an as-printed clause with a recorded reason
kind: enhancement
what: An as-printed clause that is neither proved nor refuted has no status beyond the absence of `accept`/`refute`; there is no field for "investigated, undecided, because ...".
why: Without it, a clause nobody has looked at and a clause that was analysed and found hard to decide look the same in the report.
done when: a clause can carry `"undecided": "<reason>"`, shown in the report and counted separately from untouched clauses.
example: Lemma 3 as printed omits measurability; the corrected clause is accepted; the printed one was analysed, no counterexample known, proof would need a missing library: record `"undecided": "needs anticipating calculus"`.
context (private, will not be published): the as-printed Corollary 4.3 and Remark 4.3 clauses (no adaptedness) stay undecided.

## Reuse check: a statement proved for every N while the spec asks for a threshold
kind: enhancement
what: When an acceptance proof discharges an `∃ N₀, ∀ N ≥ N₀` with `N₀ = 0` (or 1), the spec is weaker than what was proved; nothing flags that a stronger statement is available or that the threshold in the spec was the author's addition.
why: Reviewers want to know when a quantifier in the spec is slack, since it may hide a reading choice.
done when: `machinechecked check` (or review) can report, for an accepted clause, that an existential threshold was witnessed by a constant, as an informational note.
example: spec `∃ C, ∃ N₀, ∀ N ≥ N₀, f N ≤ C`, proof `⟨1, 0, ...⟩`: report "threshold witnessed by 0".
context (private, will not be published): the Euler stability of Remark 4.3 holds for every N ≥ 1; the spec has a threshold the remark does not print.

## Docstring number check misreads "N of the journal version"
kind: bug
what: `check` warns that a docstring "cites Corollary 4.5: this version of the paper has no statement numbered 4.5" when the docstring reads "Corollary 4.3 (Corollary 4.5 of the journal version)". The second number explicitly names another printing.
why: Projects that are required to give both numbers get a warning on every such declaration, which buries real misnumberings.
done when: a number qualified by "of the journal version" (or a configurable list of other-printing phrases) is checked against that printing's numbering, or skipped, instead of against the audited version.
example: docstring "Lemma 2.1 (Lemma 2.3 of the journal version)" in a paper whose audited version has no 2.3: no warning.
context (private, will not be published): four warnings on the new Section 4 deep-solver module, plus many pre-existing ones.
