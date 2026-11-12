## Docstring number check flags a second printing's numbers given in parentheses
kind: bug
what: The docstring check warns "cites Remark 3.3: this version of the paper has no statement numbered 3.3" when a docstring says "Remark 3.1 (Remark 3.3 of the journal version)", as a project rule asks. Every declaration that follows the rule gets one or two warnings.
why: Real problems drown among hundreds of false warnings. A project that maps statement numbers between printings (arXiv and journal) cannot follow its own citation rule without noise.
done when: A citation marked as belonging to another named version ("of the journal version", or a pattern set in the config), or listed in a declared number map, is checked against that map or skipped, not against the primary version.
example: The docstring "Lemma 2.1 (Lemma 2.4 of the published version)" in a project whose config maps published 2.4 to preprint 2.1 gives no warning.
context (private, will not be published): about 670 warnings in check, many of this kind; my 12 new declarations added about 20 more.

## Uniformity clauses: check the quantifier order and derive the pointwise statement
kind: enhancement
what: A remark that a constant "depends only on" listed quantities is stated as a clause that moves `∃ C` before the other binders. Nothing checks that such a clause is the base clause with `∃ C` moved earlier, or that it implies the base clause. I proved the implication by hand to derive a refutation of the uniform printed clause from the refutation of the base one.
why: These clauses are long copies of the base statement with one binder moved. A reviewer must compare them by eye, and the implication "uniform ⇒ pointwise" is mechanical.
done when: An inventory field (e.g. "uniform_of": "<clause>") makes check verify that the clause's proposition is the base one with the existential moved forward. It then reports the base clause as established when the uniform one is, and the uniform one as refuted when the base one is.
example: "∀ a, ∃ C, ∀ n x, P C n x" declared uniform_of "∀ n a x, ∃ C, P C n x": check confirms the shape and links the two.
context (private, will not be published): Remark 3.1 clauses for Prop 4.1, Thm 4.2, Cor 4.3, written by a script from the base statements.

## Show the structural difference between two clauses' propositions
kind: enhancement
what: To write and check the "with adapted coefficients" and "uniform" variants I compared propositions textually with a script. A clause usually differs from its sibling by one added hypothesis, one moved quantifier or one dropped conjunct.
why: Reviewers of a corrected clause need exactly that difference, and reading two 30-line propositions side by side is error-prone.
done when: The reader or check output shows, for clauses linked by "corrects" (or any two named propositions), a binder-level diff: added and removed hypotheses, moved quantifiers, changed conclusion conjuncts.
example: Spec A is "∀ x, H x → ∃ C, B C x"; Spec B is "∀ x, H x → K x → ∃ C, B C x". The diff shows "+ hypothesis K x".
context (private, will not be published): six new PaperSpec propositions generated from existing ones.

## Line citations in a readings ledger are not checked against the source
kind: enhancement
what: A readings row cites lines for a hypothesis that is about 29 lines away from where the source MachineChecked reads has it. I found this by grepping the source.
why: Line citations are how reviewers find the passage. Stale ones mislead silently, and the tool already pins passages by digest.
done when: check (or a lint) resolves "l. N–M" citations in configured audit files against the pinned source. It warns when the cited lines are comments or blank, or do not contain the label or environment the row names.
example: A row cites "Assumption 2, l. 100–108", but `\begin{Assumption}` of that label is at l. 129: warning.
context (private, will not be published): READINGS row 52 cites (H.2) at l. 2389–2397; the source has it at l. 2418–2425. Not fixed by me (not my row).

## A witness for a statement uniform over dimensions shows one dimension only
kind: docs
what: For a statement "∃ C, ∀ dimensions, hypotheses → bound", the witness exhibits the hypotheses in one dimension. The guide does not say whether that is enough, or whether a family of instances (one per dimension) is expected.
why: Authors guess, and reviewers cannot tell whether non-vacuity has been shown in the sense intended.
done when: ASSURANCE.md says what a witness must show for propositions whose hypotheses come after an existential constant and range over a parameter, and check reports which reading a witness meets.
example: "∃ C, ∀ n, H n → B C n" witnessed by H 1 alone, versus by ∀ n, H n.
context (private, will not be published): the six Remark 3.1 Section 4 witnesses are in dimension one.
