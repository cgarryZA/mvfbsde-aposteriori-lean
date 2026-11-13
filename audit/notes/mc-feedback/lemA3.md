## Record that a claim is established by a route other than its printed proof
kind: enhancement
what: An accepted clause says only that the statement is proved. Nothing records that the paper's own proof has a gap, nor which printed steps were classified (typo, routine, gap, false step) while the claim was settled by a different argument.
why: Readers of an audit want to know whether the printed proof can be trusted, not only the printed statement; today this lives in free-text notes that the tool cannot link to the proof passage.
done when: A clause (or the claim's proof entry) can carry a structured "printed proof: gap at <region>, statement proved by another route" marker that the reader shows beside the proof passage.
example: Lemma 7 of a synthetic paper is accepted via Lemma 5 and Theorem 2; its printed proof drops a cross term at line 120. The reader shows "statement established; printed proof has a gap (line 120)".
context (private, will not be published): Lemma A.3 accepted via Lemma A.2 and the auxiliary processes; printed proof's (A.20) product is a gap.

## Warn when "a constant depending only on X" is quantified after objects it may not depend on
kind: enhancement
what: Whether "C depending only on ε and the constants of Assumption 1" allows dependence on the horizon T (or on dimensions) had to be decided by hand, comparing with the printed proof (which uses max{T,1}).
why: The quantifier position of constants decides whether a statement is nearly vacuous or strong; an audit tool could flag dependence sentences and ask the author to record the reading.
done when: `check` lists claims whose text contains "depending only on" and asks for a recorded reading of the constant's position in each clause.
example: "Then f(x) ≤ C g(x), where C depends only on L." — the tool asks whether C may depend on the domain size used in the proof.
context (private, will not be published): Lemma A.3, C placed after T and the (H.1) constants.

## Reuse of a long proof's internal bounds needs extraction by hand
kind: enhancement
what: To reuse bounds proved inside one long acceptance proof, I copied ~120 lines into a new lemma. A dependency view ("which intermediate facts in proof P are used by claims Q") would help plan such refactors.
why: Formalisations of a paper repeatedly reuse the internal steps of earlier proofs; the tool knows the proof graph.
done when: `machinechecked inspect` can list the `have` steps of a declaration with their statements, so they can be lifted to lemmas.
example: theorem B's proof contains `have h : ‖x - y‖ ≤ E`; a second claim needs exactly h.
context (private, will not be published): `Reliability.errorSq_le_of_stab` internal hdX/hdY/hgap lifted to `LemmaA3.aux_bounds`.
