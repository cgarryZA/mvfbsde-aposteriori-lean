## Docstring reference check flags a second version's number that the project requires
kind: bug
what: The paper-reference warning reports "cites Remark 3.3: this version of the paper has no statement numbered 3.3" for a docstring that reads "Remark 3.1 (Remark 3.3 of the journal version)". The citation of the other printing is deliberate and required by the project's conventions.
why: Projects that audit one printing but must name the published numbering get a warning on every such docstring; real misnumberings drown in them.
done when: a number qualified by a configured alternate version (e.g. a `[[paper]]` field `alternate_numbering = { name = "journal version", map = {...} }`) is checked against that map instead of being reported absent, or at least not reported.
example: `/-- Lemma 2.1 (Lemma 4.2 of the published version): ... -/` in a project auditing the preprint, where the preprint has no Lemma 4.2.
context (private, will not be published): Remark 3.1 of arXiv v3 is Remark 3.3 of the journal; CLAUDE.md asks for both numbers.

## Record what a pending witness must satisfy
kind: enhancement
what: When a clause has hypotheses but no witness yet, check reports "no witness that they can be met (h1 : ...; …)" and nothing more. There is no field to record that a witness is deliberately deferred and which hypotheses (and which objects, e.g. "a solution of the equation must exist") it must meet.
why: Witness work is often handed to another agent once a concrete model exists; the requirements live in prose reports that are lost between sessions.
done when: a clause can carry `witness_pending = "<requirements>"` (or similar), check lists it as a pending obligation with that text, and the full hypothesis list is printed rather than truncated with "…".
example: clause `{"name": "as printed", "spec": "Foo.bound", "witness_pending": "a measure space with a nonconstant martingale and a solution of (3)"}`.
context (private, will not be published): eight Section 3 propositions are without witnesses by design; the requirements are in the author's account.

## Recognise a junk value guarded by a hypothesis further down the binder list
kind: enhancement
what: The `totalised` warning on a matrix inverse `(Aᵀ * A)⁻¹` is raised although every instance where `Aᵀ * A` is singular is excluded by a later hypothesis (full rank inside an assumption structure). The guard comes after the junk term in the binder order, so the term is evaluated but cannot decide the claim.
why: The author has to argue the harmlessness by hand in prose; a reviewer has no tool support for the argument.
done when: check either recognises that a later hypothesis implies the guard (e.g. via a user-supplied lemma `rank A = k → IsUnit (Aᵀ * A).det` named in the clause), or lets the author attach a dismissal that cites such a lemma, shown beside the warning.
example: `∀ A, ‖(Aᵀ * A)⁻¹ * Aᵀ‖ = κ → FullRank A → P A` where `FullRank A` is part of a structure hypothesis.
context (private, will not be published): Remark 3.1's norm hypotheses on (G^*G)^{-1}G^*, with full rank in AssumptionH1.

## Show how a corrected clause differs from the printed one
kind: enhancement
what: For a claim with an "as printed" clause and a `corrects` clause, I compared the two propositions by hand to check they differ only by the intended added hypothesis (and, for one claim, by an added "∃ N₀, ∀ N ≥ N₀").
why: A corrected clause that silently drifts in another place (an extra hypothesis, a moved quantifier) is a statement change a reviewer should see at once.
done when: the reader and `check --json` show, for each `corrects` pair, a structural diff of the two propositions (binders added, removed or moved; conclusion changes).
example: printed `∀ x, P x → Q x`, corrected `∀ x, P x → R x → Q x`: diff "added hypothesis R x after P x".
context (private, will not be published): five Section 3 claims have printed/adapted pairs.

## Attach a definition made for a claim to the passage that defines it
kind: enhancement
what: A statement needed a new definition encoding a displayed formula elsewhere in the paper (an inventory entry of scope `definition` with no clauses). Check reports only "the definition X has no current review"; it does not suggest which inventory entry the definition belongs to, and the author of the statement may not own that entry.
why: Without a passage the definition cannot be reviewed against the paper, so every statement using it stays unreviewable.
done when: check reports definitions used by specs that are mapped to no `definition` clause, and suggests candidate entries (e.g. by the label cited in the definition's docstring).
example: `def introRisk` whose docstring cites "(1.4)"; the inventory has `eq:risk` of scope `definition` with no clauses; check suggests adding `{"name": "definition", "defs": ["introRisk"]}` there.
context (private, will not be published): `MVFBSDE.introEstimator` encodes (1.2), entry RSZ:eq:error_estimator_intro, which is not mine to edit.
