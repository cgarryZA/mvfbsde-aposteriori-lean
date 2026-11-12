## Flag a proved negation that the inventory does not name
kind: enhancement
what: a theorem whose type is `¬ <spec>` for a proposition the inventory maps can exist in the
  loaded modules while the clause carries no `refute` field; `check` does not mention it, so the
  claim reads "open" although its printed clause is refuted.
why: an auditor reading the status is told less than the Lean already establishes, and an author
  who adds the refutation may forget the inventory edit.
done when: `check` warns "declaration X has type ¬ S, and S is the spec of clause C, which has no
  refute", with a `--fix` that adds the field.
example: `theorem main_thm : ¬ Spec.main_thm` in `Acceptance/Refutations.lean`, while
  `claims.json` has `{"name": "as printed", "spec": "Spec.main_thm"}` with no `refute`.
context (private, will not be published): found a refutation of the printed Theorem 2.5 clause
  in the Section 2 refutations module, not named in the inventory.

## Say when a proof iterates a statement whose constant is chosen too late
kind: enhancement
what: a printed proof that applies a "there is c₀ after λ₀" statement finitely many times needs
  c₀ uniform in λ₀; the uniformity is often only in a dependence remark. A planning aid could
  list, for each acceptance proof, which clause of each cited claim it actually consumes (main
  conclusion vs dependence clause).
why: a reviewer of the composite theorem must check that the cited clause, not the weaker main
  statement, carries the step; today this is found by reading the Lean by hand.
done when: the audit details of a claim show, per accepted clause, the accepted clauses (or
  non-inventory lemmas) its proof term depends on.
example: `Thm.final` iterates `Prop.step` (∀ a, ∃ c, ...) but the proof uses
  `Prop.step_uniform` (∃ c, ∀ a, ...); the details should show the dependence on the latter.
context (private, will not be published): Theorem 2.5's proof iterates Proposition 2.4; the
  formal proof uses the uniform step length of its dependence clause.

## Docstring numbering check does not know the second printing's numbers
kind: bug
what: docstrings that give both numbers ("Corollary 2.2 of arXiv v3, Corollary 2.5 of the
  journal version") are warned as citing a missing or wrong-kind statement for the second number.
why: the repository rule requiring both numbers produces dozens of false warnings, hiding real ones.
done when: a configured numbering map for a second printing (or a phrase like "of the journal
  version") suppresses the warning for the second number.
example: "Lemma 1.2 of the preprint, Lemma 1.4 of the journal version" warns "no statement 1.4".
context (private, will not be published): every new docstring in the well-posedness module.
