## Docstring citations of a second printing's statement numbers
kind: enhancement
what: The paper-reference check reads every statement number in a docstring as a number of the audited version. A docstring that also cites the journal numbering ("Lemma 2.6 of the journal version") gets "absent" or "other-kind" warnings, and a journal number that happens to exist in the audited version for a different statement passes silently.
why: Projects that audit one version but must name both numberings get false warnings, and the one dangerous case (a number naming another statement in the audited version) is the one not flagged.
done when: A paper can declare an alternative numbering (a map from the audited numbers to another printing's) and a qualifier phrase; qualified citations are checked against that map, and a mismatch is reported.
example: Audited preprint: Proposition 2.1 (stability), Proposition 2.4 (continuation). Journal: stability is Proposition 2.4. A docstring "Proposition 2.1 of the preprint, Proposition 2.4 of the journal version" is accepted only because the preprint happens to have a Proposition 2.4.
context (private, will not be published): Section 2 statements cite arXiv v3 and journal numbers as the repository rules require; 9 warnings, and the stab_exp docstring passes unflagged.

## Show what a correcting clause changes against the clause it corrects
kind: enhancement
what: Clauses "as printed" and "with added hypothesis" (or two printings differing in one term) are long propositions that differ in one hypothesis or one subterm. I compared them by hand to make sure nothing else differs.
why: A correction that silently changes a second place is exactly what a reviewer must catch; a structural diff of the two elaborated propositions would make it mechanical.
done when: `check` (and the reader) show, for each clause with `corrects`, the binders and subterms added, removed or changed relative to the corrected clause, and warn when more than the declared change differs.
example: `thm_bound` vs `thm_bound_adapted`: the second should add `IsAdapted f` and nothing else; the diff shows exactly that hypothesis.
context (private, will not be published): Proposition 2.1 has three clauses (proof's drift term, adapted, journal's drift term); Propositions 2.4 and Theorem 2.5 have adapted variants.

## Check that a "dependence of the constants" clause is the printed clause with quantifiers moved
kind: enhancement
what: A claim about what a constant depends on is stated as a further proposition with the existential moved before the data it does not depend on. Nothing checks that, apart from the quantifier prefix, it is the printed clause.
why: The uniform-order clause is easy to get subtly different from the printed one (a dropped hypothesis, a different conclusion).
done when: A clause can declare `reorders: "<clause>"`, and `check` verifies the two have the same matrix and the same binders up to the declared movement of quantifiers.
example: `∀ a, P a → ∃ c, ∀ x, Q a c x` vs `∃ c, ∀ a, P a → ∀ x, Q a c x`.
context (private, will not be published): Proposition 2.4's c₀ "depending only on T, L, G, α, β₁, β₂".

## The totalised warning on a square root ignores nonnegativity through a definition
kind: enhancement
what: `Real.sqrt (stepSize T N)` gets a totalised warning although `0 < T` and `1 ≤ N` are premises and `stepSize T N = T / N`; the probe does not see the argument's sign through a project definition.
why: Warnings that can be discharged by premises plus a one-line lemma stay open and must be explained by hand in every account.
done when: A warning's condition can be discharged by citing a project lemma (e.g. `0 < T → 0 < N → 0 < stepSize T N`) that the probe checks applies to the premises in scope.
example: `∀ T, 0 < T → ∀ N, 1 ≤ N → ... Real.sqrt (step T N) ...` with `lemma step_pos`.
context (private, will not be published): the Bernoulli clauses of Remark 2.1.

## Guidance for a statement that refers to another statement's existential constant
kind: docs
what: A printed hypothesis "let N₀ be the number of Proposition 2.1" refers to a witness of another claim's existential. ASSURANCE gives no guidance (restate the other conclusion as a predicate and quantify over all its witnesses, or assert a fresh existential and record the under-claim).
why: The two readings differ in strength, and the strong one is vacuous where the other claim fails; authors choose ad hoc.
done when: ASSURANCE has a section on cross-references to constants with both options, their trade-off and how to record the choice.
example: "Let C be the constant of Theorem 1. Then for all x ≥ C, ...".
context (private, will not be published): Proposition 2.4's N₀; I took the fresh existential.

## Existential claims are not checked for degenerate satisfaction
kind: enhancement
what: An existential claim ("there is a setting where X may fail") gets no witness obligation, rightly, but nothing flags that it could be satisfied by a degenerate instance (dimension 0, an empty index range). I added positivity of the dimensions by hand.
why: An existential satisfied only at a junk instance is as uninformative as a vacuous universal.
done when: For an existential proposition `check` lists the ℕ-valued or type-valued existential binders without a positivity or nonemptiness constraint, as a warning.
example: `∃ d : ℕ, ∃ v : Fin d → ℝ, ¬ ∃ i, v i = 0` holds at `d = 0`.
context (private, will not be published): Remark 2.1, no predictable representation property.
