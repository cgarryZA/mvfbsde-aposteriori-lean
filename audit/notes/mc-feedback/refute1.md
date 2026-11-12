## Status wording "refuted as printed" when the refuted clause is not the one named "as printed"
kind: bug
what: A claim whose refuted clause is a variant (for example a second printing) and whose clause named "as printed" is still open gets the status "refuted as printed; other clauses open".
why: The status reads as if the main printed statement were false, which overstates the finding to anyone who reads only the status line.
done when: The status names the refuted clause (or says "a clause refuted") when it is not the clause called "as printed".
example: Claim "Theorem 1" has clauses "as printed" (open) and "second edition" (refute: T1_second). Status today: "refuted as printed; other clauses open"; wanted: "clause 'second edition' refuted; 'as printed' open".
context (private, will not be published): refuting the journal printing of a stability estimate while the arXiv clause stays open.

## Record that a counterexample lies in the paper's standing class
kind: enhancement
what: A refutation is checked only against the Lean proposition. Nothing records or checks that the counterexample meets standing assumptions the paper makes in prose but the Lean statement leaves out (complete probability space, right-continuous filtration, measurability of coefficients).
why: A Lean statement that quantifies over a wider class than the paper can be refuted by an instance the paper excludes; the refutation is then of the formalisation, not of the paper.
done when: A refute clause can name "class" obligations (Lean predicates the counterexample instance must satisfy, e.g. `IsRightContinuous 𝓕`, `μ.IsComplete`), and `check` reports each as proved or missing before calling the claim refuted.
example: Spec `∀ (Ω) (𝓕 : Filtration ℝ _), P Ω 𝓕` refuted with an `𝓕` that is not right-continuous; the inventory lists `class = ["Filtration.IsRightContinuous"]` and check demands a theorem `refute_class : (c).𝓕.IsRightContinuous` about the instance.
context (private, will not be published): the orchestrator required the usual conditions for every refutation; done by hand for one and found infeasible quickly for another.

## Flag quantifier order that forces infinite constructions in a refutation
kind: enhancement
what: Deciding whether a finite counterexample can exist needed a hand analysis of quantifier order (space and filtration fixed before an `∃ N₀, ∀ N ≥ N₀`), which rules out finite spaces.
why: Planning a refutation without seeing this wastes effort on settings that cannot work.
done when: `inspect` of a proposition lists, for each negated universal block, which bound variables the counterexample must fix before the threshold (here: "Ω, 𝓕 fixed before N₀: an instance must work for unboundedly many N").
example: `def S := ∀ (Ω : Type) (F : Filt Ω), ∃ N₀, ∀ N ≥ N₀, Q Ω F N`; its negation needs one `(Ω, F)` with `Q` failing for infinitely many `N`.
context (private, will not be published): refuting a stability estimate whose driving martingale must exist for all large grid sizes.
