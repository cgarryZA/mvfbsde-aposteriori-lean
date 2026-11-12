## Review show hides the sigma-algebra of a bracketed measurability argument
kind: bug
what: `review show` prints `StronglyMeasurable[m] X` and `Measurable[m] f` as `StronglyMeasurable X` / `Measurable f`, dropping the sigma-algebra; reviewers must open the source to see whether adaptedness is to the sub-sigma-algebra.
why: Adaptedness is exactly what a reviewer of a stochastic statement must check; hiding it forces reading the Lean source outside the protocol and can make an adaptedness hypothesis look like plain measurability.
done when: `show` (text and JSON) prints the explicit sigma-algebra argument for `Measurable[...]`, `StronglyMeasurable[...]`, `AEStronglyMeasurable[...]`.
example: `def Adapted' (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) := ∀ n, Measurable[F n] (X n)` is shown as `∀ n, Measurable (X n)`.
context (private, will not be published): reviewing MemL2At, IsGridMartingale, Generator.IsAdapted in Section 3 units.

## Totalisation finding calls Matrix inverse "unresolved"
kind: bug
what: The totalised-operation finding says that for `A⁻¹` on `Matrix (Fin n) (Fin n) ℝ` "Lean finds neither a group nor a field structure, so what 0⁻¹ gives is unresolved". Mathlib defines `Matrix.inv` (nonsingular inverse): it is 0 when the determinant is not a unit.
why: An auditor is told the value is unknown when it is known; the useful message is "A⁻¹ = 0 when det A is not a unit; check that the statement only uses invertible matrices".
done when: the finding recognises `Matrix.inv` (and other `Inv` instances with a documented junk value) and states the junk value.
example: `theorem t (A : Matrix (Fin 2) (Fin 2) ℝ) : ‖A⁻¹ * A‖ ≤ 1` gets "A⁻¹ is 0 when det A is not a unit" instead of "unresolved".
context (private, will not be published): Remark 3.1 clause with (GᵀG)⁻¹Gᵀ.

## Flag clause pairs whose difference is more than the declared correction
kind: enhancement
what: For a "correction" clause that `corrects` another, MachineChecked could diff the two propositions' binders/hypotheses and list every difference (added hypotheses, moved or added quantifiers). I did this by hand and found a correction that added an extra quantified threshold besides the declared hypothesis.
why: A correction should differ from the printed clause only by what it declares; extra differences mean one of the two clauses misstates the paper.
done when: `show` for a corrects-pair lists the structural differences between the two statements (e.g. "added hypothesis H; added `∃ N₀, ∀ N ≥ N₀`").
example: printed `∃ C, ∀ N ≥ 1, P N C`; correction `H → ∃ C, ∃ N₀, ∀ N ≥ N₀, P N C` is reported as differing by `H` and by the threshold `N₀`.
context (private, will not be published): estimator_equivalent_to_error vs its adapted clause.

## Show the quantifier skeleton with the dependency of each existential
kind: enhancement
what: For statements whose content is "a constant depending only on X", a compact view "∀ T L, ∃ C, ∀ dims, ∀ space, … " (which variables each ∃ comes after) would save reading a 30-line elaborated type.
why: Constant-dependence is the main thing to check in estimates; it is easy to misread in a long nested type.
done when: `show --json` gives for each existential the list of universally bound variables in scope.
example: `∀ a, ∃ C, ∀ n, ∃ k, Q` → `C after [a]; k after [a, n]`.
context (private, will not be published): Thms 3.1, 3.2, Remark 3.1 clauses.

## Typo-level differences between a display and an "as printed" clause
kind: enhancement
what: A printed display missing an operator (here an expectation) was silently corrected in a clause labelled "as printed"; nothing in the tool records the correction. A per-clause "reading notes" field shown at `show` time (after lock) would let the author declare such corrections and the reviewer check them.
why: "As printed" should mean literal; silent corrections hide interpretation.
done when: a clause can carry declared deviations from the passage that `show` lists, and `check` warns on an "as printed" clause with undeclared deviations reported by reviewers.
example: passage `f = max_i [|a_i|^2]`, clause `f = max_i E|a_i|^2` declared as "E supplied (typo)".
context (private, will not be published): eq. (3.3).
