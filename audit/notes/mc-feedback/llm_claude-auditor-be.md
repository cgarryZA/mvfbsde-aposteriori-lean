## Statement text hides the type of numeric literals in exponents
kind: enhancement
what: `review show` prints a statement's text with Lean's default pretty-printer, so `x ^ (1 / 2)` appears without its type. Whether the exponent is a real 1/2 (a square root) or the natural number 1/2 = 0 (so `x ^ 0 = 1`) cannot be read from the text; I had to walk the JSON expression tree to find that the division was in ℝ.
why: a natural-number literal in an exponent or a division silently turns a Hölder or rate hypothesis into a triviality; a reviewer comparing text with the paper cannot see it.
done when: the statement text (or a warning beside it) shows the type of every numeric literal whose type is not forced by its neighbours, e.g. `(1 / 2 : ℝ)`, and flags natural-number division in a position of real type.
example: a synthetic `theorem holder (h : ∀ t s, |u t - u s| ≤ K * |t - s| ^ (1 / 2)) : …` prints identically whether the exponent is `ℕ` or `ℝ`.
context (private, will not be published): reviewing a remark's decoupling-field hypothesis (1/2-Hölder in time).

## No view of which printed inequalities a multi-part statement keeps
kind: enhancement
what: a printed theorem with several displayed inequalities (and a "moreover" variant of each) is stated in Lean as a conjunction; to see which printed inequalities are present and which were dropped, I matched conjuncts to displays by hand.
why: a dropped conjunct is a narrowing (or a correction of a false printed part) that is easy to miss when the conjunction is long.
done when: `review show` lists, for a statement whose passage has several numbered displays, each display with the conjunct(s) that mention its quantities, and the displays with none.
example: synthetic "Theorem 2. (a) A ≤ B; (b) B ≤ A; moreover both hold with A' in place of A", Lean states `A ≤ B ∧ A' ≤ B ∧ B ≤ A'`; the view should show (b) as unmatched.
context (private, will not be published): Theorem 4.2's four printed inequalities, three stated.

## Correction reason empty but verdict "faithful to the correction" offered
kind: enhancement
what: units declared as corrections of a printed clause carry `reason: null`; the reviewer offered "faithful to the correction" must work out the correction alone, and only after the verdict sees the author's clause name.
why: a reviewer who certifies a correction should be able to compare the correction they found with the declared one; an empty reason makes that comparison impossible and lets two different corrections look alike.
done when: `review author` (and the export) shows the declared correction's reason, and `check` warns when a correcting clause has none.
example: synthetic clause "Theorem 1 without part (b)" declared `corrects clause 1` with no reason.
context (private, will not be published): Section 4 adapted/without-ERR clauses.

## Hand check that a hypothesis package is implied by the printed assumptions
kind: enhancement
what: for every statement I had to argue by hand that the Lean hypotheses (sectional measurability, joint measurability of one coefficient, pointwise-in-time integrability) are implied by the printed assumptions, possibly using another assumption (a time modulus).
why: this "every printed instance satisfies the Lean hypotheses" check decides between faithful, broader and narrower and is repeated for every statement sharing the package.
done when: a review can cite a recorded, reviewed implication ("printed package ⇒ Lean package", possibly as a Lean bridge lemma) once, and `review show` displays it beside each statement that uses the package.
example: synthetic "Assume f is measurable on X × [0,1]" stated in Lean as "for each t, f(·, t) is measurable" plus a continuity hypothesis.
context (private, will not be published): (H.1)/(H.2) packages across 14 Section 4 statements.
