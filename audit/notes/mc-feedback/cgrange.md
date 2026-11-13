## Flag statements whose junk value comes from a parameter-dependent pole
kind: enhancement
what: The `totalised` warning reports a division without saying for which parameter values the divisor can vanish. Here I had to find the exact range by hand, prove it in Lean, and then settle whether the printed claim was false, vacuous or junk-dependent outside that range.
why: When a closed-form formula has a pole that depends on the parameters, the clause can be true, false or vacuous depending on the range. Auditors have to settle this case by case, and a refutation that relies on x/0 = 0 is not the same as one that does not.
done when: For each totalised division in a proposition, `check` asks for a lemma giving the set where the divisor vanishes, or a dismissal, and can record whether a refutation depends on a junk value.
example: `def f (a t : ℝ) := 1 / (1 + a * t)`; a claim `∀ a, ∀ t ∈ [0,1], P (f a t)` is junk-dependent exactly for `a ≤ -1`.
context (private, will not be published): the range of the terminal cost c_g in the Section 5.1 decoupling and mean formulas.

## Distinguish "vacuous outside a range" from "false outside a range" for corrected clauses
kind: enhancement
what: A clause marked `corrects: as printed` implies the printed claim is wrong. Here the printed claim is argued true (vacuously: no solution exists outside the range), but the non-existence is not formalised. There is no status for "corrected clause proved, printed clause believed true but unproved".
why: Marking a true printed claim as corrected rounds a status the wrong way.
done when: A clause can carry `restricts` (a proved special case) as distinct from `corrects`, and the reader shows the difference.
example: printed `∀ x, Solves x → Q x` with `Solves` empty for `a < 0`; proved clause adds `0 ≤ a`.
context (private, will not be published): lq_decouple / lq_Z with the no-pole condition.
