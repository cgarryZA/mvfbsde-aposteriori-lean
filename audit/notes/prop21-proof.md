# Proposition 2.1 with adapted coefficients: the proof

The clause "with adapted coefficients" of `RSZ:thm:stab_exp`
(`MVFBSDE.PaperSpec.stab_exp_adapted`) is proved by `MVFBSDE.Acceptance.stab_exp_adapted`
(`MVFBSDE/Acceptance/Section2Stability.lean`). The same module proves `UniformSourceStability`
(`MVFBSDE/Continuation.lean`), the form in which the constant is chosen from
`n, m, T, G, α, β₁, β₂, L` before `d` and the probability space, and from these
`moc_bwd_imp_adapted` and `moc_bwd_imp_dependence_adapted` (Proposition 2.4). The clauses "as
printed" and "journal printing" are untouched. Kernel checked is not reviewed: no current review
covers these propositions.

## The constants

`Stab.exists_step_const`: a step `τ₀ > 0` and a constant `C₀ > 0`, explicit functions of
`T, G, α, β₁, β₂, L` (`c1Step`, `c1Const` in the case `β₁ > 0, m ≤ n`; `c2Step`, `c2Const` in the
case `α, β₂ > 0, n ≤ m`), with `N₀ = ⌈T/τ₀⌉ + 1` and `C = 2 C₀`. They do not depend on `d`: the
operator norm of `z ↦ G^* z` on matrices is bounded by that on vectors (`Mat.norm_leftMul_le`), and
the lower bound `c|z| ≤ |G^* z|` on matrices follows from the one on vectors column by column
(`Mat.lower_bound_leftMul`). The smallness conditions on the step: `τ_N ≤ 1` and
`τ_N ≤ 1/(4K₁)` (the backward estimate), and one (case 2) or two (case 1) conditions
`C_A τ_N (…) ≤ (…)` that absorb the `τ_N²` term of Lemma A.2.

## Printed steps and the Lean that carries them

| printed step | Lean |
|---|---|
| `appA:stab:setup` | `Stab.Setting`, `Stab.db`, `dσ`, `df`, `dg` (`StabilitySetting.lean`) |
| `appA:stab:forward-CS`, `eq:deltaX_stab` | `Setting.forward_step`, `Setting.forward_bound` (`StabilityForward.lean`) |
| `appA:stab:Y-square-expansion`, `appA:stab:Y-energy` | `integral_norm_add_mulVec_add_sq` (`StabilityTools.lean`) in `Setting.backward_step` |
| `eq:delta-Y_i_estimate`, `appA:stab:F-bound`, `appA:stab:Y-young`, `appA:stab:K1` | `Setting.backward_step`, `bwd_scalar` |
| `eq:delta-Y_N_estimate` | `Setting.terminal_bound` |
| `eq:deltaYZ_stab` | `Setting.backward_bound`, `Setting.martingale_sum` (`StabilityBackward.lean`) |
| Lemma A.2 in the two cases | `Setting.apriori_real` (`StabilityApriori.lean`) |
| `appA:stab:case-split` | `Stab.exists_step_const` (`StabilityTheorem.lean`) |
| `appA:stab:case1-norm`, `appA:stab:case2-norm` | `exists_lower_bound_Gt`, `exists_lower_bound_G`, `Mat.lower_bound_leftMul` |
| `appA:stab:case1-*`, `appA:stab:K2`, `eq:deltaX_senario1_withY0` | `stab_case_one` (`StabilityAlgebra.lean`), `Setting.bound_case_one` |
| `appA:stab:case2-*` | `stab_case_two`, `Setting.bound_case_two` (`StabilityEstimate.lean`) |
| passage to `[0, ∞]` | `Stab.errorSq_le_of_real` |

Two differences of route, not of substance (my choice): the forward and backward estimates go one
grid step at a time (`𝔼|δX_{j+1}|² = 𝔼|δX_j + τ a_j|² + τ 𝔼|B_j|²`, Young, then a discrete
Grönwall recursion `forward_recursion`, `backward_recursion`) instead of Cauchy–Schwarz on the sum
and Lemma A.1 in summation form; and in case 1 the backward estimate is substituted into the
forward one rather than the reverse. Lemma A.1 itself is not used.

## What the formal proof makes explicit (my reading)

Kinds as in `lemA2-proof.md`. None changes the statement.

1. *Routine justification omitted* (`appA:stab:forward-CS`, `appA:stab:Y-energy`): the discrete Itô
   isometry and the vanishing of the cross terms need the coefficients adapted (the corrected
   clause) and the cross terms integrable (Cauchy–Schwarz, as in Lemma A.2).
2. *Integrability justified explicitly in the formal proof*: as in Lemma A.2, the second
   generator's terms at `Θ̄_i` are not assumed square integrable; the proof splits on whether the
   right-hand side is finite (`errorSq_le_of_real`). A proof technique, not evidence that an
   expectation of the printed proof is undefined.
3. *Routine justification omitted* (`appA:stab:K1`): the proof says `K₁` depends "only on `T`
   and `L`". The absorption uses the Lipschitz constant of `f^{λ₀}`, which contains
   `(1-λ₀)β₂ G x`, so the Lean constant (`bwdStep β₂ G L`) is written with `β₂` and `‖G‖`. That
   does not contradict the printed dependence: (H.1) itself gives `β₂‖G‖ ≤ 2L` (compare the
   deterministic triples `(x,0,0)` and `(0,0,0)`, whose laws are Diracs at distance `|x|`:
   monotonicity and the Lipschitz bound give `β₂|Gx|² ≤ 𝔼⟨Δf, Gx⟩ ≤ 2L|x||Gx|`; take `x` a unit
   vector attaining `‖G‖`), so the term's Lipschitz constant is at most `2L`, uniformly in `λ₀`,
   and `K₁` can be chosen from `T` and `L` alone. An earlier version of this note called it a
   gap in the stated dependence; that was an error of the audit. The bound is
   `MVFBSDE.beta₂_mul_specNorm_le` in `MVFBSDE/ConstantBounds.lean`.
4. *Routine justification omitted* (`appA:stab:K1`): absorbing `(1/ε + C(ε+τ))τ 𝔼|δY_i|²` and
   `C(ε+τ) ∑ 𝔼|δZ_j|² τ` changes the coefficients of `𝔼|δY_N|²` and of the left side by a factor;
   the printed display keeps coefficient 1 (the generic `C` absorbs it).
5. *Routine justification omitted* (`eq:deltaYZ_stab`): Lemma A.1 is a forward Grönwall
   inequality; here it is applied backward in time (reindexing), and `𝔼|δM_N|² = ∑ 𝔼|ΔδM_j|²`
   uses the orthogonality of martingale increments.
6. *Routine justification omitted* (`appA:stab:case1-norm`, `appA:stab:case2-norm`): the
   equivalence of `|G^* ·|` (or `|G ·|`) with the Euclidean norm on `ℝ^{m×m'}` holds with a
   constant independent of `m'`, column by column. The printed proof invokes equivalence of norms
   on each space; the independence of `d` is what the uniform form (Proposition 2.4's dependence
   clause) needs.
7. *Typo* (`appA:stab:case2-lemmaA2`): the display is stated "for all `ε₁, ε₃ > 0`" with the drift
   data term weighted `C/ε₃`; Lemma A.2 gives `1/(4ε₃) + τ_N ‖G‖²`, which `C/ε₃` dominates only for
   `ε₃` below a constant. The display is used only for small `ε₃`, where it holds.

Hypotheses of the proposition that the proof does not use: (H.1)(3) and the measurability of the
second generator beyond its adaptedness, (H.1)(3) of the first.
