# Theorem 3.2, Remark 3.1, the auxiliary processes and the equivalence: the proofs

Four clauses "with adapted coefficients" are proved (`MVFBSDE/Acceptance/Section3Reliability.lean`):

| claim | proposition | theorem |
|---|---|---|
| `RSZ:sec3:Theta-bar-in-SN` | `PaperSpec.auxiliary_inSN_adapted` | `Acceptance.auxiliary_inSN_adapted` |
| `RSZ:thm:error_reliable_discrete_exp` (Theorem 3.2) | `PaperSpec.error_reliable_discrete_exp_adapted` | `Acceptance.error_reliable_discrete_exp_adapted` |
| `RSZ:rmk:constant_dependence` (Remark 3.1; journal 3.3) | `PaperSpec.constant_dependence_adapted` | `Acceptance.constant_dependence_adapted` |
| `RSZ:sec3:estimator-equivalent-to-error` | `PaperSpec.estimator_equivalent_to_error_adapted` | `Acceptance.estimator_equivalent_to_error_adapted` |

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No statement was changed. Kernel checked is
not reviewed: none of these propositions has a current review (the "with adapted coefficients"
clauses are reviewed "narrower", as a correction must be, and cannot be promoted). The clauses
"as printed" are untouched: `auxiliary_inSN` stays refuted; the as-printed clauses of Theorem 3.2,
Remark 3.1 and the equivalence have refutations in the Lean class only (coin space, not in the
paper's class), not linked, so `machinechecked check` reports those three claims "formal: open".

## The constants

- Theorem 3.2: `C = relConst C₀ T L`, the real value of `2 + 2 C₀ (9 + 2·4L² + 3T·4L²)`
  (`Reliability.relConstENN`), with `N₀` and `C₀` those of `stab_exp_adapted` (Proposition 2.1).
- Remark 3.1: `C₀ = 2 Stab.unifConst T α β₁ β₂ L κ κ₁ κ₂`, where `unifConst` is the larger of `1`
  and the constants of the two cases of Proposition 2.1 (`c1Const` with `c = κ₂⁻¹`, `c2Const` with
  `c = κ₁⁻¹`), evaluated at the `1 × 1` matrix `(κ)` (`scalarMat`). That is legitimate because
  `c1Const`, `c2Const` depend on `G` only through `‖G‖` and `‖G^*‖` (`c1Const_congr`,
  `c2Const_congr`), and `‖G^*‖ = ‖G‖` (`specNorm_transpose`, from Mathlib's
  `l2_opNorm_conjTranspose`). `N₀ = ⌈T/τ₀⌉ + 1` with the step of the case that applies; it depends
  on `G` and is chosen after the generator, as the proposition allows.
- The equivalence: `max(C₁, C₂)` of Theorems 3.1 and 3.2, the `N₀` of Theorem 3.2.

## Printed steps and the Lean that carries them

| printed step | Lean (`MVFBSDE/Reliability.lean`, `ReliabilityConstants.lean`) |
|---|---|
| `sec3:Theta-bar-in-SN` | `Reliability.auxiliary_inSN` (induction on the grid; `coef_memL2`, `mulVec_increment_memL2`) |
| `eq:error_law_Theta_bar_bwd_imp` | `Acceptance.error_law_Theta_bar_bwd_imp` (already proved), as `auxEstimator` |
| `sec3:rel-setup` | `stab_exp_adapted` at `λ₀ = 1`, its `N₀` |
| `sec3:rel-recast` | `solvesLambda_one` (the solution, zero sources), `auxiliary_solvesLambda` (zero generator `zeroGen`, sources `auxSources`, initial value `X̂_0`), `auxSources_admissible` |
| `sec3:rel-stability` | `Acceptance.errorSq_aux_le_of_stab` (the right side is `auxGap`) |
| `sec3:rel-lipschitz` | `hlipΘ`, `hsum` in `errorSq_le_of_stab` (`meanSq_sub_le_of_isLipschitzW2`, `meanSq_tripleMk_sub_le`) |
| `sec3:rel-terminal-split`, `sec3:rel-to-estimator` | `hterm`, `hdX`, `hdY`, `hgap` |
| `sec3:rel-triangle` | `htri`, `errorSq_comm` |
| Remark 3.1 ("examining the proofs") | `Stab.exists_step_unifConst`, `lower_bound_of_pinv`, `bound_mono` |

## What the formal proof makes explicit (my reading)

None changes a statement. No false step was found.

1. *Gap, already recorded* (`sec3:Theta-bar-in-SN`, "it is clear"): the auxiliary processes are
   adapted only if the coefficients are; (H.1) does not say so, and the printed claim is refuted
   (`Acceptance.auxiliary_inSN`). With adapted coefficients the rest is a *routine justification
   omitted*: `b(t_i, Θ̂_i, ℙ_{Θ̂_i}) ∈ L²(𝓕_{t_i})` from the Lipschitz bound, the coupling bound
   and (H.1)(3); `σ(Θ̂_i) ΔW_i ∈ L²(𝓕_{t_{i+1}})` from the conditional covariance of `ΔW_i`.
2. *Typo* (`eq:error_law_Theta_bar_bwd_imp`, line 2086): the last term lacks the expectation sign.
3. *Typo* (`sec3:rel-recast`): the data of Proposition 2.1 are named with the unbarred symbols
   and then said to be zero, while the barred system is said to have the zero generator. One
   reading is coherent and is the one formalised: the solution of (2.1) is the first system
   (generator of (H.1), zero sources, `ξ₀`), the auxiliary processes the second (zero generator,
   sources at `Θ̂`, `η = Ȳ_N`, initial value `X̂_0`). The proposition needs, of the second
   generator, only measurability, (H.1)(3) and adaptedness, which the zero generator has.
4. *Routine justification omitted* (`sec3:rel-recast`): the sources lie in `𝓜²`
   (`auxSources_admissible`), by item 1; `η = Ȳ_N ∈ L²(𝓕_T)` since `Ȳ ∈ 𝒮_N`.
5. *Typo* (`sec3:rel-stability`, line 2234): a missing `[` in the diffusion term.
6. *Routine justification omitted* (`sec3:rel-lipschitz`): the Lipschitz bound with the law,
   `𝔼|φ(Θ̄_i, ℙ_{Θ̄_i}) - φ(Θ̂_i, ℙ_{Θ̂_i})|² ≤ 4L² 𝔼|Θ̄_i - Θ̂_i|²`, uses the coupling bound
   `𝒲₂(ℙ_{Θ̄_i}, ℙ_{Θ̂_i})² ≤ 𝔼|Θ̄_i - Θ̂_i|²`; the sum `∑_{i<N} (·) τ_N` is at most `T` times the
   maximum. The constant thus depends on `T` and `L` besides that of Proposition 2.1.
7. *Routine justification omitted* (`sec3:rel-terminal-split`): the printed three-term split has
   no factor; `|a + b + c|² ≤ 2|a|² + 4|b|² + 4|c|²` is used, absorbed in `C`. The index shift
   (the `i = 0` term vanishes since `X̄_0 = X̂_0`, `Ȳ_0 = Ŷ_0`) is as printed.
8. *Integrability justified explicitly in the formal proof*: the estimator and the error are in
   `[0, ∞]`; Proposition 2.1 in Lean splits on the finiteness of its right side. Here every term
   of the right side is finite (all processes are square integrable), so no expectation of the
   printed proof is undefined.
9. *Routine justification omitted* (Remark 3.1, "by examining the proofs"): (a) the lower bound
   `c|y| ≤ |G^* y|` (case `m ≤ n`) holds with `c = 1/‖(GG^*)^{-1}G‖`, and `c|x| ≤ |G x|` (case
   `n ≤ m`) with `c = 1/‖(G^*G)^{-1}G^*‖`, from `(GG^*)^{-1}G G^* = I` and `(G^*G)^{-1}G^* G = I`
   under the rank condition; (b) `‖G^*‖ = ‖G‖`; (c) the constants do not depend on `d` (columnwise,
   `prop21-proof.md` item 6); (d) which case of the proof of Proposition 2.1 applies depends on
   `m ≤ n` and `β₁ > 0`, so a constant uniform in the dimensions is the larger of the two cases'
   constants. The remark's pairing (the norm of `(G^*G)^{-1}G^*` when `m ≥ n`, that of
   `(GG^*)^{-1}G` when `n ≥ m`) matches the cases. `N₀` depends on `G` (the step `τ₀`); the remark
   says nothing about `N₀`.
10. *Routine justification omitted* (the equivalence sentence): it is the conjunction of
    Theorems 3.1 and 3.2 with the larger constant, for `N ≥ N₀` only (already recorded:
    `sec3.md`, risk 6).
11. "the solution" in Theorem 3.2 presupposes Theorem 2.5; the proof uses only that `u` is a
    solution, and the proposition is stated for every solution (`sec3.md`, risk 4).

Hypotheses not used: (H.1)(1) of the generator beyond what Proposition 2.1 uses; Theorem 3.2 uses
(H.1) only through Proposition 2.1, the Lipschitz bound and (H.1)(3).
