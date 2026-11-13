/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5
import MVFBSDEContinuous.Examples5.LQGeneralControl
import MVFBSDEContinuous.Examples5.CuckerSmale3d

/-!
# The explicit solution of (5.1) for `c_g ≥ 0`, and the reduction of (5.8)

The statements `lq_decouple`, `lq_mean_Y` and `lq_Z` of `MVFBSDEContinuous.PaperSpec.Section5`
with the hypothesis `c_g ≥ 0` added (lines 3310–3338 of arXiv v3; the paper puts no condition on
`c_g`, and for `c_g ≥ 0` the denominators of `η` and `η̄` do not vanish on `[0, T]`). The types
are those of the printed statements with `0 ≤ c_g` inserted after the positivity hypotheses.

The proof of `cs_reduction` (lines 4006–4013): for `β = 0`, `(V, Y², Z²)` of every solution of
(5.8) solves `csReduced` (`cs_reduction_solves`).
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE.Acceptance

/-- The affine decoupling field (5.2) (lines 3310–3322), for `c_g ≥ 0`: every solution of (5.1)
satisfies `Y_t = η_t X_t + ξ_t` almost surely, for every `t ∈ [0, T]`. -/
theorem lq_decouple_nonneg_cg :
    ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
        + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t := by
  intro x0 T cα s cx h cg _ _ hcα _ hcx _ hcg Ω _ P _ S X Y Z hsol t ht
  exact lq_decouple_of_nonneg hsol hcα hcx hcg ht

/-- The mean of `Y` (lines 3323–3334), for `c_g ≥ 0`: every solution of (5.1) satisfies
`𝔼[Y_t] = x_0 η̄_t e^{-(1/c_α) ∫_0^t η̄}` for every `t ∈ [0, T]`. -/
theorem lq_mean_Y_nonneg_cg :
    ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
        * Real.exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u) := by
  intro x0 T cα s cx h cg _ _ hcα _ hcx _ hcg Ω _ P _ S X Y Z hsol t ht
  exact lq_mean_Y_of_nonneg hsol hcα hcx hcg ht

/-- The control of (5.1) (lines 3335–3338), for `c_g ≥ 0`: every solution of (5.1) has
`Z_t = σ η_t`, `dt ⊗ dP`-almost everywhere on `[0, T] × Ω`. -/
theorem lq_Z_nonneg_cg :
    ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))),
        Z p.2 p.1 = oneMat (s * lqEta cα cx cg T p.2) := by
  intro x0 T cα s cx h cg _ hT hcα _ hcx _ hcg Ω _ P _ S X Y Z hsol
  exact lq_Z_of_nonneg hsol hT hcα hcx hcg

theorem cs_reduction : PaperSpec.cs_reduction := by
  intro n _ T _ γ _ σ Ω _ P _ S x0 v0 _ _ X Y Z hsol
  exact cs_reduction_solves hsol

/-- The first half of the solution formulas (5.11) (lines 3994–4004): for `β = 0` and a solution
`a` of the Riccati problem of (5.11), every solution of (5.8) has `Y²_t = a_t (V_t - 𝔼[V_t])`
almost surely, for every `t ∈ [0, T]`. -/
theorem cs_3d_Y2 :
    ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ a : ℝ → ℝ, IsCsRiccati γ T a →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
    ∀ (X Y : ℝ → Ω → Vec (n + n)) (Z : ℝ → Ω → Mat (n + n) n),
      SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
          sndHalf (Y t ω) = a t • (sndHalf (X t ω) - ∫ ω', sndHalf (X t ω') ∂P) := by
  intro n _ T _ γ _ σ a ha Ω _ P _ S x0 v0 _ hv0 X Y Z hsol t ht
  exact csReduced_decouple (cs_reduction_solves hsol) hv0 ha ht

end MVFBSDE.Acceptance
