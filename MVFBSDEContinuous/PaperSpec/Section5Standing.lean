/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5

/-!
# The mean of `Y` in (5.1) under the standing assumption (H.1)

Section 5.1 of the paper (arXiv v3, lines 3294–3305) asserts that the linear MV-FBSDE (5.1)
satisfies (H.1), and its later formulas are derived under that assertion. `lq_mean_Y_defined_H1`
is the mean formula of `lq_mean_Y_defined` (lines 3323–3334) with this standing assumption made a
hypothesis: the generator of (5.1) satisfies (H.1) for some constants `G, α, β₁, β₂, L`.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE.PaperSpec

/-- The mean of `Y` (lines 3323–3334), with its definedness, under the standing assumption of
Section 5.1 that (5.1) satisfies (H.1): if the generator of (5.1) satisfies (H.1) for some
`G ∈ ℝ^{1×1}` and constants `α, β₁, β₂, L`, then for every solution of (5.1) and every
`t ∈ [0, T]`, the denominator of `η̄_t` does not vanish, `η̄` is integrable on `[0, t]`, and
`𝔼[Y_t] = x_0 η̄_t exp(-(1/c_α) ∫_0^t η̄_u du)`. -/
def lq_mean_Y_defined_H1 : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      (∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (α β₁ β₂ L : ℝ),
        AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg) G α β₁ β₂ L) →
    ∀ (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, lqEtaBarDen cα cx h cg T t ≠ 0 ∧
        IntervalIntegrable (lqEtaBar cα cx h cg T) volume 0 t ∧
        ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
          * Real.exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u)

end MVFBSDE.PaperSpec
