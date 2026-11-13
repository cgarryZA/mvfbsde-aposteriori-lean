/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5Relative
import MVFBSDEContinuous.Acceptance.Section5Solutions
import MVFBSDEContinuous.Examples5.LQStrong

/-!
# The corrected rate of (5.5)

The strong bound `LqStrongBound` of the Euler reference `X^MS` of (5.5) (arXiv v3,
lines 3478–3492) holds for every solution of (5.1) with `c_g ≥ 0` whose backward component is
decoupled, `Y_t = η_t X_t + ξ_t` almost surely for each `t ∈ [0, T]`
(`lqStrongBound_of_decouple`). With the decoupling field (5.2) for `c_g ≥ 0`
(`lq_decouple_nonneg_cg`), this gives the corrected clause `PaperSpec.lq_true_error_relative`.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE.Acceptance

/-- The strong bound of the Euler reference `X^MS` of (5.5) for a solution of (5.1) with
`c_g ≥ 0` along the decoupling field `Y_t = η_t X_t + ξ_t`. -/
theorem lqStrongBound_of_decouple {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : BrownianSetting P 1} {x0 T cα s cx h cg : ℝ}
    {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1} (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx)
    (hh : 0 < h) (hcg : 0 ≤ cg)
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    (hdec : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
      Y t ω 0 = lqEta cα cx cg T t * X t ω 0
        + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t) :
    LqStrongBound S x0 T cα s cx h cg X Y :=
  lq_strong_euler S hsol hdec hT hcα hcx hh.le hcg

/-- The corrected rate of (5.5) (`PaperSpec.lq_true_error_relative`, lines 3478–3492): for
`c_g ≥ 0` the two sides of (5.5) differ by at most `C (N^{-1} rhs^{1/2} + N^{-2})`, with `C`
chosen before the numerical solution. -/
theorem lq_true_error_relative : PaperSpec.lq_true_error_relative :=
  lq_true_error_relative_of_forall_strongBound
    fun x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω _ P _ S X Y Z hsol =>
      lqStrongBound_of_decouple hT hcα hcx hh hcg hsol
        (lq_decouple_nonneg_cg x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S X Y Z hsol)

end MVFBSDE.Acceptance
