/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57Sign
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The Brownian bridge identity

For a Brownian motion `W` and `0 ≤ r ≤ t`, `t > 0`, and every bounded measurable `g`,
`t 𝔼[W_r g(W_t)] = r 𝔼[W_t g(W_t)]`: the variable `t W_r - r W_t` is a linear function of the
independent Gaussian variables `W_r` and `W_t - W_r`, uncorrelated with `W_t`, hence independent
of it.

## The route to the rate comparison (5.5) under the rule (5.7) for some output

This file opens a proof of `PaperSpec.lq_true_error_output_57` (Section 5.1 of arXiv v3, the
comparison (5.5) for the linear-quadratic example under the parameter rule (5.7)). Fix the model
parameters, a solution, `l` and `P ≥ 1`.

1. *Empty cells* (`Rule57SomeTail`). All coordinates `ΔW` of the samples of level `j` are
   centred Gaussians of variance `τ_j`; by the Gaussian tail bound and the first Borel–Cantelli
   lemma, almost surely `σ |ΔW| < 1/4` for every coordinate at all large levels. The points of
   the last forward pass at `t_1` then lie within `1/4` of one point `c`. If `c ≥ 1` the two
   lowest cells `(-∞, 0)`, `[0, 2/(K-2))` hold none of them, otherwise the two highest cells
   `[2 - 2/(K-2), 2)`, `[2, ∞)` (for `K ≥ 5`). In both cases the two cells lie on either side of
   one boundary `b`, and their weights at `t_1` are free (`isOutput57_update`).
2. *The slope* (`Rule57SomeSlope`). With `R_r = X_r - x_0 - σ W_r`, for every Borel set `I`,
   `𝔼[R_{t_1}; W_{t_1} ∈ I] = d ℙ(W_{t_1} ∈ I) + κ 𝔼[W_{t_1}; W_{t_1} ∈ I]` with numbers `d`,
   `κ` independent of `I`, and `κ ≠ 0` once `t_1` is small: `r ↦ 𝔼[R_r; W_{t_1} ∈ I]` solves a
   linear Volterra equation (forward equation, decoupling `Y = η X + ξ`, Fubini and the bridge
   identity), which has a unique bounded solution when `t_1 sup|η|/c_α < 1`, and `η` has a
   strict sign on `(0, t_1]`. Two cells on either side of `b` have conditional means of
   `W_{t_1}` on either side of the corresponding boundary, so the two slopes of `A_1 - B_1` in
   their weights are not both zero.
3. *The maxima at `t_1`* (`Rule57SomeGrowth`). Changing the weights at `t_1` by `V` changes the
   terms of (5.5) at `i ≥ 2` by at most `2(1 + c_g²)(τ/c_α)² 𝔼V²` plus a constant, while the
   terms at `i = 1` grow at least like `𝔼V²/2`. Along the line of weights on which
   `A_1 - B_1 = 0` (affine, with a nonzero slope vector), both maxima of (5.5) sit at `i = 1` far
   out, so the two sides of (5.5) are equal (`lqTrueErr_eq_lqRefErr_of_common_max`).
4. *Assembly* (`Rule57SomeMain`). At the finitely many remaining levels any output
   (`exists_isOutput57`) has finite sides; the constant `C` absorbs them.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open LevyStochCalc.Brownian

lemma hasGaussianLaw_W (W : BrownianMotion P) {r : ℝ} (hr : 0 < r) :
    HasGaussianLaw (W.W r) P := by
  have h := map_W_eq_gaussianReal W hr
  have : IsGaussian (P.map (W.W r)) := by rw [h]; infer_instance
  exact IsGaussian.hasGaussianLaw

lemma hasGaussianLaw_incr (W : BrownianMotion P) {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    HasGaussianLaw (fun ω => W.W t ω - W.W r ω) P := by
  have h := W.increment_gaussian hr hrt
  have : IsGaussian (P.map (fun ω => W.W t ω - W.W r ω)) := by rw [h]; infer_instance
  exact IsGaussian.hasGaussianLaw

/-- The Brownian bridge identity: `t 𝔼[W_r g(W_t)] = r 𝔼[W_t g(W_t)]` for `0 ≤ r ≤ t`, `t > 0`
and bounded measurable `g`. -/
theorem bridge_integral (W : BrownianMotion P) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) :
    t * ∫ ω, W.W r ω * g (W.W t ω) ∂P = r * ∫ ω, W.W t ω * g (W.W t ω) ∂P := by
  rcases hrt.eq_or_lt with h | hrt
  · rw [h]
  rcases hr.eq_or_lt with h0 | hr0
  · subst h0
    have : ∫ ω, W.W 0 ω * g (W.W t ω) ∂P = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      filter_upwards [W.initial_zero] with ω hω
      simp [hω]
    rw [this]; ring
  set A : Ω → ℝ := W.W r
  set B : Ω → ℝ := fun ω => W.W t ω - W.W r ω
  have hA := hasGaussianLaw_W W hr0
  have hB := hasGaussianLaw_incr W hr hrt
  have hind : IndepFun A B P := W.increment_independent hr le_rfl hrt
  have hAB := IndepFun.hasGaussianLaw hA hB hind
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((t - r) • ContinuousLinearMap.fst ℝ ℝ ℝ - r • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  set U : Ω → ℝ := fun ω => (t - r) * A ω - r * B ω
  have hUS : HasGaussianLaw (fun ω => (U ω, W.W t ω)) P := by
    have := hAB.map_fun L
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp [L, U, A, B, smul_eq_mul]
  have hA2 : MemLp A 2 P := hA.memLp_two
  have hB2 : MemLp B 2 P := hB.memLp_two
  have hvA : Var[A; P] = r := by
    rw [← variance_id_map hA.aemeasurable, map_W_eq_gaussianReal W hr0, variance_id_gaussianReal]
    rfl
  have hvB : Var[B; P] = t - r := by
    rw [← variance_id_map hB.aemeasurable, W.increment_gaussian hr hrt, variance_id_gaussianReal]
    rfl
  have hcovAB : cov[A, B; P] = 0 := hind.covariance_eq_zero hA2 hB2
  have hWt : W.W t = A + B := by funext ω; simp [A, B]
  have hcov : cov[U, W.W t; P] = 0 := by
    rw [hWt]
    simp only [U]
    rw [covariance_fun_sub_left (hA2.const_mul _) (hB2.const_mul _),
      covariance_const_mul_left, covariance_const_mul_left,
      covariance_add_right hA2 hA2 hB2, covariance_add_right hB2 hA2 hB2,
      covariance_self hA.aemeasurable, covariance_self hB.aemeasurable, hcovAB,
      covariance_comm, hcovAB, hvA, hvB]
    ring
  have hindU : IndepFun U (W.W t) P := hUS.indepFun_of_covariance_eq_zero hcov
  have hindUg : IndepFun U (fun ω => g (W.W t ω)) P := hindU.comp measurable_id hg
  have hU1 : Integrable U P := ((hA2.const_mul _).sub (hB2.const_mul _)).integrable one_le_two
  have hEU : ∫ ω, U ω ∂P = 0 := by
    have hA0 : ∫ ω, A ω ∂P = 0 := by
      rw [show ∫ ω, A ω ∂P = ∫ x, x ∂(P.map A) from
        (integral_map hA.aemeasurable aestronglyMeasurable_id).symm, map_W_eq_gaussianReal W hr0]
      exact integral_id_gaussianReal
    have hB0 : ∫ ω, B ω ∂P = 0 := by
      rw [show ∫ ω, B ω ∂P = ∫ x, x ∂(P.map B) from
        (integral_map hB.aemeasurable aestronglyMeasurable_id).symm, W.increment_gaussian hr hrt]
      exact integral_id_gaussianReal
    simp only [U]
    rw [integral_sub ((hA2.integrable one_le_two).const_mul _)
      ((hB2.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, hA0, hB0]
    ring
  have hgm : AEStronglyMeasurable (fun ω => g (W.W t ω)) P :=
    (hg.comp (W.measurable_eval t)).aestronglyMeasurable
  have hgb : ∀ ω, ‖g (W.W t ω)‖ ≤ C := fun ω => by rw [Real.norm_eq_abs]; exact hgC _
  have hprod : ∫ ω, U ω * g (W.W t ω) ∂P = 0 := by
    rw [hindUg.integral_fun_mul_eq_mul_integral hU1.aestronglyMeasurable hgm, hEU, zero_mul]
  have hI : ∀ {F : Ω → ℝ}, MemLp F 2 P → Integrable (fun ω => F ω * g (W.W t ω)) P :=
    fun hF => (hF.integrable one_le_two).mul_bdd hgm ⟨C, hgb⟩ |>.congr
      (ae_of_all _ fun ω => mul_comm _ _)
  have hW2 : MemLp (W.W t) 2 P := by rw [hWt]; exact hA2.add hB2
  have e : ∀ ω, U ω * g (W.W t ω)
      = t * (A ω * g (W.W t ω)) - r * (W.W t ω * g (W.W t ω)) := fun ω => by
    simp only [U, B, A]; ring
  simp only [e] at hprod
  rw [integral_sub ((hI hA2).const_mul _) ((hI hW2).const_mul _), integral_const_mul,
    integral_const_mul] at hprod
  linarith

end MVFBSDE.Acceptance
