/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQSolution
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Ornstein–Uhlenbeck correction is positively correlated with the events `{W_t ≥ b}`

For the explicit solution of the linear MV-FBSDE (5.1) at `x_0 = T = c_α = 1`, `c_x = 4`,
`h̄ = 3`, `c_g = 2` (`LQSolution`), the process `J_t = e^{-2t} ∫_0^t e^{2r} W_r dr` satisfies
`𝔼[J_t 1_{W_t ≥ b}] > 0` for every `t ∈ (0, 1]` and every real `b`.

* `integral_indicator_Ici_id_pos`: `𝔼[G 1_{G ≥ a}] > 0` for a centred Gaussian `G` of positive
  variance.
* `integral_indicator_W_pos`: `𝔼[W_r 1_{W_t ≥ b}] > 0` for `0 < r < t`, since `W_r` and
  `W_t - W_r` are independent centred Gaussians.
* `integral_indicator_lqJ_pos`: `𝔼[J_t 1_{W_t ≥ b}] > 0`, by Fubini.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- A Gaussian law with positive variance charges every nonempty open interval. -/
lemma gaussianReal_Ioo_pos {v : NNReal} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Set.Ioo a b) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have := (gaussianReal_absolutelyContinuous' 0 hv) h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- `𝔼[G 1_{G ≥ a}] > 0` for a centred Gaussian `G` of positive variance and every real `a`. -/
lemma integral_indicator_Ici_id_pos {v : NNReal} (hv : v ≠ 0) (a : ℝ) :
    0 < ∫ x, (Set.Ici a).indicator (fun x => x) x ∂gaussianReal 0 v := by
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rcases le_or_gt 0 a with ha | ha
  · have hnn : 0 ≤ (Set.Ici a).indicator (fun x : ℝ => x) := fun x => by
      rw [Pi.zero_apply]
      by_cases hx : x ∈ Set.Ici a
      · rw [Set.indicator_of_mem hx]; exact ha.trans hx
      · rw [Set.indicator_of_notMem hx]
    rw [integral_pos_iff_support_of_nonneg hnn (hid.indicator measurableSet_Ici)]
    refine (gaussianReal_Ioo_pos hv (lt_add_one a)).trans_le (measure_mono fun x hx => ?_)
    rw [Function.mem_support, Set.indicator_of_mem (Set.mem_Ici.2 hx.1.le)]
    exact (ha.trans_lt hx.1).ne'
  · have e : (Set.Ici a).indicator (fun x : ℝ => x)
        = fun x => x + (Set.Iio a).indicator (fun x => -x) x := by
      funext x
      by_cases hx : a ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx),
          Set.indicator_of_notMem (by simpa using hx)]; ring
      · rw [Set.indicator_of_notMem (by simpa using hx),
          Set.indicator_of_mem (Set.mem_Iio.2 (not_le.1 hx))]; ring
    have hi2 : Integrable ((Set.Iio a).indicator (fun x : ℝ => -x)) (gaussianReal 0 v) :=
      hid.neg.indicator measurableSet_Iio
    rw [e, integral_add hid hi2, integral_id_gaussianReal, zero_add]
    have hnn : 0 ≤ (Set.Iio a).indicator (fun x : ℝ => -x) := fun x => by
      rw [Pi.zero_apply]
      by_cases hx : x ∈ Set.Iio a
      · rw [Set.indicator_of_mem hx]; linarith [Set.mem_Iio.1 hx]
      · rw [Set.indicator_of_notMem hx]
    rw [integral_pos_iff_support_of_nonneg hnn hi2]
    refine (gaussianReal_Ioo_pos hv (sub_one_lt a)).trans_le (measure_mono fun x hx => ?_)
    rw [Function.mem_support, Set.indicator_of_mem (Set.mem_Iio.2 hx.2)]
    linarith [hx.2]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open LevyStochCalc.Brownian in
/-- The law of `W_r`, `r > 0`, is the centred Gaussian law of variance `r`. -/
lemma map_W_eq_gaussianReal (W : BrownianMotion P) {r : ℝ} (hr : 0 < r) :
    P.map (W.W r) = gaussianReal 0 ⟨r, hr.le⟩ := by
  have h := W.increment_gaussian le_rfl hr
  simp only [sub_zero] at h
  rw [← h]
  refine Measure.map_congr ?_
  filter_upwards [W.initial_zero] with ω hω
  rw [hω, sub_zero]

open LevyStochCalc.Brownian in
/-- `𝔼[W_r 1_{W_t ≥ b}] > 0` for `0 < r < t` and every real `b`. -/
lemma integral_indicator_W_pos (W : BrownianMotion P) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (b : ℝ) : 0 < ∫ ω, {ω | b ≤ W.W t ω}.indicator (W.W r) ω ∂P := by
  set V : Ω → ℝ := fun ω => W.W t ω - W.W r ω with hV
  have hXm : Measurable (W.W r) := W.measurable_eval r
  have hVm : Measurable V := (W.measurable_eval t).sub (W.measurable_eval r)
  have hind := W.increment_independent hr.le le_rfl hrt
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hVm.aemeasurable).1 hind
  have hlawV : P.map V = gaussianReal 0 ⟨t - r, by linarith⟩ := W.increment_gaussian hr.le hrt
  rw [map_W_eq_gaussianReal W hr] at hmap
  rw [hlawV] at hmap
  set μ := gaussianReal 0 (⟨r, hr.le⟩ : NNReal)
  set ν := gaussianReal 0 (⟨t - r, by linarith⟩ : NNReal)
  let f : ℝ × ℝ → ℝ := fun p => (Set.Ici (b - p.2)).indicator (fun x => x) p.1
  have hfm : Measurable f := by
    have hs : MeasurableSet {p : ℝ × ℝ | b - p.2 ≤ p.1} :=
      measurableSet_le (measurable_const.sub measurable_snd) measurable_fst
    have e : f = {p : ℝ × ℝ | b - p.2 ≤ p.1}.indicator (fun p => p.1) := by
      funext p
      by_cases hp : b - p.2 ≤ p.1
      · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | b - p.2 ≤ p.1} from hp)]
        exact Set.indicator_of_mem (Set.mem_Ici.2 hp) _
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | b - p.2 ≤ p.1} from hp)]
        exact Set.indicator_of_notMem (by simpa using hp) _
    rw [e]
    exact measurable_fst.indicator hs
  have e1 : (fun ω => {ω | b ≤ W.W t ω}.indicator (W.W r) ω)
      = fun ω => f (W.W r ω, V ω) := by
    funext ω
    by_cases hω : b ≤ W.W t ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | b ≤ W.W t ω} from hω)]
      simp only [f, hV]
      rw [Set.indicator_of_mem (Set.mem_Ici.2 (by linarith))]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | b ≤ W.W t ω} from hω)]
      simp only [f, hV]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; linarith)]
  have hint : Integrable f (μ.prod ν) := by
    have h1 : Integrable (fun p : ℝ × ℝ => p.1) (μ.prod ν) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst ν
    refine h1.mono hfm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [f, Real.norm_eq_abs]
    by_cases hp : p.1 ∈ Set.Ici (b - p.2)
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, abs_zero]; exact abs_nonneg _
  rw [e1, ← integral_map (hXm.prodMk hVm).aemeasurable hfm.aestronglyMeasurable, hmap,
    integral_prod_symm f hint]
  have hpos : ∀ v : ℝ, 0 < ∫ x, f (x, v) ∂μ := fun v =>
    integral_indicator_Ici_id_pos (v := ⟨r, hr.le⟩)
      (fun h => hr.ne' (congrArg NNReal.toReal h :)) (b - v)
  rw [integral_pos_iff_support_of_nonneg (fun v => (hpos v).le) hint.integral_prod_right]
  have : Function.support (fun v => ∫ x, f (x, v) ∂μ) = Set.univ :=
    Set.eq_univ_of_forall fun v => (hpos v).ne'
  rw [this, measure_univ]
  exact one_pos

variable (S : BrownianSetting P 1)

/-- `𝔼[J_t 1_{W_t ≥ b}] > 0` for `t ∈ (0, 1]` and every real `b`, where
`J_t = e^{-2t} ∫_0^t e^{2r} W_r dr` (`lqJ`). -/
theorem integral_indicator_lqJ_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (b : ℝ) :
    0 < ∫ ω, {ω | b ≤ (S.motion.W 0).W t ω}.indicator (lqJ S t) ω ∂P := by
  set A := {ω | b ≤ (S.motion.W 0).W t ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const ((S.motion.W 0).measurable_eval t)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  set F : Ω × ℝ → ℝ := Function.uncurry fun ω r => exp (2 * r) * contW S r ω with hF
  have hFi : Integrable ((A ×ˢ Set.univ).indicator F) (P.prod (volume.restrict (Set.Ioc 0 t))) :=
    (integrable_integrand_lqI S ht).indicator (hAm.prod MeasurableSet.univ)
  have e1 : ∀ ω, A.indicator (lqJ S t) ω
      = exp (-2 * t) * ∫ r in Set.Ioc 0 t, (A ×ˢ Set.univ).indicator F (ω, r) := fun ω => by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, lqJ, lqI, intervalIntegral.integral_of_le ht0.le]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      rw [Set.indicator_of_mem (Set.mk_mem_prod hω (Set.mem_univ r))]
      rfl
    · rw [Set.indicator_of_notMem hω]
      have : ∀ r, (A ×ˢ Set.univ).indicator F (ω, r) = 0 := fun r =>
        Set.indicator_of_notMem (fun h => hω h.1) _
      simp [this]
  simp only [e1]
  rw [integral_const_mul,
    integral_integral_swap (f := fun ω r => (A ×ˢ Set.univ).indicator F (ω, r)) hFi]
  refine mul_pos (exp_pos _) ?_
  have e2 : ∀ r, ∫ ω, (A ×ˢ Set.univ).indicator F (ω, r) ∂P
      = exp (2 * r) * ∫ ω, A.indicator ((S.motion.W 0).W r) ω ∂P := fun r => by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [contW_ae_eq S r] with ω hω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem (Set.mk_mem_prod h (Set.mem_univ r)), Set.indicator_of_mem h, ← hω]
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h h'.1), Set.indicator_of_notMem h, mul_zero]
  have hgi : IntegrableOn (fun r => ∫ ω, (A ×ˢ Set.univ).indicator F (ω, r) ∂P) (Set.Ioc 0 t) :=
    hFi.integral_prod_right
  rw [integral_Ioc_eq_integral_Ioo]
  have hpos : ∀ r ∈ Set.Ioo 0 t, 0 < ∫ ω, (A ×ˢ Set.univ).indicator F (ω, r) ∂P := fun r hr => by
    rw [e2]
    exact mul_pos (exp_pos _) (integral_indicator_W_pos (S.motion.W 0) hr.1 hr.2 b)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr => (hpos r hr).le))
    (hgi.mono_set Set.Ioo_subset_Ioc_self)]
  have : Function.support (fun r => ∫ ω, (A ×ˢ Set.univ).indicator F (ω, r) ∂P) ∩ Set.Ioo 0 t
      = Set.Ioo 0 t :=
    Set.inter_eq_right.2 fun r hr => (hpos r hr).ne'
  rw [this, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (by linarith)

end MVFBSDE.Acceptance
