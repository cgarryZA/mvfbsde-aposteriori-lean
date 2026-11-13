/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQSolution

/-!
# Solutions of the linear MV-FBSDE (5.1) with a constant decoupling function

At `x_0 = T = c_α = 1`, `c_x = k²` and `c_g = k` for a real `k` (of either sign), the function
`η` of (5.2) is the constant `k`, and (5.1) (arXiv v3, lines 3264–3283) is solved, in every
Brownian setting of dimension one, by `X_t = p_t + U_t`, `Y_t = m_t + k U_t`, `Z_t = k σ`, where
`(p, m)` solves the mean problem `p' = -m`, `m' = -(k² p + h̄ m)`, `p_0 = 1`, `m_1 = k p_1`, and
`U_t = σ W_t - k σ e^{-kt} ∫_0^t e^{kr} W_r dr` is the pathwise solution of
`U_t + k ∫_0^t U_s ds = σ W_t` (with `W` a version with continuous paths). For `k < 0` the
process `U` is an unstable Ornstein–Uhlenbeck process.

* `lqgU`: the process `U`; `lqgU_add_integral`: its integral equation; `integral_lqgU`:
  `𝔼[U_t] = 0`.
* `lqgSolution_solves`: `(X, Y, Z)` solves (5.1) (`SolvesMVFBSDE`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable (S : BrownianSetting P 1)

/-- The integral `I_t = ∫_0^t e^{kr} W_r dr` of the continuous version of `W`. -/
def lqgI (k t : ℝ) (ω : Ω) : ℝ := ∫ r in (0 : ℝ)..t, exp (k * r) * contW S r ω

/-- The process `J_t = e^{-kt} I_t`. -/
def lqgJ (k t : ℝ) (ω : Ω) : ℝ := exp (-k * t) * lqgI S k t ω

/-- The Ornstein–Uhlenbeck process `U_t = σ W_t - k σ J_t` of rate `k`. -/
def lqgU (k s t : ℝ) (ω : Ω) : ℝ := s * contW S t ω - k * s * lqgJ S k t ω

lemma continuous_integrand_lqgI (k : ℝ) (ω : Ω) :
    Continuous fun r => exp (k * r) * contW S r ω :=
  (continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_contW S ω)

lemma hasDerivAt_lqgI (k : ℝ) (ω : Ω) (t : ℝ) :
    HasDerivAt (fun t => lqgI S k t ω) (exp (k * t) * contW S t ω) t :=
  ((continuous_integrand_lqgI S k ω).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma hasDerivAt_lqgJ (k : ℝ) (ω : Ω) (t : ℝ) :
    HasDerivAt (fun t => lqgJ S k t ω) (contW S t ω - k * lqgJ S k t ω) t := by
  have he : HasDerivAt (fun t => exp (-k * t)) (exp (-k * t) * (-k * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-k)).exp
  refine (he.mul (hasDerivAt_lqgI S k ω t)).congr_deriv ?_
  have : exp (-k * t) * exp (k * t) = 1 := by rw [← exp_add]; simp
  unfold lqgJ
  linear_combination contW S t ω * this

lemma continuous_lqgJ (k : ℝ) (ω : Ω) : Continuous fun t => lqgJ S k t ω :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_lqgJ S k ω t).continuousAt

lemma continuous_lqgU (k s : ℝ) (ω : Ω) : Continuous fun t => lqgU S k s t ω :=
  (continuous_const.mul (continuous_contW S ω)).sub
    (continuous_const.mul (continuous_lqgJ S k ω))

lemma lqgJ_zero (k : ℝ) (ω : Ω) : lqgJ S k 0 ω = 0 := by simp [lqgJ, lqgI]

/-- `J_t = ∫_0^t (W_r - k J_r) dr`. -/
lemma lqgJ_eq_integral (k : ℝ) (ω : Ω) (t : ℝ) :
    lqgJ S k t ω = ∫ r in (0 : ℝ)..t, (contW S r ω - k * lqgJ S k r ω) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_lqgJ S k ω x)
    (((continuous_contW S ω).sub (continuous_const.mul (continuous_lqgJ S k ω))).intervalIntegrable
      0 t), lqgJ_zero, sub_zero]

/-- The integral equation `U_t + k ∫_0^t U_r dr = σ W_t`. -/
lemma lqgU_add_integral (k s : ℝ) (ω : Ω) (t : ℝ) :
    lqgU S k s t ω + k * ∫ r in (0 : ℝ)..t, lqgU S k s r ω = s * contW S t ω := by
  have h := lqgJ_eq_integral S k ω t
  have hW : IntervalIntegrable (fun r => contW S r ω) volume 0 t :=
    (continuous_contW S ω).intervalIntegrable 0 t
  have hJ : IntervalIntegrable (fun r => lqgJ S k r ω) volume 0 t :=
    (continuous_lqgJ S k ω).intervalIntegrable 0 t
  rw [intervalIntegral.integral_sub hW (hJ.const_mul k), intervalIntegral.integral_const_mul]
    at h
  unfold lqgU
  rw [intervalIntegral.integral_sub (hW.const_mul s) (hJ.const_mul (k * s)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination (-k * s) * h

/-! ### Measurability -/

lemma measurable_integrand_lqgI (k : ℝ) :
    Measurable fun p : Ω × ℝ => exp (k * p.2) * contW S p.2 p.1 :=
  ((continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp measurable_snd).mul
    (measurable_uncurry_contW S)

lemma measurable_setIntegral_integrand_lqgI (k : ℝ) (A : Set ℝ) :
    Measurable fun ω => ∫ r in A, exp (k * r) * contW S r ω :=
  ((measurable_integrand_lqgI S k).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict A)).measurable

lemma measurable_lqgI (k t : ℝ) : Measurable (lqgI S k t) :=
  (measurable_setIntegral_integrand_lqgI S k _).sub (measurable_setIntegral_integrand_lqgI S k _)

lemma progressivelyMeasurable_integrand_lqgI (k : ℝ) :
    LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration
      fun ω r => exp (k * r) * contW S r ω :=
  LevyStochCalc.Probability.progressivelyMeasurable_of_rightContinuous
    (fun r => measurable_const.mul (measurable_contW S r))
    fun ω t => ((continuous_integrand_lqgI S k ω).tendsto t).mono_left nhdsWithin_le_nhds

lemma stronglyMeasurable_lqgI (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    StronglyMeasurable[S.filtration t] (lqgI S k t) := by
  have h := (progressivelyMeasurable_integrand_lqgI S k).stronglyMeasurable_setIntegral
    measurableSet_Ioc (Set.Ioc_subset_Iic_self (a := 0) (b := t)) volume
  have e : lqgI S k t = fun ω => ∫ r in Set.Ioc 0 t, exp (k * r) * contW S r ω := by
    funext ω; exact intervalIntegral.integral_of_le ht
  rw [e]; exact h

lemma measurable_lqgU (k s t : ℝ) : Measurable (lqgU S k s t) :=
  (measurable_const.mul (measurable_contW' S t)).sub
    (measurable_const.mul (measurable_const.mul (measurable_lqgI S k t)))

lemma measurable_lqgU_filtration (k s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[S.filtration t] (lqgU S k s t) :=
  (measurable_const.mul (measurable_contW S t)).sub
    (measurable_const.mul (measurable_const.mul (stronglyMeasurable_lqgI S k ht).measurable))

lemma measurable_uncurry_lqgU (k s : ℝ) : Measurable fun p : Ω × ℝ => lqgU S k s p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t ω => lqgU S k s t ω)
    (fun ω => continuous_lqgU S k s ω) (measurable_lqgU S k s)).comp measurable_swap

/-! ### Moments -/

lemma exp_mul_sub_le {k r t : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    exp (k * r) * exp (-k * t) ≤ exp |k| := by
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have h1 : |r - t| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hr.2, ht.1], by linarith [hr.1, ht.2]⟩
  calc k * r + -k * t = k * (r - t) := by ring
    _ ≤ |k * (r - t)| := le_abs_self _
    _ = |k| * |r - t| := abs_mul _ _
    _ ≤ |k| * 1 := by gcongr
    _ = |k| := mul_one _

lemma enorm_lqgJ_le (k : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    ‖lqgJ S k t ω‖ₑ ≤ ENNReal.ofReal (exp |k|) * lqK S ω := by
  have e : lqgJ S k t ω = ∫ r in Set.Ioc 0 t, exp (-k * t) * (exp (k * r) * contW S r ω) := by
    rw [lqgJ, lqgI, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
  rw [e, lqK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (setLIntegral_mono ((continuous_contW S ω).measurable.enorm.const_mul _)
    fun r hr => ?_).trans
    (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl ht.2)))
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans ht.2⟩
  rw [← mul_assoc, enorm_mul, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < exp (-k * t) * exp (k * r))]
  gcongr
  rw [mul_comm]; exact exp_mul_sub_le hr' ht

/-- The constant `c_k = |k| e^{|k|}` of the bound `|U_t - σ W_t| ≤ c_k ∫_0^1 |W|`. -/
def lqgC (k : ℝ) : ℝ := |k| * exp |k|

lemma lqgC_nonneg (k : ℝ) : 0 ≤ lqgC k := by unfold lqgC; positivity

lemma enorm_lqgU_sub_le (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    ‖lqgU S k s t ω - s * contW S t ω‖ₑ ≤ ENNReal.ofReal (lqgC k) * lqK S ω := by
  have e : lqgU S k s t ω - s * contW S t ω = (-(k * s)) * lqgJ S k t ω := by unfold lqgU; ring
  rw [e, enorm_mul]
  have h2 : ‖-(k * s)‖ₑ ≤ ENNReal.ofReal |k| := by
    rw [← ofReal_norm, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (abs_nonneg _) hs1)
  calc ‖-(k * s)‖ₑ * ‖lqgJ S k t ω‖ₑ
      ≤ ENNReal.ofReal |k| * (ENNReal.ofReal (exp |k|) * lqK S ω) :=
        mul_le_mul' h2 (enorm_lqgJ_le S k ht ω)
    _ = ENNReal.ofReal (lqgC k) * lqK S ω := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), lqgC]

lemma lintegral_lqgU_sub_le (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, ‖lqgU S k s t ω - s * contW S t ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (lqgC k) ^ 2 * lqKappa S := by
  rw [lqKappa, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ω => ?_
  calc ‖lqgU S k s t ω - s * contW S t ω‖ₑ ^ 2
      ≤ (ENNReal.ofReal (lqgC k) * lqK S ω) ^ 2 := by
        gcongr; exact enorm_lqgU_sub_le S k hs hs1 ht ω
    _ = ENNReal.ofReal (lqgC k) ^ 2 * lqK S ω ^ 2 := by rw [mul_pow]

lemma lintegral_lqgU_sq_le (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, ‖lqgU S k s t ω‖ₑ ^ 2 ∂P ≤ 2 * (ENNReal.ofReal (lqgC k) ^ 2 * lqKappa S + 1) := by
  have hb : ∀ ω, ‖lqgU S k s t ω‖ₑ ^ 2 ≤
      2 * (‖lqgU S k s t ω - s * contW S t ω‖ₑ ^ 2 + ‖contW S t ω‖ₑ ^ 2) := fun ω => by
    refine le_trans ?_ (ennreal_sq_add_le _ _)
    gcongr
    calc ‖lqgU S k s t ω‖ₑ = ‖(lqgU S k s t ω - s * contW S t ω) + s * contW S t ω‖ₑ := by
          ring_nf
      _ ≤ ‖lqgU S k s t ω - s * contW S t ω‖ₑ + ‖s * contW S t ω‖ₑ := enorm_add_le _ _
      _ ≤ _ := by
        gcongr
        rw [enorm_mul]
        calc ‖s‖ₑ * ‖contW S t ω‖ₑ ≤ 1 * ‖contW S t ω‖ₑ := by
              gcongr
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hs]
              simpa using hs1
          _ = _ := one_mul _
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num)]
  gcongr
  have hm : Measurable fun ω => ‖lqgU S k s t ω - s * contW S t ω‖ₑ ^ 2 :=
    ((measurable_lqgU S k s t).sub (measurable_const.mul (measurable_contW' S t))).enorm.pow_const 2
  rw [lintegral_add_left hm]
  gcongr
  · exact lintegral_lqgU_sub_le S k hs hs1 ht
  · rw [lintegral_contW_sq S ht.1]
    exact ENNReal.ofReal_le_one.2 ht.2

lemma lqgMoment_lt_top (k : ℝ) : 2 * (ENNReal.ofReal (lqgC k) ^ 2 * lqKappa S + 1) < ∞ :=
  ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (lqKappa_lt_top S),
      by norm_num⟩)

lemma memLp_lqgU (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : MemLp (lqgU S k s t) 2 P :=
  memLp_two_of_lintegral (measurable_lqgU S k s t).aestronglyMeasurable
    ((lintegral_lqgU_sq_le S k hs hs1 ht).trans_lt (lqgMoment_lt_top S k))

lemma integrable_integrand_lqgI (k : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (Function.uncurry fun ω r => exp (k * r) * contW S r ω)
      (P.prod (volume.restrict (Set.Ioc 0 t))) := by
  refine ⟨(measurable_integrand_lqgI S k).aestronglyMeasurable, ?_⟩
  change ∫⁻ z, ‖exp (k * z.2) * contW S z.2 z.1‖ₑ ∂(P.prod (volume.restrict (Set.Ioc 0 t))) < ∞
  rw [lintegral_prod _ (measurable_integrand_lqgI S k).enorm.aemeasurable]
  have hb : ∀ ω, ∫⁻ r in Set.Ioc 0 t, ‖exp (k * r) * contW S r ω‖ₑ ≤
      ENNReal.ofReal (exp |k|) * lqK S ω := fun ω => by
    rw [lqK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono ((continuous_contW S ω).measurable.enorm.const_mul _)
      fun r hr => ?_).trans (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc le_rfl ht.2)))
    rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    gcongr
    calc k * r ≤ |k * r| := le_abs_self _
      _ = |k| * |r| := abs_mul _ _
      _ ≤ |k| * 1 := by
          gcongr; rw [abs_of_pos hr.1]; exact hr.2.trans ht.2
      _ = |k| := mul_one _
  refine (lintegral_mono hb).trans_lt ?_
  rw [lintegral_const_mul _ (measurable_lqK S)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc ∫⁻ ω, lqK S ω ∂P ≤ ∫⁻ ω, 1 + lqK S ω ^ 2 ∂P :=
        lintegral_mono fun ω => ennreal_le_one_add_sq _
    _ = 1 + ∫⁻ ω, lqK S ω ^ 2 ∂P := by
        rw [lintegral_add_left measurable_const]; simp
    _ < ∞ := ENNReal.add_lt_top.2 ⟨by norm_num, lintegral_lqK_sq_lt_top S⟩

lemma integral_lqgI (k : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, lqgI S k t ω ∂P = 0 := by
  have e : ∀ ω, lqgI S k t ω = ∫ r in Set.Ioc 0 t, exp (k * r) * contW S r ω := fun ω =>
    intervalIntegral.integral_of_le ht.1
  simp only [e]
  rw [integral_integral_swap (integrable_integrand_lqgI S k ht)]
  refine (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_).trans (integral_zero _ _)
  change ∫ ω, exp (k * r) * contW S r ω ∂P = 0
  rw [integral_const_mul, integral_contW S hr.1.le, mul_zero]

lemma integrable_lqgI (k : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (lqgI S k t) P := by
  have h := (integrable_integrand_lqgI S k ht).integral_prod_left
  refine h.congr (ae_of_all _ fun ω => ?_)
  exact (intervalIntegral.integral_of_le ht.1).symm

/-- `𝔼[U_t] = 0` for `t ∈ [0, 1]`. -/
lemma integral_lqgU (k s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, lqgU S k s t ω ∂P = 0 := by
  unfold lqgU lqgJ
  rw [integral_sub ((memLp_contW S t).integrable one_le_two |>.const_mul s)
    ((integrable_lqgI S k ht).const_mul _ |>.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_contW S ht.1, integral_lqgI S k ht]
  simp

/-! ### The solution -/

/-- Second moments of `a + b U_t` for `|a| ≤ M`, `|b| ≤ M'`, `t ∈ [0, 1]`, `σ ∈ [0, 1]`. -/
lemma lintegral_affine_lqgU_le (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b M M' : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M') :
    ∫⁻ ω, ‖a + b * lqgU S k s t ω‖ₑ ^ 2 ∂P ≤ 2 * (ENNReal.ofReal (M ^ 2)
      + ENNReal.ofReal (M' ^ 2) * (2 * (ENNReal.ofReal (lqgC k) ^ 2 * lqKappa S + 1))) := by
  have hpt : ∀ ω, ‖a + b * lqgU S k s t ω‖ₑ ^ 2 ≤
      2 * (ENNReal.ofReal (M ^ 2) + ENNReal.ofReal (M' ^ 2) * ‖lqgU S k s t ω‖ₑ ^ 2) := fun ω => by
    refine le_trans ?_ (le_trans (ennreal_sq_add_le ‖a‖ₑ ‖b * lqgU S k s t ω‖ₑ) ?_)
    · gcongr; exact enorm_add_le _ _
    · gcongr
      · rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg a])
      · rw [enorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg b])
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [lintegral_const, measure_univ, mul_one]
  gcongr
  exact lintegral_lqgU_sq_le S k hs hs1 ht

lemma inM2_affine_lqgU (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {f : ℝ → ℝ}
    (hf : Continuous f) {M : ℝ} (hfM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) (b : ℝ) :
    InM2 P S.filtration 1 fun t ω => oneVec (f t + b * lqgU S k s t ω) where
  adapted t ht := (continuous_oneVec.measurable.comp (measurable_const.add
    (measurable_const.mul (measurable_lqgU_filtration S k s ht.1)))).stronglyMeasurable
  measurable := by
    rw [extendByZero_eq_indicator]
    exact (continuous_oneVec.measurable.comp ((hf.measurable.comp measurable_snd).add
      (measurable_const.mul (measurable_uncurry_lqgU S k s)))).indicator (measurableSet_snd_Icc 1)
  sq_integrable := by
    refine lintegral_lintegral_lt_top_of_moment (continuous_oneVec.measurable.comp
      ((hf.measurable.comp measurable_snd).add (measurable_const.mul
        (measurable_uncurry_lqgU S k s))))
      (c := 2 * (ENNReal.ofReal (M ^ 2) + ENNReal.ofReal (|b| ^ 2)
        * (2 * (ENNReal.ofReal (lqgC k) ^ 2 * lqKappa S + 1)))) ?_ fun t ht => ?_
    · exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lqgMoment_lt_top S k)⟩)
    · simp only [enorm_oneVec]
      exact lintegral_affine_lqgU_le S k hs hs1 ht (hfM t ht) le_rfl

/-- The forward component `X_t = p_t + U_t`. -/
def lqgX (k s : ℝ) (p : ℝ → ℝ) (t : ℝ) (ω : Ω) : Vec 1 := oneVec (p t + lqgU S k s t ω)

/-- The backward component `Y_t = m_t + k U_t`. -/
def lqgY (k s : ℝ) (m : ℝ → ℝ) (t : ℝ) (ω : Ω) : Vec 1 := oneVec (m t + k * lqgU S k s t ω)

/-- The control `Z_t = k σ`. -/
def lqgZ (k s : ℝ) : ℝ → Ω → Mat 1 1 := fun _ _ => oneMat (k * s)

lemma exists_abs_le_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun t ht => by simpa [Real.norm_eq_abs] using hM t ht⟩

/-- The mean of `Y_t` is `m_t`. -/
lemma integral_lqgY (k s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (m : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ ω, lqgY S k s m t ω 0 ∂P = m t := by
  simp only [lqgY, oneVec_apply]
  rw [integral_add (integrable_const _) (((memLp_lqgU S k hs hs1 ht).integrable
    one_le_two).const_mul k), integral_const_mul, integral_lqgU S k s ht]
  simp

/-- For `σ ∈ [0, 1]` and continuous `p`, `m` with `p_t = 1 - ∫_0^t m` and
`m_t = k p_1 + ∫_t^1 (k² p + h̄ m)`, the triple `X = p + U`, `Y = m + kU`, `Z = kσ` solves (5.1)
at `x_0 = T = c_α = 1`, `c_x = k²`, `c_g = k`. -/
theorem lqgSolution_solves (k h : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {p m : ℝ → ℝ}
    (hpc : Continuous p) (hmc : Continuous m)
    (hF : ∀ t, p t = 1 - ∫ r in (0 : ℝ)..t, m r)
    (hB : ∀ t, m t = k * p 1 + ∫ r in t..1, (k ^ 2 * p r + h * m r)) :
    SolvesMVFBSDE S 1 (lqInit 1) (lqGenerator Ω 1 s (k ^ 2) h k) (lqgX S k s p)
      (lqgY S k s m) (lqgZ k s) := by
  have hσ : IsItoIntegrand P S.filtration 1 fun t ω => (lqGenerator Ω 1 s (k ^ 2) h k).σ ω t
      (tripleProcess (lqgX S k s p) (lqgY S k s m) (lqgZ k s) t ω)
      (law P (tripleProcess (lqgX S k s p) (lqgY S k s m) (lqgZ k s) t)) :=
    isItoIntegrand_const S 1 (oneMat s)
  have hZ : IsItoIntegrand P S.filtration 1 (lqgZ (Ω := Ω) k s) :=
    isItoIntegrand_const S 1 (oneMat (k * s))
  have hylaw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ θ, θ.y ∂(law P (tripleProcess (lqgX S k s p)
      (lqgY S k s m) (lqgZ k s) t)) = oneVec (m t) := by
    intro t ht
    have hm : AEMeasurable (tripleProcess (lqgX S k s p) (lqgY S k s m) (lqgZ k s) t) P :=
      (Triple.continuous_mk.measurable.comp
        ((continuous_oneVec.measurable.comp (measurable_const.add (measurable_lqgU S k s t))).prodMk
        ((continuous_oneVec.measurable.comp (measurable_const.add
          (measurable_const.mul (measurable_lqgU S k s t)))).prodMk measurable_const))).aemeasurable
    rw [integral_law hm Triple.continuous_y]
    simp only [tripleProcess, Triple.y_mk, lqgY, integral_oneVec']
    rw [integral_add (integrable_const _) (((memLp_lqgU S k hs hs1 ht).integrable
      one_le_two).const_mul k), integral_const_mul, integral_lqgU S k s ht]
    simp
  have hf : ∀ ω, Set.EqOn (fun t => (lqGenerator Ω 1 s (k ^ 2) h k).f ω t
      (tripleProcess (lqgX S k s p) (lqgY S k s m) (lqgZ k s) t ω)
      (law P (tripleProcess (lqgX S k s p) (lqgY S k s m) (lqgZ k s) t)))
      (fun t => oneVec (k ^ 2 * (p t + lqgU S k s t ω) + h * m t)) (Set.Icc 0 1) := by
    intro ω t ht
    simp only [lqGenerator, tripleProcess, Triple.x_mk]
    rw [hylaw t ht, lqgX, ← oneVec_smul, div_one, ← oneVec_smul, ← oneVec_add]
  obtain ⟨Mp, hMp⟩ := exists_abs_le_Icc hpc
  obtain ⟨Mm, hMm⟩ := exists_abs_le_Icc hmc
  have hX : InM2 P S.filtration 1 (lqgX S k s p) := by
    have h := inM2_affine_lqgU S k hs hs1 hpc hMp 1
    have e : lqgX S k s p = fun t ω => oneVec (p t + 1 * lqgU S k s t ω) := by
      funext t ω; simp [lqgX]
    rw [e]; exact h
  refine
    { X_mem := hX
      Y_mem := inM2_affine_lqgU S k hs hs1 hmc hMm k
      Z_mem := hZ
      σ_mem := hσ
      b_integrable := ae_of_all _ fun ω => ?_
      f_integrable := ae_of_all _ fun ω => ?_
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · refine Continuous.integrableOn_Icc ?_
    simp only [lqGenerator, tripleProcess, Triple.y_mk, lqgY]
    have := continuous_lqgU S k s ω
    have := continuous_oneVec
    fun_prop
  · refine IntegrableOn.congr_fun ?_ (hf ω).symm measurableSet_Icc
    exact (continuous_oneVec.comp ((continuous_const.mul (hpc.add
      (continuous_lqgU S k s ω))).add (continuous_const.mul hmc))).integrableOn_Icc
  · filter_upwards [itoIntegral_oneMat_const S ht s hσ] with ω hω
    have hω' : S.itoIntegral hσ t ω = oneVec (s * contW S t ω) := hω
    rw [hω']
    have e : (fun r => (lqGenerator Ω 1 s (k ^ 2) h k).b ω r
        (tripleProcess (lqgX S k s p) (lqgY S k s m) (lqgZ k s) r ω)
        (law P (tripleProcess (lqgX S k s p) (lqgY S k s m) (lqgZ k s) r)))
        = fun r => oneVec (-(m r + k * lqgU S k s r ω)) := by
      funext r
      simp only [lqGenerator, tripleProcess, Triple.y_mk, lqgY, div_one, one_smul]
      ext i; simp
    rw [e, setIntegral_oneVec, integral_Icc_eq_intervalIntegral ht.1, lqInit, lqgX,
      ← oneVec_add, ← oneVec_add]
    congr 1
    have h1 := hF t
    have h2 := lqgU_add_integral S k s ω t
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
      (hmc.intervalIntegrable 0 t)
      (((continuous_lqgU S k s ω).intervalIntegrable 0 t).const_mul k),
      intervalIntegral.integral_const_mul]
    linarith
  · filter_upwards [itoIntegral_oneMat_const S ht (k * s) hZ,
      itoIntegral_oneMat_const S ⟨zero_le_one, le_rfl⟩ (k * s) hZ] with ω hωt hω1
    have hωt' : S.itoIntegral hZ t ω = oneVec (k * s * contW S t ω) := hωt
    have hω1' : S.itoIntegral hZ 1 ω = oneVec (k * s * contW S 1 ω) := hω1
    rw [hωt', hω1', setIntegral_congr_fun measurableSet_Icc (fun r hr => hf ω
      ⟨ht.1.trans hr.1, hr.2⟩), setIntegral_oneVec, integral_Icc_eq_intervalIntegral ht.2]
    simp only [lqGenerator, lqgX, lqgY]
    rw [← oneVec_smul, ← oneVec_add, ← oneVec_sub, ← oneVec_sub]
    congr 1
    have h1 := hB t
    have h2 := lqgU_add_integral S k s ω t
    have h3 := lqgU_add_integral S k s ω 1
    have hU : IntervalIntegrable (fun r => lqgU S k s r ω) volume 0 t :=
      (continuous_lqgU S k s ω).intervalIntegrable 0 t
    have hU' : IntervalIntegrable (fun r => lqgU S k s r ω) volume t 1 :=
      (continuous_lqgU S k s ω).intervalIntegrable t 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hU hU'
    have e : ∫ r in t..1, (k ^ 2 * (p r + lqgU S k s r ω) + h * m r)
        = (∫ r in t..1, (k ^ 2 * p r + h * m r)) + k ^ 2 * ∫ r in t..1, lqgU S k s r ω := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · congr 1; funext r; ring
      · exact (by fun_prop : Continuous fun r => k ^ 2 * p r + h * m r).intervalIntegrable t 1
      · exact hU'.const_mul (k ^ 2)
    rw [e]
    linear_combination h1 + k * h2 - k * h3 - k ^ 2 * hsplit

end MVFBSDE
