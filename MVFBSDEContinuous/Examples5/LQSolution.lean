/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQExplicit
import MVFBSDEContinuous.Examples.BrownianTerminal

/-!
# An explicit solution of the linear MV-FBSDE (5.1)

At the parameters `x_0 = T = c_α = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2` of (5.1) (arXiv v3,
lines 3264–3283) and any `σ ∈ (0, 1]`, the decoupling function `η` of (5.2) is the constant `2`,
and (5.1) is solved, in every Brownian setting of dimension one, by
`X_t = p_t + U_t`, `Y_t = q_t + 2U_t`, `Z_t = 2σ`, with `p`, `q` of `LQExplicit` and the
Ornstein–Uhlenbeck process `U_t = σ W_t - 2σ e^{-2t} ∫_0^t e^{2r} W_r dr`, the pathwise solution
of `U_t + 2 ∫_0^t U_s ds = σ W_t` (with `W` a version with continuous paths).

* `lqU`, `lqX`, `lqY`, `lqZ`: the processes; `lqU_add_integral`: the integral equation of `U`.
* `integral_lqU`: `𝔼[U_t] = 0`; `lintegral_lqU_sub_le`: `𝔼|U_t - σ W_t|² ≤ 4 κ` on `[0, 1]`
  with `κ = 𝔼(∫_0^1 |W_r| dr)² < ∞`.
* `lqSolution_solves`: `(X, Y, Z)` solves (5.1) (`SolvesMVFBSDE`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable (S : BrownianSetting P 1)

/-- The integral `I_t = ∫_0^t e^{2r} W_r dr` of the continuous version of `W`. -/
def lqI (t : ℝ) (ω : Ω) : ℝ := ∫ r in (0 : ℝ)..t, exp (2 * r) * contW S r ω

/-- The process `J_t = e^{-2t} I_t`. -/
def lqJ (t : ℝ) (ω : Ω) : ℝ := exp (-2 * t) * lqI S t ω

/-- The Ornstein–Uhlenbeck process `U_t = σ W_t - 2σ J_t`. -/
def lqU (s : ℝ) (t : ℝ) (ω : Ω) : ℝ := s * contW S t ω - 2 * s * lqJ S t ω

/-- The forward component `X_t = p_t + U_t`. -/
def lqX (s : ℝ) (t : ℝ) (ω : Ω) : Vec 1 := oneVec (lqP t + lqU S s t ω)

/-- The backward component `Y_t = q_t + 2U_t`. -/
def lqY (s : ℝ) (t : ℝ) (ω : Ω) : Vec 1 := oneVec (lqQ t + 2 * lqU S s t ω)

/-- The control `Z_t = 2σ`. -/
def lqZ (s : ℝ) : ℝ → Ω → Mat 1 1 := fun _ _ => oneMat (2 * s)

lemma continuous_integrand_lqI (ω : Ω) : Continuous fun r => exp (2 * r) * contW S r ω :=
  (continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_contW S ω)

lemma hasDerivAt_lqI (ω : Ω) (t : ℝ) :
    HasDerivAt (fun t => lqI S t ω) (exp (2 * t) * contW S t ω) t :=
  ((continuous_integrand_lqI S ω).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma continuous_lqI (ω : Ω) : Continuous fun t => lqI S t ω :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_lqI S ω t).continuousAt

lemma hasDerivAt_lqJ (ω : Ω) (t : ℝ) :
    HasDerivAt (fun t => lqJ S t ω) (contW S t ω - 2 * lqJ S t ω) t := by
  have he : HasDerivAt (fun t => exp (-2 * t)) (exp (-2 * t) * (-2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-2)).exp
  refine (he.mul (hasDerivAt_lqI S ω t)).congr_deriv ?_
  have : exp (-2 * t) * exp (2 * t) = 1 := by rw [← exp_add]; simp
  unfold lqJ
  linear_combination contW S t ω * this

lemma continuous_lqJ (ω : Ω) : Continuous fun t => lqJ S t ω :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_lqJ S ω t).continuousAt

lemma continuous_lqU (s : ℝ) (ω : Ω) : Continuous fun t => lqU S s t ω :=
  (continuous_const.mul (continuous_contW S ω)).sub (continuous_const.mul (continuous_lqJ S ω))

lemma lqJ_zero (ω : Ω) : lqJ S 0 ω = 0 := by simp [lqJ, lqI]

/-- `J_t = ∫_0^t (W_r - 2J_r) dr`. -/
lemma lqJ_eq_integral (ω : Ω) (t : ℝ) :
    lqJ S t ω = ∫ r in (0 : ℝ)..t, (contW S r ω - 2 * lqJ S r ω) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_lqJ S ω x)
    (((continuous_contW S ω).sub (continuous_const.mul (continuous_lqJ S ω))).intervalIntegrable
      0 t), lqJ_zero, sub_zero]

/-- The integral equation `U_t + 2 ∫_0^t U_r dr = σ W_t` of the Ornstein–Uhlenbeck process. -/
lemma lqU_add_integral (s : ℝ) (ω : Ω) (t : ℝ) :
    lqU S s t ω + 2 * ∫ r in (0 : ℝ)..t, lqU S s r ω = s * contW S t ω := by
  have h := lqJ_eq_integral S ω t
  have hW : IntervalIntegrable (fun r => contW S r ω) volume 0 t :=
    (continuous_contW S ω).intervalIntegrable 0 t
  have hJ : IntervalIntegrable (fun r => lqJ S r ω) volume 0 t :=
    (continuous_lqJ S ω).intervalIntegrable 0 t
  rw [intervalIntegral.integral_sub hW (hJ.const_mul 2), intervalIntegral.integral_const_mul]
    at h
  unfold lqU
  rw [intervalIntegral.integral_sub (hW.const_mul s) (hJ.const_mul (2 * s)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination (-2 * s) * h

/-! ### Itô integrals of constant integrands -/

/-- The Itô integral of an integrand equal to the constant `c` on `[0, T]`, up to `t ∈ [0, T]`,
is `c W_t`. -/
lemma stochasticIntegral_const_eq {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (c : ℝ) (H : Ω → ℝ → ℝ)
    (hH : ∀ ω, ∀ s ∈ Set.Icc 0 T, H ω s = c) (hm : Measurable (Function.uncurry H))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration H)
    (hq : ∀ T', 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    LevyStochCalc.Brownian.Ito.stochasticIntegral (S.motion.W 0) S.filtration
      (S.isBrownianFiltration 0) H hm hp hq t =ᵐ[P] fun ω => c * (S.motion.W 0).W t ω := by
  unfold LevyStochCalc.Brownian.Ito.stochasticIntegral
  have hm1 : Measurable (Function.uncurry fun (_ : Ω) (_ : ℝ) => (1 : ℝ)) := measurable_const
  have hp1 := LevyStochCalc.Probability.progressivelyMeasurable_const (Ω := Ω) S.filtration
    (1 : ℝ)
  have hq1 : ∀ T', 0 < T' → ∫⁻ _ω : Ω, ∫⁻ _s in Set.Icc (0 : ℝ) T',
      (‖(1 : ℝ)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun T' _ => by
    simp only [nnnorm_one, ENNReal.coe_one, one_pow, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, measure_univ, mul_one, one_mul]
    exact ENNReal.ofReal_lt_top
  have hmc : Measurable (Function.uncurry fun (_ : Ω) (_ : ℝ) => c * 1) := measurable_const
  have hpc := LevyStochCalc.Probability.progressivelyMeasurable_const (Ω := Ω) S.filtration
    (c * 1)
  have hqc : ∀ T', 0 < T' → ∫⁻ _ω : Ω, ∫⁻ _s in Set.Icc (0 : ℝ) T',
      (‖c * 1‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun T' _ => by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, measure_univ,
      mul_one]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.ofReal_lt_top
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    filter_upwards [LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos
      (S.motion.W 0) S.filtration (S.isBrownianFiltration 0) H hm hp hq le_rfl,
      (S.motion.W 0).initial_zero] with ω h1 h2
    rw [h1, h2]
    simp
  · have hc := LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_congr_ae (S.motion.W 0)
      S.filtration (S.isBrownianFiltration 0) hm hp hq hmc hpc hqc hpos
      (ae_of_all _ fun ω => (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs =>
        (hH ω s ⟨hs.1, hs.2.trans ht.2⟩).trans (mul_one c).symm))
    have hmul := LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_const_mul (S.motion.W 0)
      S.filtration (S.isBrownianFiltration 0) hm1 hp1 hq1 c hmc hpc hqc hpos
    filter_upwards [hc, hmul, LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_one
      (S.motion.W 0) S.filtration (S.isBrownianFiltration 0) hm1 hp1 hq1 hpos.le]
      with ω h1 h2 h3
    rw [h1, h2, h3]

/-- `∫_0^t c dW_s = c W_t` for the constant `1 × 1` integrand `c` and `t ∈ [0, T]`. -/
lemma itoIntegral_oneMat_const {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (c : ℝ)
    (hH : IsItoIntegrand P S.filtration T fun (_ : ℝ) (_ : Ω) => oneMat c) :
    S.itoIntegral hH t =ᵐ[P] fun ω => oneVec (c * contW S t ω) := by
  have h := stochasticIntegral_const_eq S ht c _
    (fun ω s hs => by simp [extendByZero, Set.indicator_of_mem hs, oneMat, Mat.identity])
    ((hH.measurable_entry 0) 0) ((hH.progressive_entry 0) 0) ((hH.lintegral_entry_lt_top 0) 0)
  filter_upwards [h, contW_ae_eq S t] with ω hω hw
  ext a
  obtain rfl := Subsingleton.elim a 0
  simp [BrownianSetting.itoIntegral, MultidimBrownianMotion.stochasticIntegral, hω, hw]

/-! ### Measurability -/

lemma measurable_contW' (t : ℝ) : Measurable (contW S t) :=
  (measurable_contW S t).mono (S.filtration.le t) le_rfl

lemma measurable_integrand_lqI :
    Measurable fun p : Ω × ℝ => exp (2 * p.2) * contW S p.2 p.1 :=
  ((continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp measurable_snd).mul
    (measurable_uncurry_contW S)

lemma measurable_setIntegral_integrand_lqI (A : Set ℝ) :
    Measurable fun ω => ∫ r in A, exp (2 * r) * contW S r ω :=
  ((measurable_integrand_lqI S).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict A)).measurable

lemma measurable_lqI (t : ℝ) : Measurable (lqI S t) :=
  (measurable_setIntegral_integrand_lqI S _).sub (measurable_setIntegral_integrand_lqI S _)

lemma progressivelyMeasurable_integrand_lqI :
    LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration
      fun ω r => exp (2 * r) * contW S r ω :=
  LevyStochCalc.Probability.progressivelyMeasurable_of_rightContinuous
    (fun r => measurable_const.mul (measurable_contW S r))
    fun ω t => ((continuous_integrand_lqI S ω).tendsto t).mono_left nhdsWithin_le_nhds

lemma stronglyMeasurable_lqI {t : ℝ} (ht : 0 ≤ t) :
    StronglyMeasurable[S.filtration t] (lqI S t) := by
  have h := (progressivelyMeasurable_integrand_lqI S).stronglyMeasurable_setIntegral
    measurableSet_Ioc (Set.Ioc_subset_Iic_self (a := 0) (b := t)) volume
  have e : lqI S t = fun ω => ∫ r in Set.Ioc 0 t, exp (2 * r) * contW S r ω := by
    funext ω; exact intervalIntegral.integral_of_le ht
  rw [e]; exact h

lemma measurable_lqU (s t : ℝ) : Measurable (lqU S s t) :=
  (measurable_const.mul (measurable_contW' S t)).sub
    (measurable_const.mul (measurable_const.mul (measurable_lqI S t)))

lemma measurable_lqU_filtration (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[S.filtration t] (lqU S s t) :=
  (measurable_const.mul (measurable_contW S t)).sub
    (measurable_const.mul (measurable_const.mul (stronglyMeasurable_lqI S ht).measurable))

lemma measurable_uncurry_lqU (s : ℝ) : Measurable fun p : Ω × ℝ => lqU S s p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t ω => lqU S s t ω)
    (fun ω => continuous_lqU S s ω) (measurable_lqU S s)).comp measurable_swap

/-! ### Moments -/

/-- `κ(ω) = ∫_0^1 |W_r(ω)| dr`. -/
def lqK (ω : Ω) : ℝ≥0∞ := ∫⁻ r in Set.Icc (0 : ℝ) 1, ‖contW S r ω‖ₑ

lemma measurable_lqK : Measurable (lqK S) :=
  (measurable_uncurry_contW S).enorm.lintegral_prod_right'

lemma enorm_lqJ_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) : ‖lqJ S t ω‖ₑ ≤ lqK S ω := by
  have e : lqJ S t ω = ∫ r in Set.Ioc 0 t, exp (-2 * t) * (exp (2 * r) * contW S r ω) := by
    rw [lqJ, lqI, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (setLIntegral_mono (continuous_contW S ω).measurable.enorm fun r hr => ?_).trans
    (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl ht.2)))
  have h1 : |exp (-2 * t) * exp (2 * r)| ≤ 1 := by
    rw [← exp_add, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (by linarith [hr.2])
  rw [← mul_assoc, ← ofReal_norm, ← ofReal_norm, norm_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖exp (-2 * t) * exp (2 * r)‖ * ‖contW S r ω‖ ≤ 1 * ‖contW S r ω‖ := by
        gcongr; rwa [Real.norm_eq_abs]
    _ = ‖contW S r ω‖ := one_mul _

lemma enorm_contW_eq (t : ℝ) (ω : Ω) : ‖contW S t ω‖ₑ = ‖termY S t ω‖ₑ := by
  rw [termY, enorm_smul_unitVec]

/-- `𝔼|W_t|² = t`. -/
lemma lintegral_contW_sq {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ‖contW S t ω‖ₑ ^ 2 ∂P = ENNReal.ofReal t := by
  simp only [enorm_contW_eq]; exact lintegral_termY_sq S ht

lemma lintegral_lqK_sq_lt_top : ∫⁻ ω, lqK S ω ^ 2 ∂P < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lintegral_lintegral_termY_sq_lt_top S 1)
  have h := lintegral_sq_le (volume.restrict (Set.Icc (0 : ℝ) 1))
    (f := fun r => ‖contW S r ω‖ₑ) (continuous_contW S ω).measurable.enorm.aemeasurable
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul] at h
  simpa only [lqK, enorm_contW_eq] using h

/-- The constant `κ = 𝔼(∫_0^1 |W_r| dr)²`. -/
def lqKappa : ℝ≥0∞ := ∫⁻ ω, lqK S ω ^ 2 ∂P

lemma enorm_lqU_sub_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ω : Ω) : ‖lqU S s t ω - s * contW S t ω‖ₑ ≤ 2 * lqK S ω := by
  have e : lqU S s t ω - s * contW S t ω = (-(2 * s)) * lqJ S t ω := by unfold lqU; ring
  rw [e, enorm_mul]
  have h2 : ‖-(2 * s)‖ₑ ≤ 2 := by
    rw [← ofReal_norm, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact mul_le_mul' h2 (enorm_lqJ_le S ht ω)

/-- `𝔼|U_t - σ W_t|² ≤ 4κ` for `t ∈ [0, 1]` and `σ ∈ [0, 1]`. -/
lemma lintegral_lqU_sub_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, ‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 ∂P ≤ 4 * lqKappa S := by
  rw [lqKappa, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ω => ?_
  calc ‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 ≤ (2 * lqK S ω) ^ 2 := by
        gcongr; exact enorm_lqU_sub_le S hs hs1 ht ω
    _ = 4 * lqK S ω ^ 2 := by rw [mul_pow]; norm_num

lemma ennreal_sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have hsq : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [← ENNReal.rpow_natCast x 2]
    norm_num
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  simp only [hsq] at h
  rwa [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h

lemma ennreal_le_one_add_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · exact h.trans le_self_add
  · calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ 1 + x ^ 2 := le_add_self

omit [IsProbabilityMeasure P] in
lemma memLp_two_of_lintegral {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P < ∞) : MemLp f 2 P := by
  refine ⟨hf, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne

lemma lintegral_lqU_sq_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, ‖lqU S s t ω‖ₑ ^ 2 ∂P ≤ 2 * (4 * lqKappa S + 1) := by
  have hb : ∀ ω, ‖lqU S s t ω‖ₑ ^ 2 ≤
      2 * (‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 + ‖contW S t ω‖ₑ ^ 2) := fun ω => by
    refine le_trans ?_ (ennreal_sq_add_le _ _)
    gcongr
    calc ‖lqU S s t ω‖ₑ = ‖(lqU S s t ω - s * contW S t ω) + s * contW S t ω‖ₑ := by ring_nf
      _ ≤ ‖lqU S s t ω - s * contW S t ω‖ₑ + ‖s * contW S t ω‖ₑ := enorm_add_le _ _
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
  have hm : Measurable fun ω => ‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 :=
    ((measurable_lqU S s t).sub (measurable_const.mul (measurable_contW' S t))).enorm.pow_const 2
  rw [lintegral_add_left hm]
  gcongr
  · exact lintegral_lqU_sub_le S hs hs1 ht
  · rw [lintegral_contW_sq S ht.1]
    exact ENNReal.ofReal_le_one.2 ht.2

lemma memLp_lqU {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (lqU S s t) 2 P :=
  memLp_two_of_lintegral (measurable_lqU S s t).aestronglyMeasurable
    ((lintegral_lqU_sq_le S hs hs1 ht).trans_lt (by
      have := lintegral_lqK_sq_lt_top S
      exact ENNReal.mul_lt_top (by norm_num)
        (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) this, by norm_num⟩)))

/-- `𝔼[W_t] = 0`. -/
lemma integral_contW {t : ℝ} (ht : 0 ≤ t) : ∫ ω, contW S t ω ∂P = 0 := by
  rw [integral_congr_ae (contW_ae_eq S t)]
  rcases ht.eq_or_lt with rfl | hpos
  · rw [integral_congr_ae (S.motion.W 0).initial_zero]; simp
  · rw [← S.integral_increment 0 le_rfl hpos]
    refine integral_congr_ae ?_
    filter_upwards [(S.motion.W 0).initial_zero] with ω hω
    rw [hω, sub_zero]

lemma memLp_contW (t : ℝ) : MemLp (contW S t) 2 P :=
  (Martingale.brownianMotion_memLp_2 (S.motion.W 0) t).ae_eq (contW_ae_eq S t).symm

lemma integrable_integrand_lqI {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (Function.uncurry fun ω r => exp (2 * r) * contW S r ω)
      (P.prod (volume.restrict (Set.Ioc 0 t))) := by
  refine ⟨(measurable_integrand_lqI S).aestronglyMeasurable, ?_⟩
  change ∫⁻ z, ‖exp (2 * z.2) * contW S z.2 z.1‖ₑ ∂(P.prod (volume.restrict (Set.Ioc 0 t))) < ∞
  rw [lintegral_prod _ (measurable_integrand_lqI S).enorm.aemeasurable]
  have hb : ∀ ω, ∫⁻ r in Set.Ioc 0 t, ‖exp (2 * r) * contW S r ω‖ₑ ≤
      ENNReal.ofReal (exp 2) * lqK S ω := fun ω => by
    rw [lqK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono ((continuous_contW S ω).measurable.enorm.const_mul _)
      fun r hr => ?_).trans (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc le_rfl ht.2)))
    rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    gcongr
    linarith [hr.2, ht.2]
  refine (lintegral_mono hb).trans_lt ?_
  rw [lintegral_const_mul _ (measurable_lqK S)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc ∫⁻ ω, lqK S ω ∂P ≤ ∫⁻ ω, 1 + lqK S ω ^ 2 ∂P :=
        lintegral_mono fun ω => ennreal_le_one_add_sq _
    _ = 1 + ∫⁻ ω, lqK S ω ^ 2 ∂P := by
        rw [lintegral_add_left measurable_const]; simp
    _ < ∞ := ENNReal.add_lt_top.2 ⟨by norm_num, lintegral_lqK_sq_lt_top S⟩

/-- `𝔼[I_t] = 0`. -/
lemma integral_lqI {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ ω, lqI S t ω ∂P = 0 := by
  have e : ∀ ω, lqI S t ω = ∫ r in Set.Ioc 0 t, exp (2 * r) * contW S r ω := fun ω =>
    intervalIntegral.integral_of_le ht.1
  simp only [e]
  rw [integral_integral_swap (integrable_integrand_lqI S ht)]
  refine (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_).trans (integral_zero _ _)
  change ∫ ω, exp (2 * r) * contW S r ω ∂P = 0
  rw [integral_const_mul, integral_contW S hr.1.le, mul_zero]

lemma integrable_lqI {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Integrable (lqI S t) P := by
  have h := (integrable_integrand_lqI S ht).integral_prod_left
  refine h.congr (ae_of_all _ fun ω => ?_)
  exact (intervalIntegral.integral_of_le ht.1).symm

/-- `𝔼[U_t] = 0` for `t ∈ [0, 1]`. -/
lemma integral_lqU (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ ω, lqU S s t ω ∂P = 0 := by
  unfold lqU lqJ
  rw [integral_sub ((memLp_contW S t).integrable one_le_two |>.const_mul s)
    ((integrable_lqI S ht).const_mul _ |>.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_contW S ht.1, integral_lqI S ht]
  simp

/-! ### The solution -/

lemma setIntegral_oneVec (A : Set ℝ) (g : ℝ → ℝ) :
    ∫ r in A, oneVec (g r) = oneVec (∫ r in A, g r) := by
  have e : (fun r => oneVec (g r)) = fun r => g r • oneVec 1 :=
    funext fun r => by rw [← oneVec_smul, mul_one]
  rw [e, integral_smul_const, ← oneVec_smul, mul_one]

omit [IsProbabilityMeasure P] in
lemma integral_oneVec' (F : Ω → ℝ) : ∫ ω, oneVec (F ω) ∂P = oneVec (∫ ω, F ω ∂P) := by
  have e : (fun ω => oneVec (F ω)) = fun ω => F ω • oneVec 1 :=
    funext fun ω => by rw [← oneVec_smul, mul_one]
  rw [e, integral_smul_const, ← oneVec_smul, mul_one]

lemma integral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ r in Set.Icc a b, g r = ∫ r in a..b, g r := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

lemma lintegral_lintegral_lt_top_of_moment {V : ℝ → Ω → Vec 1}
    (hV : Measurable fun p : Ω × ℝ => V p.2 p.1) {c : ℝ≥0∞} (hc : c < ∞)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫⁻ ω, ‖V t ω‖ₑ ^ 2 ∂P ≤ c) :
    ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖V t ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  rw [lintegral_lintegral_swap (hV.enorm.pow_const 2).aemeasurable]
  calc ∫⁻ t in Set.Icc (0 : ℝ) 1, ∫⁻ ω, ‖V t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, c :=
        setLIntegral_mono measurable_const h
    _ < ∞ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top

lemma lqKappa_lt_top : lqKappa S < ∞ := lintegral_lqK_sq_lt_top S

/-- Second moments of `a + b U_t` for `|a| ≤ 4`, `|b| ≤ 2`, `t ∈ [0, 1]`, `σ ∈ [0, 1]`. -/
lemma lintegral_affine_lqU_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 2) :
    ∫⁻ ω, ‖a + b * lqU S s t ω‖ₑ ^ 2 ∂P ≤ 2 * (16 + 4 * (2 * (4 * lqKappa S + 1))) := by
  have hpt : ∀ ω, ‖a + b * lqU S s t ω‖ₑ ^ 2 ≤ 2 * (16 + 4 * ‖lqU S s t ω‖ₑ ^ 2) := fun ω => by
    refine le_trans ?_ (le_trans (ennreal_sq_add_le ‖a‖ₑ ‖b * lqU S s t ω‖ₑ) ?_)
    · gcongr; exact enorm_add_le _ _
    · gcongr
      · rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg a])
      · rw [enorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg b])
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
    lintegral_const_mul' _ _ (by norm_num)]
  simp only [lintegral_const, measure_univ, mul_one]
  gcongr
  exact lintegral_lqU_sq_le S hs hs1 ht

lemma inM2_affine {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {f : ℝ → ℝ} (hf : Continuous f)
    (hf4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ 4) {b : ℝ} (hb : |b| ≤ 2) :
    InM2 P S.filtration 1 fun t ω => oneVec (f t + b * lqU S s t ω) where
  adapted t ht := (continuous_oneVec.measurable.comp (measurable_const.add
    (measurable_const.mul (measurable_lqU_filtration S s ht.1)))).stronglyMeasurable
  measurable := by
    rw [extendByZero_eq_indicator]
    exact (continuous_oneVec.measurable.comp ((hf.measurable.comp measurable_snd).add
      (measurable_const.mul (measurable_uncurry_lqU S s)))).indicator (measurableSet_snd_Icc 1)
  sq_integrable := by
    refine lintegral_lintegral_lt_top_of_moment (continuous_oneVec.measurable.comp
      ((hf.measurable.comp measurable_snd).add (measurable_const.mul
        (measurable_uncurry_lqU S s)))) (c := 2 * (16 + 4 * (2 * (4 * lqKappa S + 1))))
      ?_ fun t ht => ?_
    · have := lqKappa_lt_top S
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨by norm_num,
        ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by norm_num)
          (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) this, by norm_num⟩))⟩)
    · simp only [enorm_oneVec]
      exact lintegral_affine_lqU_le S hs hs1 ht (hf4 t ht) hb

lemma lqX_eq (s t : ℝ) : lqX S s t = fun ω => oneVec (lqP t + 1 * lqU S s t ω) := by
  funext ω; simp [lqX]

lemma inM2_lqX {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : InM2 P S.filtration 1 (lqX S s) := by
  have h := inM2_affine S hs hs1 continuous_lqP
    (fun t ht => by rw [abs_of_nonneg (lqP_nonneg t)]; linarith [lqP_le ht.2 ht.1])
    (b := 1) (by norm_num)
  have e : lqX S s = fun t ω => oneVec (lqP t + 1 * lqU S s t ω) := by
    funext t ω; simp [lqX]
  rw [e]; exact h

lemma inM2_lqY {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : InM2 P S.filtration 1 (lqY S s) :=
  inM2_affine S hs hs1 continuous_lqQ (fun t ht => abs_lqQ_le ht.2 ht.1) (b := 2)
    (by norm_num)

lemma measurable_lqX (s t : ℝ) : Measurable (lqX S s t) :=
  continuous_oneVec.measurable.comp (measurable_const.add (measurable_lqU S s t))

lemma measurable_lqY (s t : ℝ) : Measurable (lqY S s t) :=
  continuous_oneVec.measurable.comp (measurable_const.add
    (measurable_const.mul (measurable_lqU S s t)))

/-- The mean of the `y`-marginal of the law of `Θ_t` is `q_t`. -/
lemma integral_y_law_lq {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, θ.y ∂(law P (tripleProcess (lqX S s) (lqY S s) (lqZ s) t)) = oneVec (lqQ t) := by
  have hm : AEMeasurable (tripleProcess (lqX S s) (lqY S s) (lqZ s) t) P :=
    (Triple.continuous_mk.measurable.comp ((measurable_lqX S s t).prodMk
      ((measurable_lqY S s t).prodMk measurable_const))).aemeasurable
  rw [integral_law hm Triple.continuous_y]
  simp only [tripleProcess, Triple.y_mk, lqY, integral_oneVec']
  rw [integral_add (integrable_const _) (((memLp_lqU S hs hs1 ht).integrable one_le_two).const_mul
    2), integral_const_mul, integral_lqU S s ht]
  simp

/-- The mean of `Y_t` is `q_t`. -/
lemma integral_lqY {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, lqY S s t ω 0 ∂P = lqQ t := by
  simp only [lqY, oneVec_apply]
  rw [integral_add (integrable_const _) (((memLp_lqU S hs hs1 ht).integrable one_le_two).const_mul
    2), integral_const_mul, integral_lqU S s ht]
  simp

/-- The triple `X = p + U`, `Y = q + 2U`, `Z = 2σ` solves (5.1) at `x_0 = T = c_α = 1`, `c_x = 4`,
`h̄ = 3`, `c_g = 2`, for `σ ∈ [0, 1]`. -/
theorem lqSolution_solves {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    SolvesMVFBSDE S 1 (lqInit 1) (lqGenerator Ω 1 s 4 3 2) (lqX S s) (lqY S s) (lqZ s) := by
  have hσ : IsItoIntegrand P S.filtration 1 fun t ω => (lqGenerator Ω 1 s 4 3 2).σ ω t
      (tripleProcess (lqX S s) (lqY S s) (lqZ s) t ω)
      (law P (tripleProcess (lqX S s) (lqY S s) (lqZ s) t)) :=
    isItoIntegrand_const S 1 (oneMat s)
  have hZ : IsItoIntegrand P S.filtration 1 (lqZ s) := isItoIntegrand_const S 1 (oneMat (2 * s))
  have hf : ∀ ω, Set.EqOn (fun t => (lqGenerator Ω 1 s 4 3 2).f ω t
      (tripleProcess (lqX S s) (lqY S s) (lqZ s) t ω)
      (law P (tripleProcess (lqX S s) (lqY S s) (lqZ s) t)))
      (fun t => oneVec (4 * (lqP t + lqU S s t ω) + 3 * lqQ t)) (Set.Icc 0 1) := by
    intro ω t ht
    simp only [lqGenerator, tripleProcess, Triple.x_mk]
    rw [integral_y_law_lq S hs hs1 ht, lqX, ← oneVec_smul, div_one, ← oneVec_smul, ← oneVec_add]
  refine
    { X_mem := inM2_lqX S hs hs1
      Y_mem := inM2_lqY S hs hs1
      Z_mem := hZ
      σ_mem := hσ
      b_integrable := ae_of_all _ fun ω => ?_
      f_integrable := ae_of_all _ fun ω => ?_
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · refine Continuous.integrableOn_Icc ?_
    simp only [lqGenerator, tripleProcess, Triple.y_mk, lqY]
    have := continuous_lqU S s ω
    have := continuous_lqQ
    have := continuous_oneVec
    fun_prop
  · refine IntegrableOn.congr_fun ?_ (hf ω).symm measurableSet_Icc
    exact (continuous_oneVec.comp ((continuous_const.mul (continuous_lqP.add
      (continuous_lqU S s ω))).add (continuous_const.mul continuous_lqQ))).integrableOn_Icc
  · filter_upwards [itoIntegral_oneMat_const S ht s hσ] with ω hω
    have hω' : S.itoIntegral hσ t ω = oneVec (s * contW S t ω) := hω
    rw [hω']
    have e : (fun r => (lqGenerator Ω 1 s 4 3 2).b ω r
        (tripleProcess (lqX S s) (lqY S s) (lqZ s) r ω)
        (law P (tripleProcess (lqX S s) (lqY S s) (lqZ s) r)))
        = fun r => oneVec (-(lqQ r + 2 * lqU S s r ω)) := by
      funext r
      simp only [lqGenerator, tripleProcess, Triple.y_mk, lqY, div_one, one_smul]
      ext i; simp
    rw [e, setIntegral_oneVec, integral_Icc_eq_intervalIntegral ht.1, lqInit, lqX,
      ← oneVec_add, ← oneVec_add]
    congr 1
    have h1 := lqP_eq_integral t
    have h2 := lqU_add_integral S s ω t
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
      (continuous_lqQ.intervalIntegrable 0 t)
      (((continuous_lqU S s ω).intervalIntegrable 0 t).const_mul 2),
      intervalIntegral.integral_const_mul]
    linarith
  · filter_upwards [itoIntegral_oneMat_const S ht (2 * s) hZ,
      itoIntegral_oneMat_const S ⟨zero_le_one, le_rfl⟩ (2 * s) hZ] with ω hωt hω1
    have hωt' : S.itoIntegral hZ t ω = oneVec (2 * s * contW S t ω) := hωt
    have hω1' : S.itoIntegral hZ 1 ω = oneVec (2 * s * contW S 1 ω) := hω1
    rw [hωt', hω1', setIntegral_congr_fun measurableSet_Icc (fun r hr => hf ω
      ⟨ht.1.trans hr.1, hr.2⟩), setIntegral_oneVec, integral_Icc_eq_intervalIntegral ht.2]
    simp only [lqGenerator, lqX, lqY]
    rw [← oneVec_smul, ← oneVec_add, ← oneVec_sub, ← oneVec_sub]
    congr 1
    have h1 := lqQ_eq_integral t
    have h2 := lqU_add_integral S s ω t
    have h3 := lqU_add_integral S s ω 1
    have hU : IntervalIntegrable (fun r => lqU S s r ω) volume 0 t :=
      (continuous_lqU S s ω).intervalIntegrable 0 t
    have hU' : IntervalIntegrable (fun r => lqU S s r ω) volume t 1 :=
      (continuous_lqU S s ω).intervalIntegrable t 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hU hU'
    have e : ∫ r in t..1, (4 * (lqP r + lqU S s r ω) + 3 * lqQ r)
        = (∫ r in t..1, (4 * lqP r + 3 * lqQ r)) + 4 * ∫ r in t..1, lqU S s r ω := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · congr 1; funext r; ring
      · exact (by have := continuous_lqP; have := continuous_lqQ; fun_prop :
          Continuous fun r => 4 * lqP r + 3 * lqQ r).intervalIntegrable t 1
      · exact hU'.const_mul 4
    rw [e]
    linarith

end MVFBSDE
