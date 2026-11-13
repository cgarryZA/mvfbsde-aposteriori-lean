/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQGeneral
import MVFBSDEContinuous.Examples5.LQGeneralZ
import MVFBSDEContinuous.Examples5.LQSolution
import MVFBSDEContinuous.TimeError.Drift

/-!
# The control of every solution of (5.1)

Where `η` has no pole on `[0, T]` (for instance for `c_g ≥ 0`), every solution `(X, Y, Z)` of
(5.1) (arXiv v3, lines 3264–3338) has `Z = σ η` `dt ⊗ dP`-almost everywhere on `[0, T] × Ω`.

With `M = ∫ Z dW`, the backward equation, the decoupling `Y = η X + ξ` (`lq_decouple_of_den`)
and the forward equation give, for `0 ≤ t ≤ u ≤ T`, almost surely
`M_u - M_t - σ η_u (W_u - W_t) = -(η_u/c_α) ∫_t^u Y + (η_u - η_t) X_t + (ξ_u - ξ_t) + ∫_t^u f`,
whose second moment is `O((u - t) 𝔼 ∫_t^u (|X|² + |Y|²) + (u - t)²)`, since `η` and `ξ` are
Lipschitz on `[0, T]` and `𝔼|X_t|²` is bounded. `ae_eq_of_increment_bound` concludes.

* `abs_sub_le_of_hasDerivAt`: a mean value bound.
* `lq_Z_of_den`, `lq_Z_of_nonneg`: the control.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace MVFBSDE

/-- A mean value bound: `|f u - f t| ≤ L (u - t)` when `|f'| ≤ L` inside `[a, b]`. -/
lemma abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b L : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hL : ∀ x ∈ Ioo a b, |f' x| ≤ L) {t u : ℝ}
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (htu : t ≤ u) : |f u - f t| ≤ L * (u - t) := by
  rcases htu.eq_or_lt with h | h
  · subst h; simp
  · obtain ⟨x, hx, hfx⟩ := exists_hasDerivAt_eq_slope f f' h
      (hf.mono (Icc_subset_Icc ht.1 hu.2))
      (fun x hx => hd x ⟨ht.1.trans_lt hx.1, hx.2.trans_le hu.2⟩)
    have hx' : x ∈ Ioo a b := ⟨ht.1.trans_lt hx.1, hx.2.trans_le hu.2⟩
    have hpos : 0 < u - t := sub_pos.2 h
    rw [eq_div_iff hpos.ne'] at hfx
    rw [← hfx, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hL x hx') hpos.le

/-- A function continuous on a compact interval is bounded there. -/
lemma exists_abs_le_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ L, 0 ≤ L ∧ ∀ x ∈ Icc a b, |f x| ≤ L := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max L 0, le_max_right _ _, fun x hx => (hL x hx).trans (le_max_left _ _)⟩

lemma integral_vec1_apply' {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → Vec 1) :
    (∫ x, F x ∂μ) 0 = ∫ x, F x 0 ∂μ := by
  have e : F = fun x => oneVec (F x 0) := funext fun x => eq_oneVec _
  have e2 : (fun x => oneVec (F x 0)) = fun x => F x 0 • oneVec 1 :=
    funext fun x => by rw [← oneVec_smul, mul_one]
  conv_lhs => rw [e, e2]
  rw [integral_smul_const]
  simp

lemma ennreal_sq_add3_le (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h := ItoStep.sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 3)) ![a, b, c]
  simpa [Fin.sum_univ_three] using h

lemma ennreal_sq_add4_le (a b c e : ℝ≥0∞) :
    (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  have h := ItoStep.sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 4)) ![a, b, c, e]
  simpa [Fin.sum_univ_four] using h

/-- The square of an integral over an interval: `|∫_I g|² ≤ |I| ∫_I |g|²`. -/
lemma nnnorm_setIntegral_sq_le (g : ℝ → ℝ) {a b : ℝ} :
    (‖∫ v in Ioc a b, g v‖₊ : ℝ≥0∞) ^ 2
      ≤ ENNReal.ofReal (b - a) * ∫⁻ v in Ioc a b, (‖g v‖₊ : ℝ≥0∞) ^ 2 := by
  have h1 : (‖∫ v in Ioc a b, g v‖₊ : ℝ≥0∞) ≤ ∫⁻ v in Ioc a b, (‖g v‖₊ : ℝ≥0∞) := by
    rw [← enorm_eq_nnnorm]
    simpa [enorm_eq_nnnorm] using
      enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc a b)) g
  by_cases hg : AEStronglyMeasurable g (volume.restrict (Ioc a b))
  · refine (pow_le_pow_left' h1 2).trans ?_
    have := ItoStep.sq_setLIntegral_le (volume.restrict (Ioc a b))
      (g := fun v => (‖g v‖₊ : ℝ≥0∞)) hg.aemeasurable.nnnorm.coe_nnreal_ennreal
    simpa [Real.volume_Ioc] using this
  · rw [integral_non_aestronglyMeasurable hg]
    simp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : BrownianSetting P 1} {x0 T cα s cx h cg : ℝ}
  {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}

variable (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
include hsol

/-- The means of a solution of (5.1) are differentiable inside `[0, T]`. -/
lemma lq_means_deriv (hT : 0 ≤ T) :
    ContinuousOn (fun u => ∫ ω, X u ω 0 ∂P) (Icc 0 T) ∧
    ContinuousOn (fun u => ∫ ω, Y u ω 0 ∂P) (Icc 0 T) ∧
    (∀ r ∈ Ioo 0 T, HasDerivAt (fun u => ∫ ω, X u ω 0 ∂P) (-(1 / cα) * ∫ ω, Y r ω 0 ∂P) r) ∧
    (∀ r ∈ Ioo 0 T, HasDerivAt (fun u => ∫ ω, Y u ω 0 ∂P)
      (-(cx * ∫ ω, X r ω 0 ∂P + h / cα * ∫ ω, Y r ω 0 ∂P)) r) := by
  obtain ⟨hF0, hB0, hI0, -, -⟩ := lq_tested hsol (t := 0) ⟨le_rfl, hT⟩
    (A := univ) MeasurableSet.univ
  simp only [setIntegral_univ, probReal_univ, mul_one] at hF0 hB0 hI0
  have hF' : ∀ u ∈ Icc 0 T, ∫ ω, X u ω 0 ∂P
      = ∫ ω, X 0 ω 0 ∂P + ∫ v in (0 : ℝ)..u, (-(1 / cα) * ∫ ω, Y v ω 0 ∂P) := fun u hu => by
    rw [hF0 u hu, intervalIntegral.integral_const_mul]; ring
  have hpc := continuousOn_primitive_left' hT (hI0.const_mul (-(1 / cα))) hF'
  have hmc := continuousOn_primitive_right' hT
    (((hpc.intervalIntegrable_of_Icc hT).const_mul cx).add (hI0.const_mul (h / cα))) hB0
  refine ⟨hpc, hmc, fun r hr => ?_, fun r hr => ?_⟩
  · exact hasDerivAt_primitive_left' (hmc.const_smul (-(1 / cα))) hF' hr
  · exact hasDerivAt_primitive_right' ((hpc.const_smul cx).add (hmc.const_smul (h / cα))) hB0 hr


/-- `𝔼|X_t|²` is bounded on `[0, T]`. -/
lemma lq_X_sq_bound (hT : 0 ≤ T) (hcα : 0 < cα) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∫⁻ ω, (‖X t ω 0‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ ENNReal.ofReal B := by
  set Ky := ∫⁻ ω, ∫⁻ v in Icc 0 T, ‖Y v ω‖ₑ ^ 2 ∂volume ∂P
  have hKy : Ky ≠ ∞ := hsol.Y_mem.sq_integrable.ne
  refine ⟨3 * (x0 ^ 2 + (1 / cα) ^ 2 * T * Ky.toReal + s ^ 2 * T), by positivity, ?_⟩
  intro t ht
  have hI := itoIntegral_oneMat_const S ht s hsol.σ_mem
  have hX : ∀ᵐ ω ∂P, X t ω 0 = x0 + -(1 / cα) * (∫ v in Ioc 0 t, Y v ω 0)
      + s * contW S t ω := by
    filter_upwards [hsol.forward t ht, hI] with ω h1 h2
    rw [h1, PiLp.add_apply, PiLp.add_apply, integral_vec1_apply']
    erw [h2]
    simp only [lqGenerator, lqInit, oneVec_apply, integral_Icc_eq_integral_Ioc, tripleProcess,
      Triple.y_mk, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [integral_neg, integral_const_mul]
    ring
  have hpt : ∀ᵐ ω ∂P, (‖X t ω 0‖₊ : ℝ≥0∞) ^ 2 ≤ 3 * (ENNReal.ofReal (x0 ^ 2)
      + ENNReal.ofReal ((1 / cα) ^ 2) * (ENNReal.ofReal T
        * ∫⁻ v in Icc 0 T, ‖Y v ω‖ₑ ^ 2) + ENNReal.ofReal (s ^ 2) * ‖contW S t ω‖ₑ ^ 2) := by
    filter_upwards [hX] with ω hω
    rw [hω]
    refine le_trans ?_ (le_trans (ennreal_sq_add3_le (‖x0‖₊ : ℝ≥0∞)
      (‖-(1 / cα) * (∫ v in Ioc 0 t, Y v ω 0)‖₊) (‖s * contW S t ω‖₊)) ?_)
    · gcongr
      have h1 := nnnorm_add_le (x0 + -(1 / cα) * (∫ v in Ioc 0 t, Y v ω 0)) (s * contW S t ω)
      have h2 := nnnorm_add_le x0 (-(1 / cα) * (∫ v in Ioc 0 t, Y v ω 0))
      have h3 := ENNReal.coe_le_coe.2 (h1.trans (add_le_add h2 le_rfl))
      simpa only [ENNReal.coe_add] using h3
    · gcongr
      · rw [LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
      · rw [nnnorm_mul, ENNReal.coe_mul, mul_pow,
          ← LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq, nnnorm_neg]
        gcongr
        refine (nnnorm_setIntegral_sq_le _).trans ?_
        gcongr
        · linarith [ht.2]
        · exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
        · rw [← enorm_eq_nnnorm, ← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)
      · rw [nnnorm_mul, ENNReal.coe_mul, mul_pow,
          ← LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq, enorm_eq_nnnorm]
  refine (lintegral_mono_ae hpt).trans ?_
  have hW : Measurable fun ω => ENNReal.ofReal (s ^ 2) * ‖contW S t ω‖ₑ ^ 2 :=
    ((measurable_contW' S t).enorm.pow_const 2).const_mul _
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ hW.aemeasurable,
    lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one, lintegral_contW_sq S ht.1]
  have hKeq : (∫⁻ a, ∫⁻ v in Icc 0 T, ‖Y v a‖ₑ ^ 2 ∂volume ∂P) = ENNReal.ofReal Ky.toReal :=
    (ENNReal.ofReal_toReal hKy).symm
  rw [hKeq, ← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (sq_nonneg _) (mul_nonneg hT ENNReal.toReal_nonneg)),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sq_nonneg _) ht.1),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : s ^ 2 * t ≤ s ^ 2 * T := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)
  nlinarith [ENNReal.toReal_nonneg (a := Ky)]


/-- The forward component of (5.1) in terms of the continuous version of `W`. -/
lemma lq_X_repr {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, X t ω 0 = x0 + -(1 / cα) * (∫ v in Ioc 0 t, Y v ω 0) + s * contW S t ω := by
  have hI := itoIntegral_oneMat_const S ht s hsol.σ_mem
  filter_upwards [hsol.forward t ht, hI] with ω h1 h2
  rw [h1, PiLp.add_apply, PiLp.add_apply, integral_vec1_apply']
  erw [h2]
  simp only [lqGenerator, lqInit, oneVec_apply, integral_Icc_eq_integral_Ioc, tripleProcess,
    Triple.y_mk, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [integral_neg, integral_const_mul]
  ring

/-- The backward component of (5.1): `Y_t = c_g X_T + ∫_t^T (c_x X + (h̄/c_α) 𝔼[Y]) - (M_T - M_t)`
on `[0, T]`, almost surely. -/
lemma lq_Y_repr {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Y t ω 0 = cg * X T ω 0
      + (∫ v in Ioc t T, (cx * X v ω 0 + h / cα * ∫ ω', Y v ω' 0 ∂P))
      - (S.itoIntegral hsol.Z_mem T ω 0 - S.itoIntegral hsol.Z_mem t ω 0) := by
  filter_upwards [hsol.backward t ht] with ω h1
  rw [h1, PiLp.sub_apply, PiLp.add_apply, integral_vec1_apply', integral_Icc_eq_integral_Ioc,
    PiLp.sub_apply]
  have e2 : ∫ v in Ioc t T, (lqGenerator Ω cα s cx h cg).f ω v (tripleProcess X Y Z v ω)
      (law P (tripleProcess X Y Z v)) 0
      = ∫ v in Ioc t T, (cx * X v ω 0 + h / cα * ∫ ω', Y v ω' 0 ∂P) :=
    setIntegral_congr_fun measurableSet_Ioc fun v hv =>
      lq_driverAt hsol ⟨ht.1.trans hv.1.le, hv.2⟩ ω
  rw [e2]
  simp [lqGenerator]

/-- If `η` has no pole on `[t₀, T]`, `t₀ ≥ 0`, then `η` is bounded and Lipschitz there, the
mean of `Y` is bounded on `[0, T]`, and `ξ` (built from the mean of `Y`) is Lipschitz on
`[t₀, T]`. -/
lemma lq_regular (hT : 0 ≤ T) (hcα : 0 < cα) (hcx : 0 < cx) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hη : ∀ r ∈ Icc t₀ T, lqEtaDen cα cx cg T r ≠ 0) :
    ∃ A L L' Mm : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ 0 ≤ L' ∧ 0 ≤ Mm ∧
      (∀ r ∈ Icc t₀ T, |lqEta cα cx cg T r| ≤ A) ∧
      (∀ r ∈ Icc 0 T, |∫ ω, Y r ω 0 ∂P| ≤ Mm) ∧
      (∀ t u, t ∈ Icc t₀ T → u ∈ Icc t₀ T → t ≤ u →
        |lqEta cα cx cg T u - lqEta cα cx cg T t| ≤ L * (u - t)) ∧
      (∀ t u, t ∈ Icc t₀ T → u ∈ Icc t₀ T → t ≤ u →
        |lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) u
          - lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) t| ≤ L' * (u - t)) := by
  set η := lqEta cα cx cg T
  set m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
  set p : ℝ → ℝ := fun r => ∫ ω, X r ω 0 ∂P
  obtain ⟨hpc, hmc, hp', hm'⟩ := lq_means_deriv hsol hT
  have hηc : ContinuousOn η (Icc t₀ T) := continuousOn_lqEta_of_den hcα hcx hη
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc ht₀ le_rfl
  have hsub' : Ioo t₀ T ⊆ Ioo 0 T := Ioo_subset_Ioo ht₀ le_rfl
  obtain ⟨A, hA0, hA⟩ := exists_abs_le_of_continuousOn hηc
  obtain ⟨Mm, hM0, hM⟩ := exists_abs_le_of_continuousOn hmc
  obtain ⟨L, hL0, hL⟩ := exists_abs_le_of_continuousOn (f := fun r => η r ^ 2 / cα - cx)
    ((hηc.pow 2).div_const _ |>.sub continuousOn_const)
  have hξeq : ∀ r ∈ Icc t₀ T, lqXi cα cx h cg T m r = m r - η r * p r := by
    intro r hr
    have hr0 := hsub hr
    obtain ⟨-, -, -, hXi, -⟩ := lq_tested hsol hr0 (A := univ) MeasurableSet.univ
    have := integral_congr_ae (lq_decouple_of_den_Icc hsol hcα hcx hr0
      fun q hq => hη q ⟨hr.1.trans hq.1, hq.2⟩)
    rw [integral_add ((hXi r hr0).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at this
    simp only [m, p, η] at this ⊢
    linarith
  set f' : ℝ → ℝ := fun r => -(cx * p r + h / cα * m r)
    - ((η r ^ 2 / cα - cx) * p r + η r * (-(1 / cα) * m r))
  have hf'c : ContinuousOn f' (Icc t₀ T) :=
    ((((hpc.mono hsub).const_smul cx).add ((hmc.mono hsub).const_smul (h / cα))).neg).sub
      (((((hηc.pow 2).div_const _).sub continuousOn_const).mul (hpc.mono hsub)).add
        (hηc.mul ((hmc.mono hsub).const_smul (-(1 / cα)))))
  obtain ⟨L', hL'0, hL'⟩ := exists_abs_le_of_continuousOn hf'c
  refine ⟨A, L, L', Mm, hA0, hL0, hL'0, hM0, hA, hM, fun t u ht hu htu => ?_,
    fun t u ht hu htu => ?_⟩
  · exact abs_sub_le_of_hasDerivAt hηc
      (fun x hx => lqEta_hasDerivAt_of_den hcα hcx (hη x (Ioo_subset_Icc_self hx)))
      (fun x hx => hL x (Ioo_subset_Icc_self hx)) ht hu htu
  · rw [hξeq u hu, hξeq t ht]
    refine abs_sub_le_of_hasDerivAt (f := fun r => m r - η r * p r) (f' := f')
      ((hmc.mono hsub).sub (hηc.mul (hpc.mono hsub))) (fun x hx => ?_)
      (fun x hx => hL' x (Ioo_subset_Icc_self hx)) ht hu htu
    exact (hm' x (hsub' hx)).sub
      ((lqEta_hasDerivAt_of_den hcα hcx (hη x (Ioo_subset_Icc_self hx))).mul (hp' x (hsub' hx)))

set_option maxHeartbeats 400000 in
-- The bound is one long chain of estimates in `ℝ≥0∞`.
/-- The increments of `M = ∫ Z dW` against `σ η_u (W_u - W_t)` for `t₀ ≤ t ≤ u ≤ T`, where `η`
has no pole on `[t₀, T]`, `t₀ ≥ 0`. -/
theorem lq_increment_bound (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hη : ∀ r ∈ Icc t₀ T, lqEtaDen cα cx cg T r ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ G : ℝ → ℝ, MonotoneOn G (Icc 0 T) ∧ ∀ t u, t₀ ≤ t → t ≤ u → u ≤ T →
      ∫⁻ ω, (‖S.itoIntegral hsol.Z_mem u ω 0 - S.itoIntegral hsol.Z_mem t ω 0
        - ∑ l : Fin 1, (fun r (_ : Fin 1) => s * lqEta cα cx cg T r) u l
          * ((S.motion.W l).W u ω - (S.motion.W l).W t ω)‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ ENNReal.ofReal (K * (u - t) * (G u - G t) + K * (u - t) ^ 2) := by
  set η := lqEta cα cx cg T
  set m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
  set ξ := lqXi cα cx h cg T m
  obtain ⟨A, L, L', Mm, hA0, hL0, hL'0, hM0, hA, hM, hLη, hLξ⟩ :=
    lq_regular hsol hT.le hcα hcx ht₀ hη
  obtain ⟨B, hB0, hB⟩ := lq_X_sq_bound hsol hT.le hcα
  obtain ⟨-, hmc, -, -⟩ := lq_means_deriv hsol hT.le
  -- the energy
  set q : Ω × ℝ → ℝ≥0∞ := fun p => (‖extendByZero T Y p.2 p.1 0‖₊ : ℝ≥0∞) ^ 2
    + (‖extendByZero T X p.2 p.1 0‖₊ : ℝ≥0∞) ^ 2 with hq
  have hYe : Measurable fun p : Ω × ℝ => extendByZero T Y p.2 p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.measurable.comp
      hsol.Y_mem.measurable
  have hXe : Measurable fun p : Ω × ℝ => extendByZero T X p.2 p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.measurable.comp
      hsol.X_mem.measurable
  have hqm : Measurable q := (hYe.nnnorm.coe_nnreal_ennreal.pow_const 2).add
    (hXe.nnnorm.coe_nnreal_ennreal.pow_const 2)
  set GE : ℝ → ℝ≥0∞ := fun r => ∫⁻ ω, ∫⁻ v in Icc 0 r, q (ω, v) ∂volume ∂P
  have hcomp : ∀ {k : ℕ} {U : ℝ → Ω → Vec k} (hU : InM2 P S.filtration T U) (a : Fin k),
      ∫⁻ ω, ∫⁻ v in Icc 0 T, (‖extendByZero T U v ω a‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ∞ := by
    intro k U hU a
    refine lt_of_le_of_lt (lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc
      fun v hv => ?_) hU.sq_integrable
    simp only [extendByZero, Set.indicator_of_mem hv]
    rw [← enorm_eq_nnnorm, ← ofReal_norm, ← ofReal_norm]
    gcongr
    exact PiLp.norm_apply_le _ _
  have hGET : GE T ≠ ∞ := by
    have e : GE T = ∫⁻ p, q p ∂(P.prod (volume.restrict (Icc 0 T))) :=
      (lintegral_prod _ hqm.aemeasurable).symm
    rw [e, lintegral_add_left (hYe.nnnorm.coe_nnreal_ennreal.pow_const 2),
      lintegral_prod _ (hYe.nnnorm.coe_nnreal_ennreal.pow_const 2).aemeasurable,
      lintegral_prod _ (hXe.nnnorm.coe_nnreal_ennreal.pow_const 2).aemeasurable]
    exact (ENNReal.add_lt_top.2 ⟨hcomp hsol.Y_mem 0, hcomp hsol.X_mem 0⟩).ne
  have hGEmono : ∀ r₁ r₂, r₁ ≤ r₂ → GE r₁ ≤ GE r₂ := fun r₁ r₂ h =>
    lintegral_mono fun ω => lintegral_mono_set (Icc_subset_Icc le_rfl h)
  have hGEfin : ∀ r ≤ T, GE r ≠ ∞ := fun r hr => ne_top_of_le_ne_top hGET (hGEmono r T hr)
  set G : ℝ → ℝ := fun r => (GE r).toReal
  have hGm : MonotoneOn G (Icc 0 T) := fun r₁ h₁ r₂ h₂ h =>
    ENNReal.toReal_mono (hGEfin r₂ h₂.2) (hGEmono r₁ r₂ h)
  have hQ : ∀ t u, 0 ≤ t → t ≤ u → u ≤ T → ∫⁻ ω, ∫⁻ v in Ioc t u, q (ω, v) ∂volume ∂P
      = ENNReal.ofReal (G u - G t) := by
    intro t u ht htu hu
    have hsplit : GE u = GE t + ∫⁻ ω, ∫⁻ v in Ioc t u, q (ω, v) ∂volume ∂P := by
      simp only [GE]
      rw [← lintegral_add_left (hqm.lintegral_prod_right'
        (ν := volume.restrict (Icc 0 t)))]
      refine lintegral_congr fun ω => ?_
      rw [← Icc_union_Ioc_eq_Icc ht htu, lintegral_union measurableSet_Ioc
        (Set.disjoint_left.2 fun v hv hv' => (not_lt.2 hv.2) hv'.1)]
    have hfin := hGEfin u hu
    rw [hsplit] at hfin
    simp only [G]
    rw [hsplit, ENNReal.toReal_add (ENNReal.add_ne_top.1 hfin).1 (ENNReal.add_ne_top.1 hfin).2,
      add_sub_cancel_left, ENNReal.ofReal_toReal (ENNReal.add_ne_top.1 hfin).2]
  -- constants
  set a1 := (A / cα) ^ 2
  set a2 := L ^ 2
  set a3 := L' ^ 2
  set a4 := cx ^ 2
  set a5 := (h / cα * Mm) ^ 2
  refine ⟨4 * (a1 + 2 * a4) + 4 * (a2 * B + a3 + 2 * a5), by positivity, G, hGm,
    fun t u ht₀t htu hu => ?_⟩
  have ht : 0 ≤ t := ht₀.trans ht₀t
  have ht' : t ∈ Icc 0 T := ⟨ht, htu.trans hu⟩
  have hu' : u ∈ Icc 0 T := ⟨ht.trans htu, hu⟩
  have ht'' : t ∈ Icc t₀ T := ⟨ht₀t, htu.trans hu⟩
  have hu'' : u ∈ Icc t₀ T := ⟨ht₀t.trans htu, hu⟩
  set δ := u - t
  have hδ : 0 ≤ δ := sub_nonneg.2 htu
  set M := fun r ω => S.itoIntegral hsol.Z_mem r ω 0
  -- the pointwise bound
  have hYi := (hsol.Y_mem.integrable_apply 0).prod_right_ae
  have hXi := (hsol.X_mem.integrable_apply 0).prod_right_ae
  have hmi : IntegrableOn m (Icc 0 T) := hmc.integrableOn_Icc
  have hpt : ∀ᵐ ω ∂P, (‖M u ω - M t ω - ∑ l : Fin 1, (fun r (_ : Fin 1) => s * η r) u l
        * ((S.motion.W l).W u ω - (S.motion.W l).W t ω)‖₊ : ℝ≥0∞) ^ 2
      ≤ 4 * (ENNReal.ofReal (a1 * δ) + ENNReal.ofReal (2 * a4 * δ))
          * (∫⁻ v in Ioc t u, q (ω, v))
        + 4 * ENNReal.ofReal (a2 * δ ^ 2) * (‖X t ω 0‖₊ : ℝ≥0∞) ^ 2
        + 4 * (ENNReal.ofReal (a3 * δ ^ 2) + ENNReal.ofReal (2 * a5 * δ ^ 2)) := by
    filter_upwards [lq_X_repr hsol ht', lq_X_repr hsol hu', lq_Y_repr hsol ht',
      lq_Y_repr hsol hu',
      lq_decouple_of_den_Icc hsol hcα hcx ht' fun r hr => hη r ⟨ht₀t.trans hr.1, hr.2⟩,
      lq_decouple_of_den_Icc hsol hcα hcx hu' fun r hr => hη r ⟨hu''.1.trans hr.1, hr.2⟩,
      contW_ae_eq S t, contW_ae_eq S u, hYi, hXi]
      with ω hXt hXu hYt hYu hDt hDu hWt hWu hYω hXω
    set f : ℝ → ℝ := fun v => cx * X v ω 0 + h / cα * m v
    have hfω : IntegrableOn f (Icc 0 T) := (hXω.const_mul cx).add (hmi.const_mul _)
    set JY := ∫ v in Ioc t u, Y v ω 0
    set Jf := ∫ v in Ioc t u, f v
    have hsubI : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → uIcc a b ⊆ uIcc 0 T := fun ha hab hb => by
      rw [uIcc_of_le hab, uIcc_of_le hT.le]; exact Icc_subset_Icc ha hb
    have hJY : (∫ v in Ioc 0 u, Y v ω 0) - (∫ v in Ioc 0 t, Y v ω 0) = JY := by
      have hI : IntervalIntegrable (fun v => Y v ω 0) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hYω
      simp only [JY, ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le htu,
        ← intervalIntegral.integral_of_le (ht.trans htu)]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hI.mono_set (hsubI le_rfl ht (htu.trans hu))) (hI.mono_set (hsubI ht htu hu))]
      ring
    have hJf : (∫ v in Ioc t T, f v) - (∫ v in Ioc u T, f v) = Jf := by
      have hI : IntervalIntegrable f volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hfω
      simp only [Jf, ← intervalIntegral.integral_of_le htu, ← intervalIntegral.integral_of_le hu,
        ← intervalIntegral.integral_of_le (htu.trans hu)]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hI.mono_set (hsubI ht htu hu)) (hI.mono_set (hsubI (ht.trans htu) hu le_rfl))]
      ring
    have hR : M u ω - M t ω - ∑ l : Fin 1, (fun r (_ : Fin 1) => s * η r) u l
        * ((S.motion.W l).W u ω - (S.motion.W l).W t ω)
        = -(η u / cα) * JY + (η u - η t) * X t ω 0 + (ξ u - ξ t) + Jf := by
      simp only [Fin.sum_univ_one, M]
      linear_combination hYt - hYu + hJf + hDu - hDt + η u * (hXu - hXt) - (η u / cα) * hJY
        + s * η u * (hWu - hWt)
    rw [hR]
    have hqY : ∀ v ∈ Ioc t u, (‖Y v ω 0‖₊ : ℝ≥0∞) ^ 2 ≤ q (ω, v) := fun v hv => by
      have hv' : v ∈ Icc 0 T := ⟨ht.trans hv.1.le, hv.2.trans hu⟩
      simp only [q, extendByZero, Set.indicator_of_mem hv']
      exact le_self_add
    have hqX : ∀ v ∈ Ioc t u, (‖X v ω 0‖₊ : ℝ≥0∞) ^ 2 ≤ q (ω, v) := fun v hv => by
      have hv' : v ∈ Icc 0 T := ⟨ht.trans hv.1.le, hv.2.trans hu⟩
      simp only [q, extendByZero, Set.indicator_of_mem hv']
      exact le_add_self
    have hT1 : (‖-(η u / cα) * JY‖₊ : ℝ≥0∞) ^ 2
        ≤ ENNReal.ofReal (a1 * δ) * (∫⁻ v in Ioc t u, q (ω, v)) := by
      rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
      have hη : (-(η u / cα)) ^ 2 ≤ a1 := by
        have := abs_le.1 (hA u hu'')
        rw [neg_sq, div_pow]
        simp only [a1, div_pow]
        exact div_le_div_of_nonneg_right (sq_le_sq' this.1 this.2) (by positivity)
      calc ENNReal.ofReal ((-(η u / cα)) ^ 2) * (‖JY‖₊ : ℝ≥0∞) ^ 2
          ≤ ENNReal.ofReal a1
            * (ENNReal.ofReal δ * (∫⁻ v in Ioc t u, (‖Y v ω 0‖₊ : ℝ≥0∞) ^ 2)) := by
            gcongr
            exact nnnorm_setIntegral_sq_le _
        _ ≤ ENNReal.ofReal a1 * (ENNReal.ofReal δ * (∫⁻ v in Ioc t u, q (ω, v))) := by
            gcongr 2
            exact setLIntegral_mono' measurableSet_Ioc hqY
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
    have hT2 : (‖(η u - η t) * X t ω 0‖₊ : ℝ≥0∞) ^ 2
        ≤ ENNReal.ofReal (a2 * δ ^ 2) * (‖X t ω 0‖₊ : ℝ≥0∞) ^ 2 := by
      rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
      gcongr
      have := hLη t u ht'' hu'' htu
      have h0 : 0 ≤ L * δ := by positivity
      calc (η u - η t) ^ 2 = |η u - η t| ^ 2 := (sq_abs _).symm
        _ ≤ (L * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = a2 * δ ^ 2 := by ring
    have hT3 : (‖ξ u - ξ t‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (a3 * δ ^ 2) := by
      rw [LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hLξ t u ht'' hu'' htu
      calc (ξ u - ξ t) ^ 2 = |ξ u - ξ t| ^ 2 := (sq_abs _).symm
        _ ≤ (L' * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = a3 * δ ^ 2 := by ring
    have hT4 : (‖Jf‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (2 * a4 * δ) * (∫⁻ v in Ioc t u, q (ω, v))
        + ENNReal.ofReal (2 * a5 * δ ^ 2) := by
      have hpf : ∀ v ∈ Ioc t u, (‖f v‖₊ : ℝ≥0∞) ^ 2
          ≤ ENNReal.ofReal (2 * a4) * q (ω, v) + ENNReal.ofReal (2 * a5) := by
        intro v hv
        have hv' : v ∈ Icc 0 T := ⟨ht.trans hv.1.le, hv.2.trans hu⟩
        refine le_trans ?_ (show ENNReal.ofReal (2 * a4) * (‖X v ω 0‖₊ : ℝ≥0∞) ^ 2
          + ENNReal.ofReal (2 * a5) ≤ _ by gcongr; exact hqX v hv)
        rw [LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq,
          LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm := abs_le.1 (hM v hv')
        have : (h / cα * m v) ^ 2 ≤ a5 := by
          simp only [a5, mul_pow]
          exact mul_le_mul_of_nonneg_left (sq_le_sq' hm.1 hm.2) (sq_nonneg _)
        simp only [f, a4]
        nlinarith [sq_nonneg (cx * X v ω 0 - h / cα * m v)]
      calc (‖Jf‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal δ * ∫⁻ v in Ioc t u, (‖f v‖₊ : ℝ≥0∞) ^ 2 :=
            nnnorm_setIntegral_sq_le _
        _ ≤ ENNReal.ofReal δ * ∫⁻ v in Ioc t u,
              (ENNReal.ofReal (2 * a4) * q (ω, v) + ENNReal.ofReal (2 * a5)) := by
            gcongr 1
            exact setLIntegral_mono' measurableSet_Ioc hpf
        _ = _ := by
            have e1 : ENNReal.ofReal (2 * a4 * δ) = ENNReal.ofReal (2 * a4) * ENNReal.ofReal δ :=
              ENNReal.ofReal_mul (by positivity)
            have e2 : ENNReal.ofReal (2 * a5 * δ ^ 2)
                = ENNReal.ofReal (2 * a5) * ENNReal.ofReal δ ^ 2 := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hδ]
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Ioc,
              e1, e2]
            ring
    have hsum : (‖-(η u / cα) * JY + (η u - η t) * X t ω 0 + (ξ u - ξ t) + Jf‖₊ : ℝ≥0∞) ^ 2
        ≤ 4 * ((‖-(η u / cα) * JY‖₊ : ℝ≥0∞) ^ 2 + (‖(η u - η t) * X t ω 0‖₊ : ℝ≥0∞) ^ 2
          + (‖ξ u - ξ t‖₊ : ℝ≥0∞) ^ 2 + (‖Jf‖₊ : ℝ≥0∞) ^ 2) := by
      refine le_trans ?_ (ennreal_sq_add4_le _ _ _ _)
      gcongr
      have h1 := nnnorm_add_le (-(η u / cα) * JY + (η u - η t) * X t ω 0 + (ξ u - ξ t)) Jf
      have h2 := nnnorm_add_le (-(η u / cα) * JY + (η u - η t) * X t ω 0) (ξ u - ξ t)
      have h3 := nnnorm_add_le (-(η u / cα) * JY) ((η u - η t) * X t ω 0)
      have h4 := ENNReal.coe_le_coe.2 (h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl))
        le_rfl))
      simpa only [ENNReal.coe_add] using h4
    refine hsum.trans ?_
    calc 4 * ((‖-(η u / cα) * JY‖₊ : ℝ≥0∞) ^ 2 + (‖(η u - η t) * X t ω 0‖₊ : ℝ≥0∞) ^ 2
          + (‖ξ u - ξ t‖₊ : ℝ≥0∞) ^ 2 + (‖Jf‖₊ : ℝ≥0∞) ^ 2)
        ≤ 4 * (ENNReal.ofReal (a1 * δ) * (∫⁻ v in Ioc t u, q (ω, v))
          + ENNReal.ofReal (a2 * δ ^ 2) * (‖X t ω 0‖₊ : ℝ≥0∞) ^ 2
          + ENNReal.ofReal (a3 * δ ^ 2) + (ENNReal.ofReal (2 * a4 * δ) * (∫⁻ v in Ioc t u, q (ω, v))
            + ENNReal.ofReal (2 * a5 * δ ^ 2))) := by
          gcongr 4 * (?_ + ?_ + ?_ + ?_)
      _ = _ := by ring
  have hQm : Measurable fun ω => ∫⁻ v in Ioc t u, q (ω, v) := hqm.lintegral_prod_right'
  have hXm : Measurable fun ω => (‖X t ω 0‖₊ : ℝ≥0∞) ^ 2 :=
    (((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_of_inM2 hsol.X_mem ht')).nnnorm.coe_nnreal_ennreal.pow_const 2)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_left (hQm.const_mul _),
    lintegral_const_mul _ hQm, lintegral_const_mul _ hXm, lintegral_const, measure_univ,
    mul_one, hQ t u ht htu hu]
  have hg0 : 0 ≤ G u - G t := sub_nonneg.2 (hGm ht' hu' htu)
  calc 4 * (ENNReal.ofReal (a1 * δ) + ENNReal.ofReal (2 * a4 * δ)) * ENNReal.ofReal (G u - G t)
        + 4 * ENNReal.ofReal (a2 * δ ^ 2) * ∫⁻ ω, (‖X t ω 0‖₊ : ℝ≥0∞) ^ 2 ∂P
        + 4 * (ENNReal.ofReal (a3 * δ ^ 2) + ENNReal.ofReal (2 * a5 * δ ^ 2))
      ≤ 4 * (ENNReal.ofReal (a1 * δ) + ENNReal.ofReal (2 * a4 * δ)) * ENNReal.ofReal (G u - G t)
        + 4 * ENNReal.ofReal (a2 * δ ^ 2) * ENNReal.ofReal B
        + 4 * (ENNReal.ofReal (a3 * δ ^ 2) + ENNReal.ofReal (2 * a5 * δ ^ 2)) := by
        gcongr
        exact hB t ht'
    _ = ENNReal.ofReal (4 * ((a1 * δ + 2 * a4 * δ) * (G u - G t)) + 4 * (a2 * δ ^ 2 * B)
          + 4 * (a3 * δ ^ 2 + 2 * a5 * δ ^ 2)) := by
        have h4 : ENNReal.ofReal 4 = 4 := by simp
        have ex : ENNReal.ofReal (a1 * δ + 2 * a4 * δ)
            = ENNReal.ofReal (a1 * δ) + ENNReal.ofReal (2 * a4 * δ) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
        have ez : ENNReal.ofReal (a3 * δ ^ 2 + 2 * a5 * δ ^ 2)
            = ENNReal.ofReal (a3 * δ ^ 2) + ENNReal.ofReal (2 * a5 * δ ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ a1 * δ + 2 * a4 * δ),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ a2 * δ ^ 2), ex, ez, h4]
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ (a2 * B + a3 + 2 * a5) * δ * (G u - G t) := by positivity
        have h2 : 0 ≤ (a1 + 2 * a4) * δ ^ 2 := by positivity
        have e : (4 * (a1 + 2 * a4) + 4 * (a2 * B + a3 + 2 * a5)) * δ * (G u - G t)
            + (4 * (a1 + 2 * a4) + 4 * (a2 * B + a3 + 2 * a5)) * δ ^ 2
            - (4 * ((a1 * δ + 2 * a4 * δ) * (G u - G t)) + 4 * (a2 * δ ^ 2 * B)
              + 4 * (a3 * δ ^ 2 + 2 * a5 * δ ^ 2))
            = 4 * ((a2 * B + a3 + 2 * a5) * δ * (G u - G t)) + 4 * ((a1 + 2 * a4) * δ ^ 2) := by
          ring
        linarith

omit hsol in
lemma measurable_lqEta : Measurable (lqEta cα cx cg T) := by
  unfold lqEta
  fun_prop

/-- If `η` has no pole on `[0, T]`, every solution of (5.1) has `Z = σ η`, `dt ⊗ dP`-almost
everywhere on `[0, T] × Ω`. -/
theorem lq_Z_of_den (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx)
    (hη : ∀ r ∈ Icc 0 T, lqEtaDen cα cx cg T r ≠ 0) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Icc 0 T))),
      Z p.2 p.1 = oneMat (s * lqEta cα cx cg T p.2) := by
  obtain ⟨K, hK, G, hG, hR⟩ := lq_increment_bound hsol hT hcα hcx le_rfl hη
  have hcm : Measurable fun r (_ : Fin 1) => s * lqEta cα cx cg T r :=
    measurable_pi_lambda _ fun _ => measurable_lqEta.const_mul s
  have hc : ContinuousOn (fun r (_ : Fin 1) => s * lqEta cα cx cg T r) (Icc 0 T) :=
    continuousOn_pi.2 fun _ => (continuousOn_lqEta_of_den hcα hcx hη).const_smul s
  filter_upwards [ItoStep.ae_eq_of_increment_bound S hT hsol.Z_mem 0 hcm hc hK hG hR]
    with p hp
  ext ⟨i, j⟩
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  rw [hp 0]
  simp [oneMat, Mat.identity]

/-- For `c_g ≥ 0`, every solution of (5.1) has `Z = σ η`, `dt ⊗ dP`-almost everywhere on
`[0, T] × Ω`. -/
theorem lq_Z_of_nonneg (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Icc 0 T))),
      Z p.2 p.1 = oneMat (s * lqEta cα cx cg T p.2) :=
  lq_Z_of_den hsol hT hcα hcx fun _ hr => (lqEta_den_pos hcα hcx hcg hr.2).ne'

end MVFBSDE
