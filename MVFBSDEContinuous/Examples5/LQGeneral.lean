/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQGeneralODE
import MVFBSDEContinuous.Examples5.LQGeneralTest

/-!
# The decoupling field and the mean of every solution of (5.1)

Where `η` has no pole on `[0, T]` (for instance for `c_g ≥ 0`), every solution `(X, Y, Z)` of the
linear MV-FBSDE (5.1) (arXiv v3, lines 3264–3338) satisfies `Y_t = η_t X_t + ξ_t` almost surely,
with `η`, `ξ` of (5.2); where `η̄` has no pole on `[0, T]`,
`𝔼[Y_t] = x_0 η̄_t e^{-(1/c_α) ∫_0^t η̄}`.

For an event `A ∈ 𝓕_t` the functions `x(u) = 𝔼[1_A X_u]`, `y(u) = 𝔼[1_A Y_u]` solve on `[t, T]`
the linear two-point problem `x' = -y/c_α`, `y' = -(c_x x + (h̄/c_α) ℙ(A) 𝔼[Y_u])`,
`y_T = c_g x_T` (`SolvesMVFBSDE.setIntegral_forward`, `SolvesMVFBSDE.setIntegral_backward`), whose
decoupling (`linear_decouple`) gives `𝔼[1_A Y_t] = 𝔼[1_A (η_t X_t + ξ_t)]` for every
`A ∈ 𝓕_t`. With `A = Ω` and `t = 0` the means solve the problem of `linear_mean`.

* `lq_tested`: the tested equations.
* `lq_decouple_of_den`, `lq_mean_Y_of_den`: the decoupling field (5.2) and the mean of `Y`, where
  `η`, `η̄` have no pole on `[0, T]`; `lq_decouple_of_nonneg`, `lq_mean_Y_of_nonneg` for `c_g ≥ 0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : BrownianSetting P 1} {x0 T cα s cx h cg : ℝ}
  {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}

omit [IsProbabilityMeasure P] in
lemma measurable_of_inM2 {𝓕 : Filtration ℝ m0} {k : ℕ} {U : ℝ → Ω → Vec k} (hU : InM2 P 𝓕 T U)
    {u : ℝ} (hu : u ∈ Icc 0 T) : Measurable (U u) :=
  (hU.adapted u hu).measurable.mono (𝓕.le u) le_rfl

omit [IsProbabilityMeasure P] in
lemma measurable_of_isItoIntegrand {𝓕 : Filtration ℝ m0} {k d : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P 𝓕 T H) {u : ℝ} (hu : u ∈ Icc 0 T) : Measurable (H u) := by
  have := hH.measurable.comp (measurable_id.prodMk measurable_const : Measurable fun ω : Ω =>
    (ω, u))
  simpa [extendByZero, Function.comp_def, Set.indicator_of_mem hu] using this

omit [IsProbabilityMeasure P] in
/-- On `[0, T]`, the mean of the `y`-marginal of the law of `Θ_u` is `𝔼[Y_u]`. -/
lemma integral_y_law_tripleProcess {n m d : ℕ} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} {𝓕 : Filtration ℝ m0} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : IsItoIntegrand P 𝓕 T Z) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ∫ θ, θ.y ∂(law P (tripleProcess X Y Z u)) = ∫ ω, Y u ω ∂P := by
  have hm : AEMeasurable (tripleProcess X Y Z u) P :=
    (Triple.continuous_mk.measurable.comp ((measurable_of_inM2 hX hu).prodMk
      ((measurable_of_inM2 hY hu).prodMk (measurable_of_isItoIntegrand hZ hu)))).aemeasurable
  rw [integral_law hm Triple.continuous_y]
  rfl

omit [IsProbabilityMeasure P] in
/-- On `[0, T]`, the mean of the `x`-marginal of the law of `Θ_u` is `𝔼[X_u]`. -/
lemma integral_x_law_tripleProcess {n m d : ℕ} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} {𝓕 : Filtration ℝ m0} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : IsItoIntegrand P 𝓕 T Z) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ∫ θ, θ.x ∂(law P (tripleProcess X Y Z u)) = ∫ ω, X u ω ∂P := by
  have hm : AEMeasurable (tripleProcess X Y Z u) P :=
    (Triple.continuous_mk.measurable.comp ((measurable_of_inM2 hX hu).prodMk
      ((measurable_of_inM2 hY hu).prodMk (measurable_of_isItoIntegrand hZ hu)))).aemeasurable
  rw [integral_law hm Triple.continuous_x]
  rfl

omit [IsProbabilityMeasure P] in
lemma integral_vec1_apply (F : Ω → Vec 1) : (∫ ω, F ω ∂P) 0 = ∫ ω, F ω 0 ∂P := by
  have e : F = fun ω => oneVec (F ω 0) := funext fun ω => eq_oneVec _
  have e2 : (fun ω => oneVec (F ω 0)) = fun ω => F ω 0 • oneVec 1 :=
    funext fun ω => by rw [← oneVec_smul, mul_one]
  conv_lhs => rw [e, e2]
  rw [integral_smul_const]
  simp

variable (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
include hsol

omit [IsProbabilityMeasure P] hsol in
lemma lq_driftAt (v : ℝ) (ω : Ω) :
    driftAt P (lqGenerator Ω cα s cx h cg) X Y Z v ω 0 = -(1 / cα) * Y v ω 0 := by
  simp [driftAt, lqGenerator, tripleProcess]

lemma lq_driverAt {v : ℝ} (hv : v ∈ Icc 0 T) (ω : Ω) :
    driverAt P (lqGenerator Ω cα s cx h cg) X Y Z v ω 0
      = cx * X v ω 0 + h / cα * ∫ ω', Y v ω' 0 ∂P := by
  simp only [driverAt, lqGenerator]
  rw [integral_y_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hv]
  simp [tripleProcess, integral_vec1_apply]

lemma lq_mean_integrable :
    Integrable (fun v => ∫ ω, Y v ω 0 ∂P) (volume.restrict (Icc 0 T)) :=
  (hsol.Y_mem.integrable_apply 0).integral_prod_right

/-- The tested equations of (5.1): for `0 ≤ t ≤ T` and `A ∈ 𝓕_t`, the functions
`x(u) = 𝔼[1_A X_u]`, `y(u) = 𝔼[1_A Y_u]` satisfy on `[t, T]`
`x_u = x_t - (1/c_α) ∫_t^u y` and `y_u = c_g x_T + ∫_u^T (c_x x + (h̄/c_α) ℙ(A) 𝔼[Y])`, and `y` is
integrable. -/
theorem lq_tested {t : ℝ} (ht : t ∈ Icc 0 T) {A : Set Ω} (hA : MeasurableSet[S.filtration t] A) :
    (∀ u ∈ Icc t T, ∫ ω in A, X u ω 0 ∂P
      = ∫ ω in A, X t ω 0 ∂P - (1 / cα) * ∫ v in t..u, ∫ ω in A, Y v ω 0 ∂P) ∧
    (∀ u ∈ Icc t T, ∫ ω in A, Y u ω 0 ∂P = cg * ∫ ω in A, X T ω 0 ∂P
      + ∫ v in u..T, (cx * ∫ ω in A, X v ω 0 ∂P + h / cα * (∫ ω', Y v ω' 0 ∂P) * P.real A)) ∧
    IntervalIntegrable (fun v => ∫ ω in A, Y v ω 0 ∂P) volume t T ∧
    (∀ u ∈ Icc 0 T, Integrable (fun ω => X u ω 0) P) ∧
    (∀ u ∈ Icc 0 T, Integrable (fun ω => Y u ω 0) P) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hY2 := hsol.Y_mem.integrable_apply 0
  have hX2 := hsol.X_mem.integrable_apply 0
  have hb : Integrable (fun p : Ω × ℝ => driftAt P (lqGenerator Ω cα s cx h cg) X Y Z p.2 p.1 0)
      (P.prod (volume.restrict (Icc 0 T))) := by
    simp only [lq_driftAt]
    exact hY2.const_mul _
  have hξ : Integrable (fun ω => lqInit (Ω := Ω) x0 ω 0) P := by
    simp only [lqInit, oneVec_apply]; exact integrable_const _
  obtain ⟨hXi, hF⟩ := hsol.setIntegral_forward 0 hξ hb
  have hf : Integrable (fun p : Ω × ℝ => driverAt P (lqGenerator Ω cα s cx h cg) X Y Z p.2 p.1 0)
      (P.prod (volume.restrict (Icc 0 T))) := by
    have hm := ((lq_mean_integrable hsol).comp_snd P).const_mul (h / cα)
    refine ((hX2.const_mul cx).add hm).congr ?_
    filter_upwards [ae_snd_mem_Icc T] with p hp
    rw [lq_driverAt hsol hp]; rfl
  have hg : Integrable (fun ω => (lqGenerator Ω cα s cx h cg).g ω (X T ω) (law P (X T)) 0) P := by
    simp only [lqGenerator, PiLp.smul_apply, smul_eq_mul]
    exact (hXi T ⟨hT, le_rfl⟩).const_mul cg
  obtain ⟨hYi, hB⟩ := hsol.setIntegral_backward 0 hg hf
  have hAm : MeasurableSet A := S.filtration.le t _ hA
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_, hXi, hYi⟩
  · rw [hF t u ht.1 hu.1 hu.2 A hA, sub_eq_add_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [lq_driftAt]
    rw [integral_const_mul]
    ring
  · rw [hB t u ht.1 hu.1 hu.2 A hA]
    congr 1
    · simp only [lqGenerator, PiLp.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _
    · refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hu.2] at hv
      have hv' : v ∈ Icc 0 T := ⟨ht.1.trans (hu.1.trans hv.1), hv.2⟩
      simp only [lq_driverAt hsol hv']
      rw [integral_add, integral_const_mul, setIntegral_const, smul_eq_mul]
      · ring
      · exact ((hXi v hv').const_mul cx).integrableOn
      · exact (integrable_const _).integrableOn
  · have := (integrable_prod_restrict (A := A) hY2
      (Icc_subset_Icc ht.1 le_rfl)).integral_prod_right
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2 this

/-- If `η` has no pole on `[t, T]`, every solution of (5.1) satisfies `Y_t = η_t X_t + ξ_t`
almost surely. -/
theorem lq_decouple_of_den_Icc (hcα : 0 < cα) (hcx : 0 < cx) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hη : ∀ r ∈ Icc t T, lqEtaDen cα cx cg T r ≠ 0) :
    ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
      + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set mY : ℝ → ℝ := fun r => ∫ ω', Y r ω' 0 ∂P with hmY
  -- the mean is continuous
  obtain ⟨hF0, hB0, hI0, hXi, hYi⟩ := lq_tested hsol (t := 0) ⟨le_rfl, hT⟩
    (A := univ) MeasurableSet.univ
  simp only [setIntegral_univ, probReal_univ, mul_one] at hF0 hB0 hI0
  have hpc : ContinuousOn (fun u => ∫ ω, X u ω 0 ∂P) (Icc 0 T) := by
    refine continuousOn_primitive_left' (C := ∫ ω, X 0 ω 0 ∂P) hT (hI0.const_mul (-(1 / cα)))
      fun u hu => ?_
    rw [hF0 u hu, intervalIntegral.integral_const_mul]; ring
  have hmc : ContinuousOn mY (Icc 0 T) :=
    continuousOn_primitive_right' hT
      (((hpc.intervalIntegrable_of_Icc hT).const_mul cx).add (hI0.const_mul (h / cα))) hB0
  -- the decoupling tested against events of `𝓕_t`
  have key : ∀ A, MeasurableSet[S.filtration t] A → ∫ ω in A, Y t ω 0 ∂P
      = ∫ ω in A, (lqEta cα cx cg T t * X t ω 0 + lqXi cα cx h cg T mY t) ∂P := by
    intro A hA
    obtain ⟨hF, hB, hI, -, -⟩ := lq_tested hsol ht hA
    have hk : ContinuousOn (fun v => h / cα * mY v * P.real A) (Icc t T) :=
      ((hmc.mono (Icc_subset_Icc ht.1 le_rfl)).const_smul (h / cα)).mul continuousOn_const
    have hd := linear_decouple (c := cα) (cx := cx) (cg := cg) ht.2
      (fun r hr => lqEta_hasDerivAt_of_den hcα hcx (hη r ⟨hr.1.le, hr.2.le⟩))
      (continuousOn_lqEta_of_den hcα hcx hη)
      (lqEta_terminal hcα hcx) hk hI hF hB
    rw [hd, integral_add, integral_const_mul, setIntegral_const, smul_eq_mul]
    · simp only [lqXi]
      congr 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      ring
    · exact ((hXi t ht).const_mul _).integrableOn
    · exact (integrable_const _).integrableOn
  have hle := S.filtration.le t
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hle (fun A _ _ => (hYi t ht).integrableOn)
    (fun A _ _ => (((hXi t ht).const_mul _).add (integrable_const _)).integrableOn)
    (fun A hA _ => key A hA) ?_ ?_
  · exact ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      (hsol.Y_mem.adapted t ht)).aestronglyMeasurable
  · exact (((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      (hsol.X_mem.adapted t ht)).const_mul _ |>.add stronglyMeasurable_const).aestronglyMeasurable

/-- If `η` has no pole on `[0, T]`, every solution of (5.1) satisfies `Y_t = η_t X_t + ξ_t`
almost surely, for `t ∈ [0, T]`. -/
theorem lq_decouple_of_den (hcα : 0 < cα) (hcx : 0 < cx)
    (hη : ∀ r ∈ Icc 0 T, lqEtaDen cα cx cg T r ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
      + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t :=
  lq_decouple_of_den_Icc hsol hcα hcx ht fun r hr => hη r ⟨ht.1.trans hr.1, hr.2⟩

/-- For `c_g ≥ 0`, every solution of (5.1) satisfies `Y_t = η_t X_t + ξ_t` almost surely, for
`t ∈ [0, T]`. -/
theorem lq_decouple_of_nonneg (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
      + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t :=
  lq_decouple_of_den hsol hcα hcx (fun _ hr => (lqEta_den_pos hcα hcx hcg hr.2).ne') ht

/-- For `c_g ≥ 0`, every solution of (5.1) satisfies `Y_t = η_t X_t + ξ_t` almost surely, for
every `t ∈ [0, T]`. -/
theorem lq_decouple_of_cg_nonneg (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
      + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t := fun _ ht =>
  lq_decouple_of_nonneg hsol hcα hcx hcg ht

/-- `X_0 = x_0` almost surely. -/
lemma lq_X_zero (hT : 0 ≤ T) : ∀ᵐ ω ∂P, X 0 ω 0 = x0 := by
  filter_upwards [hsol.forward 0 ⟨le_rfl, hT⟩, ItoStep.itoIntegral_zero_ae S hsol.σ_mem]
    with ω h1 h2
  rw [h1, h2]
  simp [lqInit, Measure.restrict_singleton]

/-- If `η̄` has no pole on `[0, T]`, every solution of (5.1) has
`𝔼[Y_t] = x_0 η̄_t e^{-(1/c_α) ∫_0^t η̄}` for `t ∈ [0, T]`. -/
theorem lq_mean_Y_of_den (hcα : 0 < cα) (hcx : 0 < cx)
    (hη : ∀ r ∈ Icc 0 T, lqEtaBarDen cα cx h cg T r ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
      * exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨hF0, hB0, hI0, -, -⟩ := lq_tested hsol (t := 0) ⟨le_rfl, hT⟩
    (A := univ) MeasurableSet.univ
  simp only [setIntegral_univ, probReal_univ, mul_one] at hF0 hB0 hI0
  have hp0 : ∫ ω, X 0 ω 0 ∂P = x0 := by
    rw [integral_congr_ae (lq_X_zero hsol hT)]
    simp
  rw [hp0] at hF0
  exact linear_mean (c := cα) (h := h) hT
    (fun r hr => lqEtaBar_hasDerivAt_of_den hcα hcx (hη r (Ioo_subset_Icc_self hr)))
    (continuousOn_lqEtaBar_of_den hcα hcx hη) (lqEtaBar_terminal hcα hcx) hI0 hF0 hB0 t ht

/-- For `c_g ≥ 0`, every solution of (5.1) has `𝔼[Y_t] = x_0 η̄_t e^{-(1/c_α) ∫_0^t η̄}` for
`t ∈ [0, T]`. -/
theorem lq_mean_Y_of_nonneg (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
      * exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u) :=
  lq_mean_Y_of_den hsol hcα hcx (fun _ hr => (lqEtaBar_den_neg hcα hcx hcg hr.2).ne) ht

end MVFBSDE
