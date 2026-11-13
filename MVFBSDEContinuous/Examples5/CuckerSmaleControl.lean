/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.CuckerSmale3d
import MVFBSDEContinuous.Examples5.LQGeneralControl

/-!
# The control of the reduced system of (5.8)

For every solution `(V, Y, Z)` of the reduced linear MV-FBSDE `csReduced` (arXiv v3,
lines 4006–4013) and every solution `a` of the Riccati problem of (5.11), `Z = σ a`
`dt ⊗ dP`-almost everywhere on `[0, T] × Ω`.

With `M = ∫ Z dW` (row `i`), `m = 𝔼[V]` (constant) and `Y = a (V - m)`
(`csReduced_decouple`), for `0 ≤ t ≤ u ≤ T`, almost surely
`M_u - M_t - ∑_k σ_{ik} a_u (W^k_u - W^k_t) = a_u ∫_t^u b_i + (a_u - a_t)(V^i_t - m_i) + ∫_t^u f_i`,
whose second moment is `O((u - t) 𝔼∫_t^u (|V^i|² + |Y^i|² + 1) + (u - t)²)`;
`ItoStep.ae_eq_of_increment_bound` concludes.

* `BrownianSetting.itoIntegral_const_apply`: `∫_0^t C dW = C W_t` for a constant matrix `C`.
* `csReduced_means`: `𝔼[Y] = 0` and `𝔼[V]` is constant.
* `csReduced_Z`: the control.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace MVFBSDE

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace BrownianSetting

variable {d : ℕ} (S : BrownianSetting P d)

/-- The Itô integral against `W^l` of an integrand equal to the constant `c` on `[0, T]`, up to
`t ∈ [0, T]`, is `c W^l_t`. -/
lemma stochasticIntegral_const_eq' {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (l : Fin d) (c : ℝ)
    (H : Ω → ℝ → ℝ) (hH : ∀ ω, ∀ s ∈ Set.Icc 0 T, H ω s = c)
    (hm : Measurable (Function.uncurry H))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration H)
    (hq : ∀ T', 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    LevyStochCalc.Brownian.Ito.stochasticIntegral (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) H hm hp hq t =ᵐ[P] fun ω => c * (S.motion.W l).W t ω := by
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
      (S.motion.W l) S.filtration (S.isBrownianFiltration l) H hm hp hq le_rfl,
      (S.motion.W l).initial_zero] with ω h1 h2
    rw [h1, h2]
    simp
  · have hc := LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_congr_ae (S.motion.W l)
      S.filtration (S.isBrownianFiltration l) hm hp hq hmc hpc hqc hpos
      (ae_of_all _ fun ω => (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs =>
        (hH ω s ⟨hs.1, hs.2.trans ht.2⟩).trans (mul_one c).symm))
    have hmul := LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_const_mul (S.motion.W l)
      S.filtration (S.isBrownianFiltration l) hm1 hp1 hq1 c hmc hpc hqc hpos
    filter_upwards [hc, hmul, LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_one
      (S.motion.W l) S.filtration (S.isBrownianFiltration l) hm1 hp1 hq1 hpos.le]
      with ω h1 h2 h3
    rw [h1, h2, h3]

/-- `(∫_0^t C dW)_a = ∑_l C_{a l} W^l_t` for a constant matrix `C` and `t ∈ [0, T]`. -/
lemma itoIntegral_const_apply {T t : ℝ} (ht : t ∈ Set.Icc 0 T) {k : ℕ} (C : Mat k d)
    (hH : IsItoIntegrand P S.filtration T fun (_ : ℝ) (_ : Ω) => C) (a : Fin k) :
    (fun ω => S.itoIntegral hH t ω a) =ᵐ[P]
      fun ω => ∑ l : Fin d, C (a, l) * (S.motion.W l).W t ω := by
  have h : ∀ l, LevyStochCalc.Brownian.Ito.stochasticIntegral (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) (fun ω s => extendByZero T (fun _ _ => C) s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t
      =ᵐ[P] fun ω => C (a, l) * (S.motion.W l).W t ω := fun l =>
    S.stochasticIntegral_const_eq' ht l (C (a, l)) _
      (fun ω s hs => by simp [extendByZero, Set.indicator_of_mem hs]) _ _ _
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact (Finset.sum_congr rfl fun l _ => hω l :
    ∑ l : Fin d, LevyStochCalc.Brownian.Ito.stochasticIntegral (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) (fun ω s => extendByZero T (fun _ _ => C) s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t ω
      = _)

end BrownianSetting


/-- `𝔼|W^k_t|² ≤ t` for `t ≥ 0`. -/
lemma lintegral_W_sq_le {d : ℕ} (S : BrownianSetting P d) (k : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, (‖(S.motion.W k).W t ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ ENNReal.ofReal t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [lintegral_congr_ae (g := 0)]
    · simp
    · filter_upwards [(S.motion.W k).initial_zero] with ω hω
      simp [hω]
  · have hm := LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.memLp_two_increment_of_le
      (S.motion.W k)
      le_rfl hpos.le
    have h2 := LevyStochCalc.Brownian.Ito.integral_increment_sq (S.motion.W k) le_rfl hpos
    have e : ∫⁻ ω, (‖(S.motion.W k).W t ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        = ∫⁻ ω, ENNReal.ofReal (((S.motion.W k).W t ω - (S.motion.W k).W 0 ω) ^ 2) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [(S.motion.W k).initial_zero] with ω hω
      rw [hω, sub_zero, LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _), h2, sub_zero]

/-- A solution of the Riccati problem of (5.11) is bounded and Lipschitz on `[0, T]`. -/
lemma IsCsRiccati.regular {γ T : ℝ} {a : ℝ → ℝ} (ha : IsCsRiccati γ T a) :
    ContinuousOn a (Icc 0 T) ∧ ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ (∀ r ∈ Icc 0 T, |a r| ≤ A) ∧
      ∀ t u, t ∈ Icc 0 T → u ∈ Icc 0 T → t ≤ u → |a u - a t| ≤ L * (u - t) := by
  have hc : ContinuousOn a (Icc 0 T) := fun r hr => (ha.1 r hr).continuousWithinAt
  obtain ⟨A, hA0, hA⟩ := exists_abs_le_of_continuousOn hc
  obtain ⟨L, hL0, hL⟩ := exists_abs_le_of_continuousOn
    (f := fun r => 2 * a r + a r ^ 2 / (2 * γ) - 2)
    (((hc.const_smul (2 : ℝ)).add ((hc.pow 2).div_const _)).sub continuousOn_const)
  refine ⟨hc, A, L, hA0, hL0, hA, fun t u ht hu htu => ?_⟩
  exact abs_sub_le_of_hasDerivAt hc
    (fun x hx => (ha.1 x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx => hL x (Ioo_subset_Icc_self hx)) ht hu htu

variable {n : ℕ} {T γ : ℝ} {σ : Matrix (Fin n) (Fin n) ℝ} {S : BrownianSetting P n}
  {v0 : Ω → Vec n} {V Y : ℝ → Ω → Vec n} {Z : ℝ → Ω → Mat n n}

variable (hsol : SolvesMVFBSDE S T v0 (csReduced Ω n γ σ) V Y Z)
  (hv0 : MemL2At P (S.filtration 0) v0)
include hsol hv0

/-- For a solution of `csReduced`, `𝔼[Y] = 0` and `𝔼[V]` is constant on `[0, T]`, and every
coordinate of `V_u`, `Y_u` is integrable for `u ∈ [0, T]`. -/
lemma csReduced_means (hT : 0 ≤ T) (i : Fin n) :
    (∀ u ∈ Icc 0 T, ∫ ω, Y u ω i ∂P = 0) ∧
    (∀ u ∈ Icc 0 T, ∫ ω, V u ω i ∂P = ∫ ω, V 0 ω i ∂P) ∧
    (∀ u ∈ Icc 0 T, ∀ j, Integrable (fun ω => V u ω j) P) ∧
    (∀ u ∈ Icc 0 T, ∀ j, Integrable (fun ω => Y u ω j) P) := by
  have hT' : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨hF0, hB0, -, -, hVi, hYi⟩ := csReduced_tested hsol hv0 i hT' (A := univ)
    MeasurableSet.univ
  simp only [setIntegral_univ, probReal_univ, one_mul] at hF0 hB0
  have hmY : ∀ u ∈ Icc 0 T, ∫ ω, Y u ω i ∂P = 0 := by
    intro u hu
    rw [hB0 u hu]
    simp
  refine ⟨hmY, fun u hu => ?_, hVi, hYi⟩
  rw [hF0 u hu]
  have : ∫ v in (0 : ℝ)..u, (∫ ω, V v ω i ∂P - ∫ ω, V v ω i ∂P
      - (∫ ω, Y v ω i ∂P) / (2 * γ)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => by
      rw [uIcc_of_le hu.1] at hv
      simp [hmY v ⟨hv.1, hv.2.trans hu.2⟩]]
    simp
  rw [this, add_zero]

/-- The forward component of `csReduced`, coordinate `i`. -/
lemma csReduced_V_repr (hT : 0 ≤ T) (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, V t ω i = v0 ω i + (∫ v in Ioc 0 t, (∫ ω', V 0 ω' i ∂P - V v ω i - Y v ω i / (2 * γ)))
      + ∑ k : Fin n, σ i k * (S.motion.W k).W t ω := by
  obtain ⟨hmY, hmV, hVi, hYi⟩ := csReduced_means hsol hv0 hT i
  have hI := S.itoIntegral_const_apply ht (Mat.ofMatrix σ) hsol.σ_mem i
  filter_upwards [hsol.forward t ht, hsol.b_integrable, hI] with ω h1 h2 h3
  rw [h1, PiLp.add_apply, PiLp.add_apply]
  erw [h3]
  congr 1
  · congr 1
    refine (((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).integral_comp_comm
      (h2.mono_set (Icc_subset_Icc le_rfl ht.2))).symm).trans ?_
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.trans ht.2⟩
    simp only [csReduced]
    rw [integral_x_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hv']
    rw [PiLp.proj_apply]
    simp only [tripleProcess, Triple.x_mk, Triple.y_mk, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [integral_apply_of_integrable (hVi v hv') i, hmV v hv']
    ring

/-- The backward component of `csReduced`, coordinate `i`. -/
lemma csReduced_Y_repr (hT : 0 ≤ T) (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Y t ω i = 2 * (V T ω i - ∫ ω', V 0 ω' i ∂P)
      + (∫ v in Ioc t T, (-Y v ω i + 2 * (V v ω i - ∫ ω', V 0 ω' i ∂P)))
      - (S.itoIntegral hsol.Z_mem T ω i - S.itoIntegral hsol.Z_mem t ω i) := by
  obtain ⟨hmY, hmV, hVi, hYi⟩ := csReduced_means hsol hv0 hT i
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  filter_upwards [hsol.backward t ht, hsol.f_integrable] with ω h1 h2
  rw [h1, PiLp.sub_apply, PiLp.add_apply, PiLp.sub_apply]
  congr 2
  · simp only [csReduced, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [integral_law (measurable_of_inM2 hsol.X_mem hT').aemeasurable (φ := fun x => x)
      continuous_id, integral_apply_of_integrable (hVi T hT') i, hmV T hT']
  · refine (((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).integral_comp_comm
      (h2.mono_set (Icc_subset_Icc ht.1 le_rfl))).symm).trans ?_
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hv' : v ∈ Icc 0 T := ⟨ht.1.trans hv.1.le, hv.2⟩
    simp only [csReduced]
    rw [integral_x_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hv',
      integral_y_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hv']
    rw [PiLp.proj_apply]
    simp only [tripleProcess, Triple.x_mk, Triple.y_mk, PiLp.sub_apply, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [integral_apply_of_integrable (hVi v hv') i, integral_apply_of_integrable (hYi v hv') i,
      hmV v hv', hmY v hv']
    ring

/-- The decoupling field, coordinate `i`: `Y^i_t = a_t (V^i_t - 𝔼[V^i_0])`. -/
lemma csReduced_decouple_apply (hT : 0 ≤ T) {a : ℝ → ℝ} (ha : IsCsRiccati γ T a) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Y t ω i = a t * (V t ω i - ∫ ω', V 0 ω' i ∂P) := by
  obtain ⟨-, hmV, hVi, -⟩ := csReduced_means hsol hv0 hT i
  filter_upwards [csReduced_decouple hsol hv0 ha ht] with ω hω
  rw [hω, PiLp.smul_apply, PiLp.sub_apply, integral_apply_of_integrable (hVi t ht) i, hmV t ht,
    smul_eq_mul]

/-- The increments of row `i` of `M = ∫ Z dW` against `∑_k σ_{ik} a_u (W^k_u - W^k_t)`. -/
theorem csReduced_increment_bound (hT : 0 < T) {a : ℝ → ℝ} (ha : IsCsRiccati γ T a)
    (i : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ G : ℝ → ℝ, MonotoneOn G (Icc 0 T) ∧ ∀ t u, 0 ≤ t → t ≤ u → u ≤ T →
      ∫⁻ ω, (‖S.itoIntegral hsol.Z_mem u ω i - S.itoIntegral hsol.Z_mem t ω i
        - ∑ k : Fin n, (fun r (k : Fin n) => σ i k * a r) u k
          * ((S.motion.W k).W u ω - (S.motion.W k).W t ω)‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ ENNReal.ofReal (K * (u - t) * (G u - G t) + K * (u - t) ^ 2) := by
  set m := ∫ ω', V 0 ω' i ∂P
  obtain ⟨-, A, L, hA0, hL0, hA, hLa⟩ := ha.regular
  set cb := 3 * (m ^ 2 + 1 + (1 / (2 * γ)) ^ 2)
  set cf := 18 + 16 * m ^ 2
  -- the energy
  set q : Ω × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((extendByZero T V p.2 p.1 i) ^ 2
    + (extendByZero T Y p.2 p.1 i) ^ 2 + 1) with hq
  have hVe : Measurable fun p : Ω × ℝ => extendByZero T V p.2 p.1 i :=
    (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.measurable.comp hsol.X_mem.measurable
  have hYe : Measurable fun p : Ω × ℝ => extendByZero T Y p.2 p.1 i :=
    (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.measurable.comp hsol.Y_mem.measurable
  have hqm : Measurable q :=
    ENNReal.measurable_ofReal.comp (((hVe.pow_const 2).add (hYe.pow_const 2)).add
      measurable_const)
  have hqeq : ∀ ω, ∀ v ∈ Icc 0 T, q (ω, v) = ENNReal.ofReal (V v ω i ^ 2 + Y v ω i ^ 2 + 1) :=
    fun ω v hv => by simp only [q, extendByZero, Set.indicator_of_mem hv]
  set GE : ℝ → ℝ≥0∞ := fun r => ∫⁻ ω, ∫⁻ v in Icc 0 r, q (ω, v) ∂volume ∂P
  have hcomp : ∀ {U : ℝ → Ω → Vec n} (hU : InM2 P S.filtration T U),
      ∫⁻ ω, ∫⁻ v in Icc 0 T, ENNReal.ofReal ((extendByZero T U v ω i) ^ 2) ∂volume ∂P < ∞ := by
    intro U hU
    refine lt_of_le_of_lt (lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc
      fun v hv => ?_) hU.sq_integrable
    simp only [extendByZero, Set.indicator_of_mem hv]
    rw [← LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq, ← enorm_eq_nnnorm, ← ofReal_norm,
      ← ofReal_norm]
    gcongr
    exact PiLp.norm_apply_le _ _
  have hGET : GE T ≠ ∞ := by
    have e : GE T = ∫⁻ p, q p ∂(P.prod (volume.restrict (Icc 0 T))) :=
      (lintegral_prod _ hqm.aemeasurable).symm
    have hsplit : q = fun p => ENNReal.ofReal ((extendByZero T V p.2 p.1 i) ^ 2)
        + ENNReal.ofReal ((extendByZero T Y p.2 p.1 i) ^ 2) + 1 := by
      funext p
      simp only [q]
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_add (by positivity)
        (by positivity), ENNReal.ofReal_one]
    rw [e, hsplit, lintegral_add_right _ measurable_const,
      lintegral_add_left (hVe.pow_const 2).ennreal_ofReal,
      lintegral_prod _ (hVe.pow_const 2).ennreal_ofReal.aemeasurable,
      lintegral_prod _ (hYe.pow_const 2).ennreal_ofReal.aemeasurable]
    simp only [lintegral_const]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨(hcomp hsol.X_mem).ne,
      (hcomp hsol.Y_mem).ne⟩, ?_⟩
    simp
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
  -- pointwise bounds on the drift and the driver
  have hbq : ∀ x y : ℝ, (m - x - y / (2 * γ)) ^ 2 ≤ cb * (x ^ 2 + y ^ 2 + 1) := by
    intro x y
    have h1 : (m - x - y / (2 * γ)) ^ 2 ≤ 3 * (m ^ 2 + x ^ 2 + (y / (2 * γ)) ^ 2) := by
      nlinarith [sq_nonneg (m + x), sq_nonneg (m + y / (2 * γ)), sq_nonneg (x - y / (2 * γ))]
    have h2 : (y / (2 * γ)) ^ 2 = (1 / (2 * γ)) ^ 2 * y ^ 2 := by ring
    have hk := sq_nonneg (1 / (2 * γ))
    have hm := sq_nonneg m
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    simp only [cb]
    nlinarith [mul_nonneg hm hx, mul_nonneg hm hy, mul_nonneg hk hx, mul_nonneg hk hy,
      mul_nonneg hm hk]
  have hfq : ∀ x y : ℝ, (-y + 2 * (x - m)) ^ 2 ≤ cf * (x ^ 2 + y ^ 2 + 1) := by
    intro x y
    have hm := sq_nonneg m
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    simp only [cf]
    nlinarith [sq_nonneg (y + 2 * (x - m)), sq_nonneg (x + m), mul_nonneg hm hx,
      mul_nonneg hm hy]
  have hVint := (hsol.X_mem.integrable_apply i).prod_right_ae
  have hYint := (hsol.Y_mem.integrable_apply i).prod_right_ae
  have hbpt : ∀ ω, ∀ v ∈ Icc 0 T, (‖m - V v ω i - Y v ω i / (2 * γ)‖₊ : ℝ≥0∞) ^ 2
      ≤ ENNReal.ofReal cb * q (ω, v) := fun ω v hv => by
    rw [hqeq ω v hv, LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hbq _ _)
  have hfpt : ∀ ω, ∀ v ∈ Icc 0 T, (‖-Y v ω i + 2 * (V v ω i - m)‖₊ : ℝ≥0∞) ^ 2
      ≤ ENNReal.ofReal cf * q (ω, v) := fun ω v hv => by
    rw [hqeq ω v hv, LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hfq _ _)
  -- the second moment of `V^i_t - m`
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T,
      ∫⁻ ω, (‖V t ω i - m‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ ENNReal.ofReal B := by
    have hv0i : MemLp (fun ω => v0 ω i - m) 2 P :=
      ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).comp_memLp' hv0.2).sub (memLp_const m)
    set Kv := ∫⁻ ω, (‖v0 ω i - m‖₊ : ℝ≥0∞) ^ 2 ∂P
    have hKv : Kv ≠ ∞ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num)
        (by norm_num) hv0i.2
      simpa [Kv, enorm_eq_nnnorm] using h.ne
    refine ⟨3 * (Kv.toReal + T * (cb * (GE T).toReal) + n * ∑ k : Fin n, σ i k ^ 2 * T),
      by positivity, fun t ht => ?_⟩
    have hpt : ∀ᵐ ω ∂P, (‖V t ω i - m‖₊ : ℝ≥0∞) ^ 2 ≤ 3 * ((‖v0 ω i - m‖₊ : ℝ≥0∞) ^ 2
        + ENNReal.ofReal T * (ENNReal.ofReal cb * ∫⁻ v in Icc 0 T, q (ω, v))
        + n * ∑ k : Fin n, ENNReal.ofReal (σ i k ^ 2)
          * (‖(S.motion.W k).W t ω‖₊ : ℝ≥0∞) ^ 2) := by
      filter_upwards [csReduced_V_repr hsol hv0 hT.le i ht] with ω hω
      rw [show V t ω i - m = (v0 ω i - m)
          + (∫ v in Ioc 0 t, (m - V v ω i - Y v ω i / (2 * γ)))
          + ∑ k : Fin n, σ i k * (S.motion.W k).W t ω by rw [hω]; ring]
      refine le_trans ?_ ((ennreal_sq_add3_le (‖v0 ω i - m‖₊ : ℝ≥0∞)
        (‖∫ v in Ioc 0 t, (m - V v ω i - Y v ω i / (2 * γ))‖₊)
        (‖∑ k : Fin n, σ i k * (S.motion.W k).W t ω‖₊)).trans ?_)
      · have h1 := nnnorm_add_le ((v0 ω i - m)
          + (∫ v in Ioc 0 t, (m - V v ω i - Y v ω i / (2 * γ))))
          (∑ k : Fin n, σ i k * (S.motion.W k).W t ω)
        have h2 := nnnorm_add_le (v0 ω i - m) (∫ v in Ioc 0 t, (m - V v ω i - Y v ω i / (2 * γ)))
        have h3 := ENNReal.coe_le_coe.2 (h1.trans (add_le_add h2 le_rfl))
        simp only [ENNReal.coe_add] at h3
        gcongr
      · gcongr
        · refine (nnnorm_setIntegral_sq_le _).trans ?_
          gcongr
          · linarith [ht.2]
          · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc le_rfl ht.2)))
            exact setLIntegral_mono' measurableSet_Ioc fun v hv =>
              hbpt ω v ⟨hv.1.le, hv.2.trans ht.2⟩
        · refine le_trans (pow_le_pow_left' (ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)) 2) ?_
          push_cast
          refine (ItoStep.sq_sum_le_card_mul_sum_sq' _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_fin]
          gcongr with k
          rw [nnnorm_mul, ENNReal.coe_mul, mul_pow,
            LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
    have hv0m : Measurable fun ω => v0 ω i :=
      (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.measurable.comp
        (hv0.1.measurable.mono (S.filtration.le 0) le_rfl)
    have hf1 : Measurable fun ω => (‖v0 ω i - m‖₊ : ℝ≥0∞) ^ 2 :=
      (hv0m.sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const 2
    have hQm : Measurable fun ω => ∫⁻ v in Icc 0 T, q (ω, v) := hqm.lintegral_prod_right'
    have hWm : ∀ k : Fin n, Measurable fun ω => (‖(S.motion.W k).W t ω‖₊ : ℝ≥0∞) ^ 2 := fun k =>
      ((S.motion.W k).measurable_eval _).nnnorm.coe_nnreal_ennreal.pow_const 2
    have hf3 : Measurable fun ω => (n : ℝ≥0∞) * ∑ k : Fin n, ENNReal.ofReal (σ i k ^ 2)
        * (‖(S.motion.W k).W t ω‖₊ : ℝ≥0∞) ^ 2 :=
      (Finset.measurable_fun_sum _ fun k _ => (hWm k).const_mul _).const_mul _
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ hf3.aemeasurable,
      lintegral_add_left hf1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by simp),
      lintegral_finsetSum _ fun k _ => (hWm k).const_mul _]
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc 3 * (Kv + ENNReal.ofReal T * (ENNReal.ofReal cb * GE T)
          + n * ∑ k : Fin n, ENNReal.ofReal (σ i k ^ 2)
            * ∫⁻ ω, (‖(S.motion.W k).W t ω‖₊ : ℝ≥0∞) ^ 2 ∂P)
        ≤ 3 * (Kv + ENNReal.ofReal T * (ENNReal.ofReal cb * GE T)
          + n * ∑ k : Fin n, ENNReal.ofReal (σ i k ^ 2) * ENNReal.ofReal T) := by
          gcongr with k
          exact (lintegral_W_sq_le S k ht.1).trans (ENNReal.ofReal_le_ofReal ht.2)
      _ = _ := by
          have hK : Kv = ENNReal.ofReal Kv.toReal := (ENNReal.ofReal_toReal hKv).symm
          have hG : GE T = ENNReal.ofReal (GE T).toReal := (ENNReal.ofReal_toReal hGET).symm
          have hsum : ∑ k : Fin n, ENNReal.ofReal (σ i k ^ 2) * ENNReal.ofReal T
              = ENNReal.ofReal (∑ k : Fin n, σ i k ^ 2 * T) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
            exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_mul (sq_nonneg _)).symm
          rw [hsum, hK, hG, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hT.le,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
            ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ⟨3 * (A ^ 2 * cb + cf) + 3 * (L ^ 2 * B), by positivity, G, hGm,
    fun t u ht htu hu => ?_⟩
  have ht' : t ∈ Icc 0 T := ⟨ht, htu.trans hu⟩
  have hu' : u ∈ Icc 0 T := ⟨ht.trans htu, hu⟩
  set δ := u - t
  have hδ : 0 ≤ δ := sub_nonneg.2 htu
  set M := fun r ω => S.itoIntegral hsol.Z_mem r ω i
  have hpt : ∀ᵐ ω ∂P, (‖M u ω - M t ω - ∑ k : Fin n, (fun r (k : Fin n) => σ i k * a r) u k
        * ((S.motion.W k).W u ω - (S.motion.W k).W t ω)‖₊ : ℝ≥0∞) ^ 2
      ≤ 3 * (ENNReal.ofReal (A ^ 2 * cb * δ) + ENNReal.ofReal (cf * δ))
          * (∫⁻ v in Ioc t u, q (ω, v))
        + 3 * ENNReal.ofReal (L ^ 2 * δ ^ 2) * (‖V t ω i - m‖₊ : ℝ≥0∞) ^ 2 := by
    filter_upwards [csReduced_V_repr hsol hv0 hT.le i ht', csReduced_V_repr hsol hv0 hT.le i hu',
      csReduced_Y_repr hsol hv0 hT.le i ht', csReduced_Y_repr hsol hv0 hT.le i hu',
      csReduced_decouple_apply hsol hv0 hT.le ha i ht',
      csReduced_decouple_apply hsol hv0 hT.le ha i hu', hVint, hYint]
      with ω hVt hVu hYt hYu hDt hDu hVω hYω
    set b : ℝ → ℝ := fun v => m - V v ω i - Y v ω i / (2 * γ)
    set f : ℝ → ℝ := fun v => -Y v ω i + 2 * (V v ω i - m)
    have hbω : IntegrableOn b (Icc 0 T) := ((integrable_const m).sub hVω).sub (hYω.div_const _)
    have hfω : IntegrableOn f (Icc 0 T) := hYω.neg.add ((hVω.sub (integrable_const m)).const_mul 2)
    set Jb := ∫ v in Ioc t u, b v
    set Jf := ∫ v in Ioc t u, f v
    have hsubI : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ T → uIcc c d ⊆ uIcc 0 T := fun hc hcd hd => by
      rw [uIcc_of_le hcd, uIcc_of_le hT.le]; exact Icc_subset_Icc hc hd
    have hJb : (∫ v in Ioc 0 u, b v) - (∫ v in Ioc 0 t, b v) = Jb := by
      have hI : IntervalIntegrable b volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hbω
      simp only [Jb, ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le htu,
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
    have hsum : ∑ k : Fin n, (fun r (k : Fin n) => σ i k * a r) u k
        * ((S.motion.W k).W u ω - (S.motion.W k).W t ω)
        = a u * ∑ k : Fin n, σ i k * (S.motion.W k).W u ω
          - a u * ∑ k : Fin n, σ i k * (S.motion.W k).W t ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hR : M u ω - M t ω - ∑ k : Fin n, (fun r (k : Fin n) => σ i k * a r) u k
        * ((S.motion.W k).W u ω - (S.motion.W k).W t ω)
        = a u * Jb + (a u - a t) * (V t ω i - m) + Jf := by
      rw [hsum]
      simp only [M]
      linear_combination hYt - hYu + hJf + hDu - hDt + a u * (hVu - hVt) + a u * hJb
    rw [hR]
    have hqb : ∀ v ∈ Ioc t u, (‖b v‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal cb * q (ω, v) :=
      fun v hv => hbpt ω v ⟨ht.trans hv.1.le, hv.2.trans hu⟩
    have hqf : ∀ v ∈ Ioc t u, (‖f v‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal cf * q (ω, v) :=
      fun v hv => hfpt ω v ⟨ht.trans hv.1.le, hv.2.trans hu⟩
    have hT1 : (‖a u * Jb‖₊ : ℝ≥0∞) ^ 2
        ≤ ENNReal.ofReal (A ^ 2 * cb * δ) * (∫⁻ v in Ioc t u, q (ω, v)) := by
      rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
      have ha2 : a u ^ 2 ≤ A ^ 2 := by
        have := abs_le.1 (hA u hu'); exact sq_le_sq' this.1 this.2
      calc ENNReal.ofReal (a u ^ 2) * (‖Jb‖₊ : ℝ≥0∞) ^ 2
          ≤ ENNReal.ofReal (A ^ 2)
            * (ENNReal.ofReal δ * (∫⁻ v in Ioc t u, (‖b v‖₊ : ℝ≥0∞) ^ 2)) := by
            gcongr
            exact nnnorm_setIntegral_sq_le _
        _ ≤ ENNReal.ofReal (A ^ 2)
            * (ENNReal.ofReal δ * (ENNReal.ofReal cb * (∫⁻ v in Ioc t u, q (ω, v)))) := by
            gcongr 2
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ioc hqb
        _ = _ := by
            have e1 : ENNReal.ofReal (A ^ 2 * cb * δ)
                = ENNReal.ofReal (A ^ 2) * ENNReal.ofReal cb * ENNReal.ofReal δ := by
              rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A ^ 2 * cb),
                ENNReal.ofReal_mul (sq_nonneg A)]
            rw [e1]; ring
    have hT2 : (‖(a u - a t) * (V t ω i - m)‖₊ : ℝ≥0∞) ^ 2
        ≤ ENNReal.ofReal (L ^ 2 * δ ^ 2) * (‖V t ω i - m‖₊ : ℝ≥0∞) ^ 2 := by
      rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, LevyStochCalc.Brownian.Ito.sq_nnnorm_eq_ofReal_sq]
      gcongr
      have := hLa t u ht' hu' htu
      calc (a u - a t) ^ 2 = |a u - a t| ^ 2 := (sq_abs _).symm
        _ ≤ (L * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = L ^ 2 * δ ^ 2 := by ring
    have hT3 : (‖Jf‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (cf * δ) * (∫⁻ v in Ioc t u, q (ω, v)) := by
      calc (‖Jf‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal δ * ∫⁻ v in Ioc t u, (‖f v‖₊ : ℝ≥0∞) ^ 2 :=
            nnnorm_setIntegral_sq_le _
        _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal cf * (∫⁻ v in Ioc t u, q (ω, v))) := by
            gcongr 1
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ioc hqf
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
    have h3 : (‖a u * Jb + (a u - a t) * (V t ω i - m) + Jf‖₊ : ℝ≥0∞) ^ 2
        ≤ 3 * ((‖a u * Jb‖₊ : ℝ≥0∞) ^ 2 + (‖(a u - a t) * (V t ω i - m)‖₊ : ℝ≥0∞) ^ 2
          + (‖Jf‖₊ : ℝ≥0∞) ^ 2) := by
      refine le_trans ?_ (ennreal_sq_add3_le _ _ _)
      gcongr
      have h1 := nnnorm_add_le (a u * Jb + (a u - a t) * (V t ω i - m)) Jf
      have h2 := nnnorm_add_le (a u * Jb) ((a u - a t) * (V t ω i - m))
      have h4 := ENNReal.coe_le_coe.2 (h1.trans (add_le_add h2 le_rfl))
      simpa only [ENNReal.coe_add] using h4
    refine h3.trans ?_
    calc 3 * ((‖a u * Jb‖₊ : ℝ≥0∞) ^ 2 + (‖(a u - a t) * (V t ω i - m)‖₊ : ℝ≥0∞) ^ 2
          + (‖Jf‖₊ : ℝ≥0∞) ^ 2)
        ≤ 3 * (ENNReal.ofReal (A ^ 2 * cb * δ) * (∫⁻ v in Ioc t u, q (ω, v))
          + ENNReal.ofReal (L ^ 2 * δ ^ 2) * (‖V t ω i - m‖₊ : ℝ≥0∞) ^ 2
          + ENNReal.ofReal (cf * δ) * (∫⁻ v in Ioc t u, q (ω, v))) := by
          gcongr 3 * (?_ + ?_ + ?_)
      _ = _ := by ring
  have hQm : Measurable fun ω => ∫⁻ v in Ioc t u, q (ω, v) := hqm.lintegral_prod_right'
  have hXm : Measurable fun ω => (‖V t ω i - m‖₊ : ℝ≥0∞) ^ 2 :=
    ((((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_of_inM2 hsol.X_mem ht')).sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const
        2)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left (hQm.const_mul _), lintegral_const_mul _ hQm,
    lintegral_const_mul _ hXm, hQ t u ht htu hu]
  have hg0 : 0 ≤ G u - G t := sub_nonneg.2 (hGm ht' hu' htu)
  calc 3 * (ENNReal.ofReal (A ^ 2 * cb * δ) + ENNReal.ofReal (cf * δ))
        * ENNReal.ofReal (G u - G t)
        + 3 * ENNReal.ofReal (L ^ 2 * δ ^ 2) * ∫⁻ ω, (‖V t ω i - m‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ 3 * (ENNReal.ofReal (A ^ 2 * cb * δ) + ENNReal.ofReal (cf * δ))
        * ENNReal.ofReal (G u - G t) + 3 * ENNReal.ofReal (L ^ 2 * δ ^ 2) * ENNReal.ofReal B := by
        gcongr
        exact hB t ht'
    _ = ENNReal.ofReal (3 * ((A ^ 2 * cb * δ + cf * δ) * (G u - G t))
          + 3 * (L ^ 2 * δ ^ 2 * B)) := by
        have h4 : ENNReal.ofReal 3 = 3 := by simp
        have ex : ENNReal.ofReal (A ^ 2 * cb * δ + cf * δ)
            = ENNReal.ofReal (A ^ 2 * cb * δ) + ENNReal.ofReal (cf * δ) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A ^ 2 * cb * δ + cf * δ),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ L ^ 2 * δ ^ 2), ex, h4]
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ (L ^ 2 * B) * δ * (G u - G t) := by positivity
        have h2 : 0 ≤ (A ^ 2 * cb + cf) * δ ^ 2 := by positivity
        have e : (3 * (A ^ 2 * cb + cf) + 3 * (L ^ 2 * B)) * δ * (G u - G t)
            + (3 * (A ^ 2 * cb + cf) + 3 * (L ^ 2 * B)) * δ ^ 2
            - (3 * ((A ^ 2 * cb * δ + cf * δ) * (G u - G t)) + 3 * (L ^ 2 * δ ^ 2 * B))
            = 3 * ((L ^ 2 * B) * δ * (G u - G t)) + 3 * ((A ^ 2 * cb + cf) * δ ^ 2) := by
          ring
        linarith

/-- The control of the reduced system of (5.8): for a solution `a` of the Riccati problem of
(5.11), every solution of `csReduced` has `Z_{ik} = σ_{ik} a`, `dt ⊗ dP`-almost everywhere on
`[0, T] × Ω`. -/
theorem csReduced_Z (hT : 0 < T) {a : ℝ → ℝ} (ha : IsCsRiccati γ T a) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))),
      ∀ i k : Fin n, Z p.2 p.1 (i, k) = σ i k * a p.2 := by
  obtain ⟨hac, -⟩ := ha.regular
  set ã : ℝ → ℝ := fun r => a (max 0 (min r T))
  have hclamp : ∀ r ∈ Icc 0 T, max 0 (min r T) = r := fun r hr => by
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hã : ∀ r ∈ Icc 0 T, ã r = a r := fun r hr => by simp only [ã, hclamp r hr]
  have hãc : Continuous ã := by
    refine hac.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun r => ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hrow : ∀ i : Fin n, ∀ᵐ p ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))),
      ∀ k, Z p.2 p.1 (i, k) = σ i k * ã p.2 := by
    intro i
    obtain ⟨K, hK, G, hG, hR⟩ := csReduced_increment_bound hsol hv0 hT ha i
    have hcm : Measurable fun r (k : Fin n) => σ i k * ã r :=
      measurable_pi_lambda _ fun k => hãc.measurable.const_mul _
    have hc : ContinuousOn (fun r (k : Fin n) => σ i k * ã r) (Icc 0 T) :=
      (continuous_pi fun k => continuous_const.mul hãc).continuousOn
    refine ItoStep.ae_eq_of_increment_bound S hT hsol.Z_mem i hcm hc hK hG
      fun t u ht htu hu => ?_
    have h := hR t u ht htu hu
    simp only [hã u ⟨ht.trans htu, hu⟩]
    exact h
  filter_upwards [ae_all_iff.2 hrow, ae_snd_mem_Icc T] with p hp hpI i k
  rw [hp i k, hã p.2 hpI]
end MVFBSDE
