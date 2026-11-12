/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4Refutations
import MVFBSDE.Examples.Solutions
import LevyStochCalc.Probability.ProgressiveCadlag
import LevyStochCalc.Brownian.ItoIncrement
import LevyStochCalc.Brownian.ItoLocalityStrict

/-!
# A solution of (1.1) with a Brownian terminal value

A concrete instance of the continuous MV-FBSDE (1.1) for witnesses; no statement of the paper is
proved here. In dimension `n = m = d = 1`, on a Brownian setting `S` and a horizon `T`, the
generator `terminalGenerator S T` has the coefficients `b = -y`, `σ = I - z`, `f = 0` and the
random terminal function `g(ω, x, ν) = W_T(ω)`. With `ξ₀ = 0` it is solved by
`Y = W`, `Z = I` and `X_t = -∫_0^t W_s ds`; `𝔼|Y_t|² = t` (`lintegral_termY_sq`) and `Z ≠ 0`.

* `terminalGenerator_assumptionH1`: (H.1) with `G = I_1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1`.
  (The generators `b = σ = f = 0` and `b = 0`, `σ` constant, `f = 0`, `g = x` fail (H.1)(1):
  its left side vanishes while `β₁ + β₂ > 0` makes its right side negative.)
* `terminalGenerator_isAdapted`, `terminalGenerator_timeRegularity`: adapted coefficients, and
  (H.2) with the modulus `0`.
* `contW S`: a version of the first coordinate of `W` with continuous paths everywhere.
* `terminalSolution_solves`: `(termX S, termY S, termZ)` solves (1.1).
* `termTuple_isSolution`: on every grid `π_N`, `N ≥ 1`, the discrete equation (2.1) driven by
  the values of `W` is solved by `Y_i = W_{t_i}`, `Z_i = I`, `X_i = -τ_N ∑_{j<i} W_{t_j}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The generator in dimension one with `b = -y`, `σ = I - z`, `f = 0` and `g(ω, x, ν) = W_T(ω)`
for the Brownian motion of the setting `S`. -/
def terminalGenerator (S : BrownianSetting P 1) (T : ℝ) : Generator Ω 1 1 1 where
  b _ _ θ _ := -θ.y
  σ _ _ θ _ := Mat.identity 1 - θ.z
  f _ _ _ _ := 0
  g ω _ _ := S.W T ω

variable (S : BrownianSetting P 1) (T : ℝ)

lemma terminalGenerator_isMeasurable :
    (terminalGenerator S T).IsMeasurable (m0 := ‹MeasurableSpace Ω›) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ _ _ _ _ := measurable_const.sub (Triple.continuous_z.measurable.comp measurable_snd)
  f _ _ _ _ := measurable_const
  g _ _ := (S.measurable_W T).comp measurable_fst

/-- The coefficients of `terminalGenerator S T` are adapted to `S.filtration`. -/
theorem terminalGenerator_isAdapted : (terminalGenerator S T).IsAdapted S.filtration T where
  b t _ _ _ := (Triple.continuous_y.measurable.comp (@measurable_snd _ _ (S.filtration t) _)).neg
  σ t _ _ _ := measurable_const.sub
    (Triple.continuous_z.measurable.comp (@measurable_snd _ _ (S.filtration t) _))
  f _ _ _ _ := measurable_const
  g _ _ := (S.stronglyMeasurable_W T).measurable.comp (@measurable_fst _ _ (S.filtration T) _)

/-- The constants `G = I_1`, `α = 0`, `β₁ = 1`, `β₂ = 0` satisfy the conditions of (H.1)(1). -/
lemma monotonicityConstants_terminal :
    MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 where
  rank := by simp
  alpha_nonneg := le_rfl
  beta₁_nonneg := zero_le_one
  beta₂_nonneg := le_rfl
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt h := absurd h (lt_irrefl 1)
  alpha_pos_of_gt h := absurd h (lt_irrefl 1)
  beta₂_pos_of_gt h := absurd h (lt_irrefl 1)

lemma terminalGenerator_monotone : MonotonicityH1 P T (terminalGenerator S T) 1 0 1 0 where
  constants := monotonicityConstants_terminal
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [terminalGenerator, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one]
    have hY : ∀ ω, ⟪-Y₁ ω - -Y₂ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hZ : ∀ ω, ⟪(Mat.identity 1 - Z₁ ω) - (Mat.identity 1 - Z₂ ω), Z₁ ω - Z₂ ω⟫_ℝ =
        -‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      rw [sub_sub_sub_cancel_left, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hY, hZ, integral_neg, neg_zero, zero_add, inner_zero_left, integral_zero]
    linarith
  terminal X₁ X₂ _ _ := by simp [terminalGenerator]

lemma terminalGenerator_lipschitz : LipschitzH1 P T (terminalGenerator S T) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [terminalGenerator, neg_sub_neg, norm_sub_rev (θ₂.y), Triple.y_sub] at *
      linarith
    · have := Triple.norm_z_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [terminalGenerator, sub_sub_sub_cancel_left, norm_sub_rev (θ₂.z),
        Triple.z_sub] at *
      linarith
    · have := hW μ₁ μ₂
      simp only [terminalGenerator, sub_self, norm_zero]
      positivity
    · have := hW ν₁ ν₂
      simp only [terminalGenerator, sub_self, norm_zero]
      positivity

lemma terminalGenerator_integrable :
    IntegrabilityH1 P S.filtration T 0 (terminalGenerator S T) where
  init := memL2At_zero
  coeff :=
    { b := fun _ _ => by
        simpa [terminalGenerator] using (memL2At_zero (P := P) (m := S.filtration _))
      σ := fun _ _ => by
        simpa [terminalGenerator] using
          (memL2At_const (P := P) (m := S.filtration _) (Mat.identity 1))
      f := fun _ _ => memL2At_zero
      g := ⟨S.stronglyMeasurable_W T, S.memLp_W T⟩ }

/-- `terminalGenerator S T` satisfies (H.1) with `G = I_1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1`
and the initial value `ξ₀ = 0`. -/
theorem terminalGenerator_assumptionH1 :
    AssumptionH1 P S.filtration T 0 (terminalGenerator S T) 1 0 1 0 1 where
  measurable := terminalGenerator_isMeasurable S T
  monotone := terminalGenerator_monotone S T
  lipschitz := terminalGenerator_lipschitz S T
  integrable := terminalGenerator_integrable S T

/-- `terminalGenerator S T` satisfies (H.2) with the modulus `0`. -/
theorem terminalGenerator_timeRegularity :
    TimeRegularity P T (terminalGenerator S T) fun _ => 0 :=
  timeRegularity_of_const T _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)

section Version

/-- A measurable set of full measure on which the first coordinate of `W` has continuous
paths. -/
def goodSet : Set Ω :=
  (toMeasurable P {ω | ¬ Continuous fun t => (S.motion.W 0).W t ω})ᶜ

lemma measurableSet_goodSet : MeasurableSet (goodSet S) :=
  (measurableSet_toMeasurable _ _).compl

lemma measure_compl_goodSet : P (goodSet S)ᶜ = 0 := by
  rw [goodSet, compl_compl, measure_toMeasurable]
  have h := (S.motion.W 0).continuous_paths
  rwa [ae_iff] at h

lemma ae_mem_goodSet : ∀ᵐ ω ∂P, ω ∈ goodSet S :=
  measure_compl_goodSet S

lemma continuous_of_mem_goodSet {ω : Ω} (hω : ω ∈ goodSet S) :
    Continuous fun t => (S.motion.W 0).W t ω := by
  by_contra h
  exact hω (subset_toMeasurable _ _ h)

/-- The first coordinate of `W` on `goodSet S` and `0` off it: a version of `W` with continuous
paths everywhere. -/
def contW (t : ℝ) (ω : Ω) : ℝ := (goodSet S).indicator (fun ω => (S.motion.W 0).W t ω) ω

lemma continuous_contW (ω : Ω) : Continuous fun t => contW S t ω := by
  by_cases hω : ω ∈ goodSet S
  · simpa [contW, hω] using continuous_of_mem_goodSet S hω
  · simp [contW, hω, continuous_const]

lemma contW_ae_eq (t : ℝ) : contW S t =ᵐ[P] (S.motion.W 0).W t := by
  filter_upwards [ae_mem_goodSet S] with ω hω
  simp [contW, hω]

lemma measurableSet_goodSet_filtration (t : ℝ) : MeasurableSet[S.filtration t] (goodSet S) := by
  have h0 : MeasurableSet[S.filtration 0] (goodSet S) := by
    have := measurableSet_augFiltration_of_null S.rawFiltration.rightCont P
      (measurableSet_goodSet S).compl (measure_compl_goodSet S)
    exact this.of_compl
  rcases le_total 0 t with ht | ht
  · exact S.filtration.mono ht _ h0
  · change MeasurableSet[augFiltration S.rawFiltration.rightCont P t] (goodSet S)
    rw [augFiltration_of_nonpos _ _ ht]
    exact h0

lemma measurable_contW (t : ℝ) : Measurable[S.filtration t] (contW S t) :=
  ((S.isBrownianFiltration 0).measurable t).indicator (measurableSet_goodSet_filtration S t)

lemma progressivelyMeasurable_contW :
    LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration fun ω s => contW S s ω :=
  LevyStochCalc.Probability.progressivelyMeasurable_of_rightContinuous (measurable_contW S)
    fun ω t => ((continuous_contW S ω).tendsto t).mono_left nhdsWithin_le_nhds

lemma measurable_uncurry_contW : Measurable fun p : Ω × ℝ => contW S p.2 p.1 :=
  (progressivelyMeasurable_contW S).measurable_uncurry

end Version

section Processes

/-- The unit vector of `ℝ¹`. -/
abbrev unitVec : Vec 1 := EuclideanSpace.single 0 1

lemma norm_smul_unitVec (r : ℝ) : ‖r • unitVec‖ = |r| := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

lemma enorm_smul_unitVec (r : ℝ) : ‖r • unitVec‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm, norm_smul_unitVec, ← Real.norm_eq_abs, ofReal_norm]

/-- The backward component `Y = W` of the solution, with continuous paths. -/
def termY (t : ℝ) (ω : Ω) : Vec 1 := contW S t ω • unitVec

/-- The forward component `X_t = -∫_0^t Y_s ds` of the solution. -/
def termX (t : ℝ) (ω : Ω) : Vec 1 := ∫ s in Set.Icc 0 t, -termY S s ω

/-- The control component `Z = I` of the solution. -/
def termZ : ℝ → Ω → Mat 1 1 := fun _ _ => Mat.identity 1

lemma W_eq_smul_unitVec (t : ℝ) (ω : Ω) : S.W t ω = (S.motion.W 0).W t ω • unitVec := by
  ext k
  fin_cases k
  simp

lemma termY_ae_eq (t : ℝ) : termY S t =ᵐ[P] S.W t := by
  filter_upwards [contW_ae_eq S t] with ω hω
  rw [termY, hω, W_eq_smul_unitVec]

lemma continuous_termY (ω : Ω) : Continuous fun t => termY S t ω :=
  (continuous_contW S ω).smul continuous_const

lemma progressivelyMeasurable_neg_termY :
    LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration
      fun ω s => -termY S s ω :=
  (continuous_id.smul continuous_const).neg.comp_progressivelyMeasurable (by simp)
    (progressivelyMeasurable_contW S)

lemma measurable_uncurry_termY : Measurable fun p : Ω × ℝ => termY S p.2 p.1 :=
  (measurable_uncurry_contW S).smul_const _

/-- The second moment of `Y_s = W_s` is `s`. -/
lemma lintegral_termY_sq {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ ω, ‖termY S s ω‖ₑ ^ 2 ∂P = ENNReal.ofReal s := by
  have h1 : (fun ω => ‖termY S s ω‖ₑ ^ 2) =ᵐ[P]
      fun ω => ENNReal.ofReal (((S.motion.W 0).W s ω - (S.motion.W 0).W 0 ω) ^ 2) := by
    filter_upwards [contW_ae_eq S s, (S.motion.W 0).initial_zero] with ω hω h0
    rw [termY, enorm_smul_unitVec, hω, h0, sub_zero, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [lintegral_congr_ae h1]
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rw [← ofReal_integral_eq_lintegral_ofReal, S.integral_increment_sq 0 le_rfl hs, sub_zero]
  · exact ((S.memLp_increment 0 0 s).integrable_sq)
  · exact ae_of_all _ fun _ => sq_nonneg _

lemma lintegral_lintegral_termY_sq_lt_top :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖termY S s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  rw [lintegral_lintegral_swap
    ((measurable_uncurry_termY S).enorm.pow_const 2).aemeasurable]
  calc ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖termY S s ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ _ in Set.Icc 0 T, ENNReal.ofReal T := by
        refine setLIntegral_mono measurable_const fun s hs => ?_
        rw [lintegral_termY_sq S hs.1]
        exact ENNReal.ofReal_le_ofReal hs.2
    _ < ∞ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

omit [MeasurableSpace Ω] in
lemma extendByZero_eq_indicator {E : Type} [NormedAddCommGroup E] (U : ℝ → Ω → E) :
    (fun p : Ω × ℝ => extendByZero T U p.2 p.1) =
      {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T}.indicator fun p => U p.2 p.1 := by
  funext p
  simp only [extendByZero, Set.indicator_apply, Set.mem_setOf_eq]

lemma measurableSet_snd_Icc : MeasurableSet {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T} :=
  measurableSet_Icc.preimage measurable_snd

lemma inM2_termY : InM2 P S.filtration T (termY S) where
  adapted t _ := ((measurable_contW S t).smul_const _).stronglyMeasurable
  measurable := by
    rw [extendByZero_eq_indicator]
    exact (measurable_uncurry_termY S).indicator (measurableSet_snd_Icc T)
  sq_integrable := lintegral_lintegral_termY_sq_lt_top S T

/-- The Cauchy–Schwarz inequality `(∫⁻ f)² ≤ μ(univ) ∫⁻ f²`. -/
lemma lintegral_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ a, f a ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ a, f a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ Set.univ ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = μ Set.univ * ∫⁻ a, f a ^ 2 ∂μ := by
        rw [mul_pow, hsq, hsq, mul_comm]
        simp only [ENNReal.rpow_two]

lemma enorm_termX_le {t : ℝ} (ht : t ≤ T) (ω : Ω) :
    ‖termX S t ω‖ₑ ≤ ∫⁻ s in Set.Icc 0 T, ‖termY S s ω‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp only [enorm_neg]
  exact lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht)

lemma measurable_uncurry_termX : Measurable fun p : Ω × ℝ => termX S p.2 p.1 := by
  have hset : MeasurableSet {q : (Ω × ℝ) × ℝ | q.2 ∈ Set.Icc 0 q.1.2} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hf : StronglyMeasurable (Function.uncurry fun (p : Ω × ℝ) (s : ℝ) =>
      (Set.Icc 0 p.2).indicator (fun s => -termY S s p.1) s) := by
    have : (Function.uncurry fun (p : Ω × ℝ) (s : ℝ) =>
        (Set.Icc 0 p.2).indicator (fun s => -termY S s p.1) s) =
        {q : (Ω × ℝ) × ℝ | q.2 ∈ Set.Icc 0 q.1.2}.indicator
          fun q => -termY S q.2 q.1.1 := by
      funext q
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_setOf_eq]
    rw [this]
    exact (((measurable_uncurry_termY S).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).neg.indicator
      hset).stronglyMeasurable
  have h := (hf.integral_prod_right (ν := volume)).measurable
  have heq : (fun p : Ω × ℝ => termX S p.2 p.1) = fun p : Ω × ℝ =>
      ∫ s, (Set.Icc 0 p.2).indicator (fun s => -termY S s p.1) s := by
    funext p
    exact (integral_indicator measurableSet_Icc).symm
  rw [heq]
  exact h

lemma inM2_termX : InM2 P S.filtration T (termX S) where
  adapted t _ := (progressivelyMeasurable_neg_termY S).stronglyMeasurable_setIntegral
    measurableSet_Icc Set.Icc_subset_Iic_self volume
  measurable := by
    rw [extendByZero_eq_indicator]
    exact (measurable_uncurry_termX S).indicator (measurableSet_snd_Icc T)
  sq_integrable := by
    have hA : ∀ ω, ∫⁻ t in Set.Icc 0 T, ‖termX S t ω‖ₑ ^ 2 ≤
        ENNReal.ofReal T * (ENNReal.ofReal T *
          ∫⁻ s in Set.Icc 0 T, ‖termY S s ω‖ₑ ^ 2) := by
      intro ω
      have hcs := lintegral_sq_le (volume.restrict (Set.Icc 0 T))
        (f := fun s => ‖termY S s ω‖ₑ)
        ((continuous_termY S ω).measurable.enorm.aemeasurable)
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero] at hcs
      calc ∫⁻ t in Set.Icc 0 T, ‖termX S t ω‖ₑ ^ 2
          ≤ ∫⁻ _ in Set.Icc 0 T, (∫⁻ s in Set.Icc 0 T, ‖termY S s ω‖ₑ) ^ 2 :=
            setLIntegral_mono measurable_const fun t ht => by
              gcongr; exact enorm_termX_le S T ht.2 ω
        _ ≤ ENNReal.ofReal T * (ENNReal.ofReal T *
              ∫⁻ s in Set.Icc 0 T, ‖termY S s ω‖ₑ ^ 2) := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
            gcongr
    calc ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖termX S t ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal T * (ENNReal.ofReal T *
            ∫⁻ s in Set.Icc 0 T, ‖termY S s ω‖ₑ ^ 2) ∂P := lintegral_mono hA
      _ = ENNReal.ofReal T * (ENNReal.ofReal T *
            ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖termY S s ω‖ₑ ^ 2 ∂volume ∂P) := by
          rw [lintegral_const_mul', lintegral_const_mul']
          · exact ENNReal.ofReal_ne_top
          · exact ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_lintegral_termY_sq_lt_top S T))

end Processes

section Solution

/-- A constant process is an integrand of the Itô integral on `[0, T]`. -/
lemma isItoIntegrand_const {k d : ℕ} (c : Mat k d) :
    IsItoIntegrand P S.filtration T fun _ _ => c where
  measurable := by
    rw [extendByZero_eq_indicator]
    exact measurable_const.indicator (measurableSet_snd_Icc T)
  progressive t _ := stronglyMeasurable_const.indicator
    (measurableSet_Icc.preimage (@measurable_snd _ _ (S.filtration t) _))
  sq_integrable := by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, measure_univ,
      mul_one]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) ENNReal.ofReal_lt_top

lemma isItoIntegrand_termZ : IsItoIntegrand P S.filtration T (termZ (Ω := Ω)) :=
  isItoIntegrand_const S T _

/-- The Itô integral of the indicator of `[0, T]` up to `t ∈ [0, T]` is `W_t`. -/
lemma stochasticIntegral_indicator_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) (H : Ω → ℝ → ℝ)
    (hH : ∀ ω, ∀ s ∈ Set.Icc 0 T, H ω s = 1) (hm : Measurable (Function.uncurry H))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration H)
    (hq : ∀ T', 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    LevyStochCalc.Brownian.Ito.stochasticIntegral (S.motion.W 0) S.filtration
      (S.isBrownianFiltration 0) H hm hp hq t =ᵐ[P] (S.motion.W 0).W t := by
  unfold LevyStochCalc.Brownian.Ito.stochasticIntegral
  have hm1 : Measurable (Function.uncurry fun (_ : Ω) (_ : ℝ) => (1 : ℝ)) := measurable_const
  have hp1 := LevyStochCalc.Probability.progressivelyMeasurable_const (Ω := Ω) S.filtration
    (1 : ℝ)
  have hq1 : ∀ T', 0 < T' → ∫⁻ _ω : Ω, ∫⁻ _s in Set.Icc (0 : ℝ) T',
      (‖(1 : ℝ)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun T' _ => by
    simp only [nnnorm_one, ENNReal.coe_one, one_pow, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, measure_univ, mul_one, one_mul]
    exact ENNReal.ofReal_lt_top
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    filter_upwards [LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos
      (S.motion.W 0) S.filtration (S.isBrownianFiltration 0) H hm hp hq le_rfl,
      (S.motion.W 0).initial_zero] with ω h1 h2
    rw [h1, h2]
    rfl
  · have hc := LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_congr_ae (S.motion.W 0)
      S.filtration (S.isBrownianFiltration 0) hm hp hq hm1 hp1 hq1 hpos
      (ae_of_all _ fun ω => (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs =>
        hH ω s ⟨hs.1, hs.2.trans ht.2⟩))
    exact hc.trans (LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_one (S.motion.W 0)
      S.filtration (S.isBrownianFiltration 0) hm1 hp1 hq1 hpos.le)

/-- `∫_0^t Z_s dW_s = W_t` for `Z = I` and `t ∈ [0, T]`. -/
lemma itoIntegral_termZ {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    S.itoIntegral (isItoIntegrand_termZ S T) t =ᵐ[P] S.W t := by
  have hall : ∀ᵐ ω ∂P, ∀ (a : Fin 1) (j : Fin 1),
      LevyStochCalc.Brownian.Ito.stochasticIntegral (S.motion.W j) S.filtration
        (S.isBrownianFiltration j) (fun ω' s => extendByZero T termZ s ω' (a, j))
        (((isItoIntegrand_termZ S T).measurable_entry a) j)
        (((isItoIntegrand_termZ S T).progressive_entry a) j)
        (((isItoIntegrand_termZ S T).lintegral_entry_lt_top a) j) t ω = (S.motion.W j).W t ω := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim j 0
    exact stochasticIntegral_indicator_eq S T ht _
      (fun ω s hs => by simp [extendByZero, termZ, Set.indicator_of_mem hs, Mat.identity]) _ _ _
  filter_upwards [hall] with ω hω
  ext a
  obtain rfl := Subsingleton.elim a 0
  simp [BrownianSetting.itoIntegral, MultidimBrownianMotion.stochasticIntegral, hω]

lemma sigma_termSolution :
    (fun s ω => (terminalGenerator S T).σ ω s (tripleProcess (termX S) (termY S) termZ s ω)
      (law P (tripleProcess (termX S) (termY S) termZ s))) = fun _ _ => 0 := by
  funext s ω
  simp [terminalGenerator, tripleProcess, termZ]

/-- The triple `X_t = -∫_0^t W_s ds`, `Y = W`, `Z = I` solves (1.1) for `terminalGenerator S T`
with `ξ₀ = 0`. -/
theorem terminalSolution_solves :
    SolvesMVFBSDE S T 0 (terminalGenerator S T) (termX S) (termY S) termZ := by
  have hσmem : IsItoIntegrand P S.filtration T fun s ω => (terminalGenerator S T).σ ω s
      (tripleProcess (termX S) (termY S) termZ s ω)
      (law P (tripleProcess (termX S) (termY S) termZ s)) := by
    rw [sigma_termSolution]; exact Acceptance.isItoIntegrand_zero _ _
  refine
    { X_mem := inM2_termX S T
      Y_mem := inM2_termY S T
      Z_mem := isItoIntegrand_termZ S T
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => by
        simp only [terminalGenerator, tripleProcess, Triple.y_mk]
        exact (continuous_termY S ω).neg.integrableOn_Icc
      f_integrable := ae_of_all _ fun ω => by
        simp only [terminalGenerator]
        exact integrableOn_zero
      forward := fun t _ => ?_
      backward := fun t ht => ?_ }
  · filter_upwards [Acceptance.itoIntegral_ae_zero S hσmem
      (fun s ω => congrFun (congrFun (sigma_termSolution S T) s) ω) t] with ω hω
    rw [hω]
    simp [terminalGenerator, tripleProcess, termX]
  · filter_upwards [termY_ae_eq S t, itoIntegral_termZ S T ht,
      itoIntegral_termZ S T ⟨ht.1.trans ht.2, le_rfl⟩] with ω hY ht' hT'
    rw [hY, ht', hT']
    simp [terminalGenerator]

end Solution

section Discrete

/-- The solution of (2.1) on `π_N` for `terminalGenerator S T` driven by the values of `W` on
the grid: `X_i = -τ_N ∑_{j<i} W_{t_j}`, `Y_i = W_{t_i}`, `Z_i = I`, `M = 0`. -/
def termTuple (N : ℕ) : Tuple Ω 1 1 1 N where
  X i ω := -(stepSize T N • ∑ j ∈ Finset.range i, S.W (gridTime T N j) ω)
  Y i ω := S.W (gridTime T N i) ω
  Z _ _ := Mat.identity 1
  M _ _ := 0

lemma termTuple_inSN {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    InSN P S.filtration T N (S.gridW T N) (termTuple S T N) := by
  have h0 := zero_inSN (n := 1) (m := 1) P S.filtration T N (S.gridW T N)
  have hsum : ∀ i : Fin (N + 1), (termTuple S T N).X i =
      -(stepSize T N • ∑ j ∈ Finset.range i, S.W (gridTime T N j)) := fun i => by
    funext ω; simp [termTuple]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ⟨S.stronglyMeasurable_W _, S.memLp_W _⟩,
    fun _ => memL2At_const _, h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩
  · rw [hsum]
    refine ((Finset.stronglyMeasurable_sum _ fun j hj => ?_).const_smul _).neg
    exact (S.stronglyMeasurable_W _).mono
      (S.filtration.mono (gridTime_mono hT N (Finset.mem_range.1 hj).le))
  · rw [hsum]
    exact ((memLp_finsetSum' _ fun j _ => S.memLp_W _).const_smul _).neg

lemma mulVec_identity_one (w : Vec 1) : Mat.mulVec (Mat.identity 1) w = w := by
  ext k
  simp [Mat.mulVec, Mat.identity, Matrix.one_mulVec]

lemma gridTime_self {T : ℝ} {N : ℕ} (hN : 1 ≤ N) : gridTime T N N = T := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
  simp [gridTime, stepSize, mul_div_cancel₀ _ this]

lemma termTuple_solvesScheme {N : ℕ} (hN : 1 ≤ N) :
    SolvesScheme P T N 0 (terminalGenerator S T) (S.gridW T N) (termTuple S T N) where
  forward i := ae_of_all _ fun ω => by
    simp only [increment, termTuple, Tuple.Θ, terminalGenerator, Triple.y_mk, Triple.z_mk,
      sub_self, Mat.mulVec_zero_left, add_zero, Fin.val_succ, Fin.val_castSucc,
      Finset.sum_range_succ, smul_add, smul_neg]
    abel
  backward i := ae_of_all _ fun ω => by
    simp [increment, termTuple, terminalGenerator, mulVec_identity_one, BrownianSetting.gridW]
  initial := ae_of_all _ fun ω => by simp [termTuple]
  terminal := ae_of_all _ fun ω => by
    simp [termTuple, terminalGenerator, gridTime_self hN]

/-- `termTuple S T N` solves (2.1) on `π_N` for `terminalGenerator S T`, driven by the values of
`W` on the grid. -/
theorem termTuple_isSolution {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    IsSolution P S.filtration T N 0 (terminalGenerator S T) (S.gridW T N) (termTuple S T N) :=
  ⟨termTuple_inSN S hT N, termTuple_solvesScheme S T hN⟩

end Discrete

end MVFBSDE
