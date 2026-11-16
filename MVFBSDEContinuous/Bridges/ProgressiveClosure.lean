/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ProgressiveSolution
import LevyStochCalc.Probability.CondExpModification
import LevyStochCalc.Brownian.ItoL2CompletionQuadVar
import LevyStochCalc.Brownian.ItoL2CompletionMaster
import LevyStochCalc.Probability.ProgressiveCadlag

/-!
# Solutions of (1.1) in the paper's class have right-continuous modifications

A solution `(X, Y, Z)` of (1.1) in the paper's class (`SolvesMVFBSDEM2`) need not have
continuous paths: `ℳ²` asks only for adapted, jointly measurable, square-integrable processes.
Each of `X` and `Y` is, at every fixed time, almost surely equal to the right-hand side of its
equation, whose time integral is continuous in time and whose stochastic integral has a
right-continuous adapted version. So `X` and `Y` have right-continuous adapted modifications
`X'` and `Y'`, which are progressively measurable; with a progressive version `Z'` of `Z`,
`(X', Y', Z')` solves `SolvesMVFBSDE` when the diffusion of the generator is progressively
measurable. The quantities `ERR_π` and `R_π` of Section 4 read `X` and `Y` only through their
laws at fixed times and `Z` only through its `dt ⊗ dP`-class, so they do not change.

* `progressiveOn_of_rightContinuous`: an adapted process with right-continuous paths on `[0, T]`
  is progressive.
* `exists_continuous_modification`: an adapted process that is, at each time, almost surely
  equal to a process with almost surely continuous paths has an adapted modification with
  continuous paths, when the filtration contains the null sets.
* `BrownianSetting.exists_rightCont_itoIntegral`: the Itô integral has a right-continuous
  adapted version on `[0, T]`.
* `SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE`: a solution in the paper's class, for a
  generator with `Generator.IsProgressiveσ`, has a modification `(X', Y')` of `(X, Y)` and a
  version `Z'` of `Z` with `(X', Y', Z')` a solution of `SolvesMVFBSDE`.
* `PaperSpec.time_error_adapted.of_solvesMVFBSDEM2_progressiveσ`,
  `PaperSpec.a_posterior_conts_errGrid_adapted.of_solvesMVFBSDEM2_progressiveσ`: the conclusions
  of Proposition 4.1 and of the corrected Theorem 4.2 hold for every solution in the paper's
  class, for generators whose diffusion is progressively measurable.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

section Progressive

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- An adapted process whose paths are right-continuous at every time of `[0, T]` is
progressively measurable on `[0, T]`. -/
theorem progressiveOn_of_rightContinuous {𝓕 : Filtration ℝ m0} {T : ℝ} {U : ℝ → Ω → E}
    (hadapt : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (U t))
    (hrc : ∀ ω, ∀ t ∈ Set.Icc 0 T, Tendsto (fun s => U s ω) (𝓝[>] t) (𝓝 (U t ω))) :
    ProgressiveOn 𝓕 T U := by
  intro t ht
  set c : ℕ → ℤ → ℝ := fun k j => max 0 (min ((j : ℝ) / 2 ^ k) t) with hcdef
  have hc : ∀ k j, c k j ∈ Set.Icc 0 t := fun k j =>
    ⟨le_max_left _ _, max_le ht.1 (min_le_right _ _)⟩
  have hcT : ∀ k j, c k j ∈ Set.Icc 0 T := fun k j => ⟨(hc k j).1, (hc k j).2.trans ht.2⟩
  have hmeas : ∀ k j, Measurable[𝓕 t] (U (c k j)) := fun k j =>
    ((hadapt _ (hcT k j)).mono (𝓕.mono (hc k j).2)).measurable
  letI : MeasurableSpace Ω := 𝓕 t
  set A : ℕ → Ω × ℝ → E := fun k p =>
    (Prod.snd ⁻¹' Set.Icc (0 : ℝ) t).indicator (fun q => U (c k ⌈(2 : ℝ) ^ k * q.2⌉) q.1) p
    with hAdef
  have hA : ∀ k, Measurable (A k) := by
    intro k
    have hΦ : Measurable fun q : Ω × ℤ => U (c k q.2) q.1 :=
      measurable_from_prod_countable_left fun j => hmeas k j
    have h1 : Measurable fun q : Ω × ℝ => U (c k ⌈(2 : ℝ) ^ k * q.2⌉) q.1 :=
      hΦ.comp (measurable_fst.prodMk (Int.measurable_ceil.comp
        (measurable_const.mul measurable_snd)))
    exact h1.indicator (measurable_snd measurableSet_Icc)
  have hlim : ∀ p : Ω × ℝ, Tendsto (fun k => A k p) atTop
      (𝓝 ((Set.Icc 0 t).indicator (fun s => U s p.1) p.2)) := by
    rintro ⟨ω, s⟩
    by_cases hs : s ∈ Set.Icc 0 t
    · have hmem : (ω, s) ∈ (Prod.snd ⁻¹' Set.Icc (0 : ℝ) t : Set (Ω × ℝ)) := hs
      simp only [hAdef, Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
      have hceil : ∀ k : ℕ, c k ⌈(2 : ℝ) ^ k * s⌉ =
          LevyStochCalc.Probability.dyadicCeil k t s := by
        intro k
        have h0 : 0 ≤ LevyStochCalc.Probability.dyadicCeil k t s :=
          hs.1.trans (LevyStochCalc.Probability.le_dyadicCeil k hs.2)
        simp only [hcdef, LevyStochCalc.Probability.dyadicCeil] at h0 ⊢
        exact max_eq_right h0
      simp only [hceil]
      have hge : Tendsto (fun k => LevyStochCalc.Probability.dyadicCeil k t s) atTop
          (𝓝[≥] s) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (LevyStochCalc.Probability.tendsto_dyadicCeil hs.2)
          (Eventually.of_forall fun k => LevyStochCalc.Probability.le_dyadicCeil k hs.2)
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hR : ContinuousWithinAt (fun r => U r ω) (Set.Ici s) s :=
        continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s hsT)
      exact hR.tendsto.comp hge
    · have hnm : (ω, s) ∉ (Prod.snd ⁻¹' Set.Icc (0 : ℝ) t : Set (Ω × ℝ)) := hs
      simp only [hAdef, Set.indicator_of_notMem hnm, Set.indicator_of_notMem hs]
      exact tendsto_const_nhds
  exact (measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.2 hlim)).stronglyMeasurable

/-- The dyadic approximation `⌊t 2ᵏ⌋ / 2ᵏ` of `t ≥ 0` from below at level `k`. -/
def dyadicBelow (k : ℕ) (t : ℝ) : ℝ := (⌊t * 2 ^ k⌋₊ : ℝ) / 2 ^ k

lemma dyadicBelow_nonneg (k : ℕ) (t : ℝ) : 0 ≤ dyadicBelow k t := by
  unfold dyadicBelow; positivity

lemma dyadicBelow_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : dyadicBelow k t ≤ t := by
  unfold dyadicBelow
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma tendsto_dyadicBelow {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => dyadicBelow k t) atTop (𝓝 t) := by
  have hlow : ∀ k : ℕ, t - (1 / 2 : ℝ) ^ k ≤ dyadicBelow k t := by
    intro k
    unfold dyadicBelow
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    rw [le_div_iff₀ hpos]
    have h1 : (t - (1 / 2 : ℝ) ^ k) * 2 ^ k = t * 2 ^ k - 1 := by
      rw [sub_mul, ← mul_pow]; norm_num
    rw [h1]
    linarith [Nat.lt_floor_add_one (t * 2 ^ k)]
  have hzero : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htop : Tendsto (fun k : ℕ => t - ((1 : ℝ) / 2) ^ k) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htop tendsto_const_nhds hlow
    (fun k => dyadicBelow_le ht k)

/-- An adapted process `U` on `[0, T]` that is, at every time, almost surely equal to a process
`V` whose paths are almost surely continuous on `[0, T]` has an adapted modification with
continuous paths, when `𝓕 0` contains the measurable `P`-null sets. -/
theorem exists_continuous_modification {P : Measure Ω} {𝓕 : Filtration ℝ m0}
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[𝓕 0] s) {T : ℝ}
    (hT : 0 ≤ T) {U V : ℝ → Ω → E} (hU : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (U t))
    (hV : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Set.Icc 0 T))
    (hUV : ∀ t ∈ Set.Icc 0 T, U t =ᵐ[P] V t) :
    ∃ U' : ℝ → Ω → E, (∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (U' t)) ∧
      (∀ ω, Continuous fun t => U' t ω) ∧ ∀ t ∈ Set.Icc 0 T, U' t =ᵐ[P] U t := by
  classical
  set q : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) / 2 ^ p.2 with hqdef
  have hgood : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Set.Icc 0 T) ∧
      ∀ p : ℕ × ℕ, q p ∈ Set.Icc 0 T → U (q p) ω = V (q p) ω := by
    refine hV.and (ae_all_iff.2 fun p => ?_)
    by_cases hp : q p ∈ Set.Icc 0 T
    · filter_upwards [hUV _ hp] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hp
  obtain ⟨N, hsub, hNmeas, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hout : ∀ ω, ω ∉ N → ContinuousOn (fun t => V t ω) (Set.Icc 0 T) ∧
      ∀ p : ℕ × ℕ, q p ∈ Set.Icc 0 T → U (q p) ω = V (q p) ω :=
    fun ω hω => not_not.1 fun h => hω (hsub h)
  have hNF : ∀ t, 0 ≤ t → MeasurableSet[𝓕 t] N := fun t ht =>
    𝓕.mono ht _ (hnull N hNmeas hN0)
  set cl : ℝ → ℝ := fun t => max 0 (min t T) with hcldef
  have hclm : ∀ t, cl t ∈ Set.Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hcl : ∀ t ∈ Set.Icc 0 T, cl t = t := fun t ht => by
    simp only [hcldef, min_eq_left ht.2, max_eq_right ht.1]
  refine ⟨fun t ω => if ω ∈ N then 0 else V (cl t) ω, fun t ht => ?_, fun ω => ?_,
    fun t ht => ?_⟩
  · have hq : ∀ k, q (⌊t * 2 ^ k⌋₊, k) = dyadicBelow k t := fun k => rfl
    have hqI : ∀ k, dyadicBelow k t ∈ Set.Icc 0 T := fun k =>
      ⟨dyadicBelow_nonneg k t, (dyadicBelow_le ht.1 k).trans ht.2⟩
    have hstep : ∀ k : ℕ, Measurable[𝓕 t] fun ω => if ω ∈ N then (0 : E)
        else U (dyadicBelow k t) ω := fun k =>
      Measurable.ite (hNF t ht.1) measurable_const
        (((hU _ (hqI k)).mono (𝓕.mono (dyadicBelow_le ht.1 k))).measurable)
    have hlim : Tendsto (fun (k : ℕ) (ω : Ω) => if ω ∈ N then (0 : E)
        else U (dyadicBelow k t) ω) atTop (𝓝 fun ω => if ω ∈ N then 0 else V (cl t) ω) := by
      rw [tendsto_pi_nhds]
      intro ω
      by_cases hω : ω ∈ N
      · simp only [hω, if_true]
        exact tendsto_const_nhds
      · simp only [hω, if_false]
        have heq : (fun k : ℕ => U (dyadicBelow k t) ω) = fun k => V (dyadicBelow k t) ω := by
          funext k
          rw [← hq k]
          exact (hout ω hω).2 _ (by rw [hq k]; exact hqI k)
        rw [heq, hcl t ht]
        have hwithin : Tendsto (fun k => dyadicBelow k t) atTop (𝓝[Set.Icc 0 T] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicBelow ht.1)
            (Eventually.of_forall hqI)
        exact ((hout ω hω).1 t ht).tendsto.comp hwithin
    letI : MeasurableSpace Ω := 𝓕 t
    exact (measurable_of_tendsto_metrizable hstep hlim).stronglyMeasurable
  · by_cases hω : ω ∈ N
    · simp only [hω, if_true]
      exact continuous_const
    · simp only [hω, if_false]
      exact (hout ω hω).1.comp_continuous hclc hclm
  · filter_upwards [hUV t ht, compl_mem_ae_iff.2 hN0] with ω hω hωN
    have hωN' : ω ∉ N := hωN
    simp only [hωN', if_false, hcl t ht, hω]

end Progressive

/-- The integral over `[a, b]` is the interval integral from `a` to `b`. -/
lemma setIntegral_Icc_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Set.Icc a b, φ s = ∫ s in a..b, φ s := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- For `φ` integrable on `[0, T]` and `t ∈ [0, T]`,
`∫_{[t, T]} φ - ∫_{[0, T]} φ = -∫_0^t φ`. -/
lemma setIntegral_Icc_sub_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} {T t : ℝ} (hφ : IntegrableOn φ (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    (∫ s in Set.Icc t T, φ s) - ∫ s in Set.Icc 0 T, φ s = -∫ s in (0 : ℝ)..t, φ s := by
  rw [setIntegral_Icc_eq_intervalIntegral ht.2,
    setIntegral_Icc_eq_intervalIntegral (ht.1.trans ht.2)]
  have h1 : IntervalIntegrable φ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (hφ.mono_set (Set.Icc_subset_Icc le_rfl ht.2))
  have h2 : IntervalIntegrable φ volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2
      (hφ.mono_set (Set.Icc_subset_Icc ht.1 le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  abel

/-- The primitive `t ↦ ∫_0^t φ` of a function integrable on `[0, T]` is continuous on
`[0, T]`. -/
lemma continuousOn_primitive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} {T : ℝ} (hT : 0 ≤ T) (hφ : IntegrableOn φ (Set.Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, φ s) (Set.Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := φ) (by rwa [Set.uIcc_of_le hT])
  rwa [Set.uIcc_of_le hT] at h

namespace BrownianSetting

variable {P : Measure Ω} [IsProbabilityMeasure P] (S : BrownianSetting P d)

/-- The time-`0` σ-algebra of `𝔽` contains the measurable `P`-null sets. -/
lemma measurableSet_filtration_zero_of_null {s : Set Ω} (hs : MeasurableSet s) (h0 : P s = 0) :
    MeasurableSet[S.filtration 0] s :=
  measurableSet_augFiltration_of_null _ _ hs h0

/-- The Itô integral `t ↦ ∫_0^t H_s dW_s` of an integrand on `[0, T]` has a version that is
adapted on `[0, T]` and right-continuous at every time `t ≥ 0`, along every path. -/
theorem exists_rightCont_itoIntegral {T : ℝ} {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P S.filtration T H) :
    ∃ J : ℝ → Ω → Vec k, (∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (J t)) ∧
      (∀ ω, ∀ t, 0 ≤ t → Tendsto (fun s => J s ω) (𝓝[>] t) (𝓝 (J t ω))) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] S.itoIntegral hH t := by
  haveI := S.isRightContinuous_filtration
  set F : Fin k → Fin d → ℝ → Ω → ℝ := fun a l t => stochasticIntegralBrownian (S.motion.W l)
    S.filtration (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
    (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t
    with hFdef
  have hrow : ∀ a t ω, S.itoIntegral hH t ω a = ∑ l, F a l t ω := fun a t ω => rfl
  have hmart : ∀ a l, Martingale (F a l) S.filtration P := fun a l =>
    martingale_stochasticIntegralBrownian (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) _ (hH.measurable_entry a l) (hH.progressive_entry a l)
      (hH.lintegral_entry_lt_top a l)
  have hmem : ∀ a l t, MemLp (F a l t) 2 P := fun a l t =>
    stochasticIntegralBrownian_memLp (S.motion.W l) S.filtration (S.isBrownianFiltration l) _
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t
  set ξ : Fin k → Ω → ℝ := fun a ω => ∑ l, F a l T ω with hξdef
  have hξ : ∀ a, MemLp (ξ a) 2 P := fun a =>
    memLp_finsetSum Finset.univ fun l _ => hmem a l T
  have hcond : ∀ a, ∀ t ∈ Set.Icc 0 T, P[ξ a | S.filtration t] =ᵐ[P] fun ω => ∑ l, F a l t ω := by
    intro a t ht
    have hsum : ξ a = ∑ l, F a l T := by
      funext ω; simp only [hξdef, Finset.sum_apply]
    rw [hsum]
    refine (condExp_finsetSum (fun l _ => (hmem a l T).integrable one_le_two) _).trans ?_
    filter_upwards [ae_all_iff.2 fun l => (hmart a l).condExp_ae_eq ht.2] with ω hω
    simp only [Finset.sum_apply, hω]
  set R : Fin k → ℝ → Ω → ℝ := fun a t ω =>
    LevyStochCalc.Probability.condExpModif P S.filtration (ξ a) (Real.toNNReal t) ω with hRdef
  have hRad : ∀ a, ∀ t, 0 ≤ t → Measurable[S.filtration t] (R a t) := by
    intro a t ht
    have h := LevyStochCalc.Probability.adapted_condExpModif (μ := P) (ℱ := S.filtration)
      (ξ := ξ a) (Real.toNNReal t)
    rw [LevyStochCalc.Probability.restrictNNReal_apply, Real.coe_toNNReal t ht] at h
    exact h
  have hRae : ∀ a, ∀ t ∈ Set.Icc 0 T, R a t =ᵐ[P] fun ω => ∑ l, F a l t ω := by
    intro a t ht
    have h := LevyStochCalc.Probability.condExpModif_ae_eq (μ := P) (ℱ := S.filtration)
      (hξ a) (Real.toNNReal t)
    rw [Real.coe_toNNReal t ht.1] at h
    exact h.trans (hcond a t ht)
  have hRrc : ∀ a ω, ∀ t, 0 ≤ t → Tendsto (fun s => R a s ω) (𝓝[>] t) (𝓝 (R a t ω)) := by
    intro a ω t ht
    have hφ : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] (Real.toNNReal t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.toNNReal_lt_toNNReal_iff'.2 ⟨hs, ht.trans_lt hs⟩
    exact (LevyStochCalc.Probability.continuousWithinAt_condExpModif (μ := P)
      (ℱ := S.filtration) (ξ := ξ a) (Real.toNNReal t) ω).tendsto.comp hφ
  refine ⟨fun t ω => WithLp.toLp 2 fun a => R a t ω, fun t ht => ?_, fun ω t ht => ?_,
    fun t ht => ?_⟩
  · have h : ∀ a, Measurable[S.filtration t] (R a t) := fun a => hRad a t ht.1
    letI : MeasurableSpace Ω := S.filtration t
    exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ h)).stronglyMeasurable
  · exact ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k => ℝ)).tendsto _).comp
      (tendsto_pi_nhds.2 fun a => hRrc a ω t ht)
  · filter_upwards [ae_all_iff.2 fun a => hRae a t ht] with ω hω
    ext a
    rw [hrow]
    exact hω a

end BrownianSetting

section Invariance

variable {P : Measure Ω} {T : ℝ}

/-- Jointly measurable processes that are, at each time of `[0, T]`, almost surely equal agree
`dt ⊗ dP`-almost everywhere on `[0, T]`. -/
lemma aeEqOn_of_forall_ae_eq [SFinite P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {U V : ℝ → Ω → E}
    (hU : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1)
    (hV : Measurable fun p : Ω × ℝ => extendByZero T V p.2 p.1)
    (h : ∀ t ∈ Set.Icc 0 T, U t =ᵐ[P] V t) : AeEqOn P T U V := by
  have hset : MeasurableSet {p : Ω × ℝ | extendByZero T U p.2 p.1 = extendByZero T V p.2 p.1} :=
    measurableSet_eq_fun hU hV
  have h1 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ∀ᵐ ω ∂P,
      extendByZero T U s ω = extendByZero T V s ω := by
    refine Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Set.Icc 0 T
    · filter_upwards [h s hs] with ω hω
      simp only [extendByZero, Set.indicator_of_mem hs, hω]
    · exact Eventually.of_forall fun ω => by
        simp only [extendByZero, Set.indicator_of_notMem hs]
  have h2 := (Measure.ae_ae_comm (μ := P) (ν := volume.restrict (Set.Icc (0 : ℝ) T)) hset).2 h1
  filter_upwards [h2] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsI
  simpa only [extendByZero, Set.indicator_of_mem hsI] using hs

variable {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

/-- A coefficient `c(ω, s, Θ_s, ℙ_{Θ_s})` along `(X', Y', Z')` and along `(X, Y, Z)` agrees
`dt ⊗ dP`-almost everywhere on `[0, T]` when the three components do and the laws of the
triples agree for almost every time. -/
lemma AeEqOn.coeff₃ {F : Type*} (c : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hX : AeEqOn P T X' X) (hY : AeEqOn P T Y' Y) (hZ : AeEqOn P T Z' Z)
    (hlaw : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      law P (tripleProcess X' Y' Z' s) = law P (tripleProcess X Y Z s)) :
    AeEqOn P T (fun s ω => c ω s (tripleProcess X' Y' Z' s ω) (law P (tripleProcess X' Y' Z' s)))
      (fun s ω => c ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) := by
  filter_upwards [hX, hY, hZ] with ω h1 h2 h3
  filter_upwards [h1, h2, h3, hlaw] with s e1 e2 e3 e4
  simp only [tripleProcess, e1, e2, e3] at e4 ⊢
  rw [e4]

/-- The laws of the triples along `(X', Y', Z')` and `(X, Y, Z)` agree at almost every time of
`[0, T]` when `X', Y'` are modifications of `X, Y` on `[0, T]` and `Z'` is equal to `Z`
`dt ⊗ dP`-almost everywhere, all jointly measurable. -/
lemma law_tripleProcess_ae_eq [SFinite P] (hX : ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t)
    (hY : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t)
    (hZm : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1)
    (hZ'm : Measurable fun p : Ω × ℝ => extendByZero T Z' p.2 p.1) (hZ : AeEqOn P T Z' Z) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      law P (tripleProcess X' Y' Z' s) = law P (tripleProcess X Y Z s) := by
  filter_upwards [hZ.ae_ae_swap hZm hZ'm, ae_restrict_mem measurableSet_Icc] with s hs hsI
  refine Measure.map_congr ?_
  filter_upwards [hs, hX s hsI, hY s hsI] with ω h1 h2 h3
  simp only [tripleProcess, h1, h2, h3]

/-- `ERR_π` is unchanged when `X` and `Y` are replaced by modifications on `[0, T]`. -/
lemma errGrid_congr_modification (𝓕 : Filtration ℝ m0) (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    (hX : ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) (hY : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t)
    (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) :
    errGrid P 𝓕 T N X' Y' Z Xh Yh Zh = errGrid P 𝓕 T N X Y Z Xh Yh Zh := by
  unfold errGrid
  congr 1
  refine iSup_congr fun i => ?_
  have hi : gridTime T N i ∈ Set.Icc 0 T := gridTime_mem_Icc hT hN (Nat.lt_succ_iff.1 i.2)
  unfold meanSq
  congr 1
  · exact lintegral_congr_ae ((hX _ hi).mono fun ω hω => by simp only [hω])
  · exact lintegral_congr_ae ((hY _ hi).mono fun ω hω => by simp only [hω])

/-- `R_π` is unchanged when `X` and `Y` are replaced by modifications on `[0, T]`. -/
lemma pathRegularity_congr_modification (𝓕 : Filtration ℝ m0) (hT : 0 ≤ T) {N : ℕ}
    (hX : ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) (hY : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) :
    pathRegularity P 𝓕 T N X' Y' Z = pathRegularity P 𝓕 T N X Y Z := by
  unfold pathRegularity
  congr 1
  refine iSup_congr fun i => iSup_congr fun t => iSup_congr fun ht => ?_
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have h0 : gridTime T N i ∈ Set.Icc 0 T := gridTime_mem_Icc hT hN i.2.le
  have h1 : gridTime T N (i + 1) ∈ Set.Icc 0 T := gridTime_mem_Icc hT hN i.2
  have htI : t ∈ Set.Icc 0 T := ⟨h0.1.trans ht.1, ht.2.trans h1.2⟩
  unfold meanSq
  congr 1
  · exact lintegral_congr_ae ((hX t htI).mp ((hX _ h0).mono fun ω h1 h2 => by
      simp only [h1, h2]))
  · exact lintegral_congr_ae ((hY t htI).mp ((hY _ h0).mono fun ω h1 h2 => by
      simp only [h1, h2]))

end Invariance

section Transfer

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a solution `(X, Y, Z)` of (1.1) in the paper's class, the forward process `X` has a
modification on `[0, T]` that is adapted on `[0, T]` and right-continuous at every time
`t ≥ 0`, along every path. -/
theorem SolvesMVFBSDEM2.exists_rightCont_X {S : BrownianSetting P d} {T : ℝ} (hT : 0 ≤ T)
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    ∃ X' : ℝ → Ω → Vec n, (∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (X' t)) ∧
      (∀ ω, ∀ t, 0 ≤ t → Tendsto (fun s => X' s ω) (𝓝[>] t) (𝓝 (X' t ω))) ∧
      ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hspec := h.σ_mem.exists_isItoIntegrand_ae_eq.choose_spec
  obtain ⟨J, hJad, hJrc, hJae⟩ := S.exists_rightCont_itoIntegral hspec.1
  have hI : ∀ t, S.itoIntegralM2 h.σ_mem t = S.itoIntegral hspec.1 t := fun t => rfl
  set φ : Ω → ℝ → Vec n := fun ω s =>
    gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)) with hφdef
  set U : ℝ → Ω → Vec n := fun t ω => X t ω - X 0 ω - J t ω with hUdef
  set V : ℝ → Ω → Vec n := fun t ω => ∫ s in (0 : ℝ)..t, φ ω s with hVdef
  have hU : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (U t) := fun t ht =>
    ((h.X_mem.adapted t ht).sub ((h.X_mem.adapted 0 h0).mono (S.filtration.mono ht.1))).sub
      (hJad t ht)
  have hV : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Set.Icc 0 T) := by
    filter_upwards [h.b_integrable] with ω hω
    exact continuousOn_primitive hT hω
  have hUV : ∀ t ∈ Set.Icc 0 T, U t =ᵐ[P] V t := by
    intro t ht
    filter_upwards [h.forward t ht, h.forward 0 h0, hJae t ht,
      ItoStep.itoIntegral_zero_ae S hspec.1] with ω h1 h2 h3 h4
    have hz : ∫ s in Set.Icc (0 : ℝ) 0, φ ω s = 0 := by
      rw [setIntegral_Icc_eq_intervalIntegral le_rfl, intervalIntegral.integral_same]
    simp only [hUdef, hVdef]
    rw [h1, h2, h3, ← setIntegral_Icc_eq_intervalIntegral ht.1]
    simp only [hI] at h4 ⊢
    rw [h4]
    simp only [hφdef] at hz ⊢
    rw [hz]
    simp only [Pi.zero_apply]
    abel
  obtain ⟨U', hU'ad, hU'c, hU'ae⟩ :=
    exists_continuous_modification (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0)
      hT hU hV hUV
  refine ⟨fun t ω => X 0 ω + U' t ω + J t ω, fun t ht => ?_, fun ω t ht => ?_, fun t ht => ?_⟩
  · exact (((h.X_mem.adapted 0 h0).mono (S.filtration.mono ht.1)).add (hU'ad t ht)).add
      (hJad t ht)
  · exact (tendsto_const_nhds.add
      (((hU'c ω).tendsto t).mono_left nhdsWithin_le_nhds)).add (hJrc ω t ht)
  · filter_upwards [hU'ae t ht] with ω hω
    simp only [hω, hUdef]
    abel

/-- For a solution `(X, Y, Z)` of (1.1) in the paper's class, the backward process `Y` has a
modification on `[0, T]` that is adapted on `[0, T]` and right-continuous at every time
`t ≥ 0`, along every path. -/
theorem SolvesMVFBSDEM2.exists_rightCont_Y {S : BrownianSetting P d} {T : ℝ} (hT : 0 ≤ T)
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    ∃ Y' : ℝ → Ω → Vec m, (∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (Y' t)) ∧
      (∀ ω, ∀ t, 0 ≤ t → Tendsto (fun s => Y' s ω) (𝓝[>] t) (𝓝 (Y' t ω))) ∧
      ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hspec := h.Z_mem.exists_isItoIntegrand_ae_eq.choose_spec
  obtain ⟨J, hJad, hJrc, hJae⟩ := S.exists_rightCont_itoIntegral hspec.1
  have hI : ∀ t, S.itoIntegralM2 h.Z_mem t = S.itoIntegral hspec.1 t := fun t => rfl
  set φ : Ω → ℝ → Vec m := fun ω s =>
    gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)) with hφdef
  set U : ℝ → Ω → Vec m := fun t ω => Y t ω - Y 0 ω - J t ω with hUdef
  set V : ℝ → Ω → Vec m := fun t ω => -∫ s in (0 : ℝ)..t, φ ω s with hVdef
  have hU : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (U t) := fun t ht =>
    ((h.Y_mem.adapted t ht).sub ((h.Y_mem.adapted 0 h0).mono (S.filtration.mono ht.1))).sub
      (hJad t ht)
  have hV : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Set.Icc 0 T) := by
    filter_upwards [h.f_integrable] with ω hω
    exact (continuousOn_primitive hT hω).neg
  have hUV : ∀ t ∈ Set.Icc 0 T, U t =ᵐ[P] V t := by
    intro t ht
    filter_upwards [h.backward t ht, h.backward 0 h0, hJae t ht,
      ItoStep.itoIntegral_zero_ae S hspec.1, h.f_integrable] with ω h1 h2 h3 h4 h5
    have hsub := setIntegral_Icc_sub_eq h5 ht
    simp only [hUdef, hVdef]
    rw [h1, h2, h3, ← hsub]
    simp only [hI] at h4 ⊢
    rw [h4]
    simp only [Pi.zero_apply]
    abel
  obtain ⟨U', hU'ad, hU'c, hU'ae⟩ :=
    exists_continuous_modification (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0)
      hT hU hV hUV
  refine ⟨fun t ω => Y 0 ω + U' t ω + J t ω, fun t ht => ?_, fun ω t ht => ?_, fun t ht => ?_⟩
  · exact (((h.Y_mem.adapted 0 h0).mono (S.filtration.mono ht.1)).add (hU'ad t ht)).add
      (hJad t ht)
  · exact (tendsto_const_nhds.add
      (((hU'c ω).tendsto t).mono_left nhdsWithin_le_nhds)).add (hJrc ω t ht)
  · filter_upwards [hU'ae t ht] with ω hω
    simp only [hω, hUdef]
    abel

/-- A process progressively measurable on `[0, T]` is jointly measurable on `Ω × [0, T]`. -/
lemma ProgressiveOn.measurable_extendByZero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 ≤ T) {U : ℝ → Ω → E}
    (hU : ProgressiveOn 𝓕 T U) : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1 :=
  ((hU T ⟨hT, le_rfl⟩).measurable).mono
    (sup_le_sup_right (MeasurableSpace.comap_mono (𝓕.le T)) _) le_rfl

/-- A solution `(X, Y, Z)` of (1.1) in the paper's class, for a generator whose diffusion is
progressively measurable, has modifications `X'` of `X` and `Y'` of `Y` on `[0, T]` and a
version `Z'` of `Z` (equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`) such that
`(X', Y', Z')` solves `SolvesMVFBSDE`. -/
theorem SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE {S : BrownianSetting P d} {T : ℝ}
    (hT : 0 ≤ T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n}
    {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z)
    (hgen : gen.IsProgressiveσ S.filtration T) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      (∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      AeEqOn P T Z' Z ∧ SolvesMVFBSDE S T ξ₀ gen X' Y' Z' := by
  obtain ⟨X', hX'ad, hX'rc, hX'ae⟩ := h.exists_rightCont_X hT
  obtain ⟨Y', hY'ad, hY'rc, hY'ae⟩ := h.exists_rightCont_Y hT
  obtain ⟨Z', hZ', hZae⟩ := h.Z_mem.exists_isItoIntegrand_ae_eq
  have hXp : ProgressiveOn S.filtration T X' :=
    progressiveOn_of_rightContinuous hX'ad fun ω t ht => hX'rc ω t ht.1
  have hYp : ProgressiveOn S.filtration T Y' :=
    progressiveOn_of_rightContinuous hY'ad fun ω t ht => hY'rc ω t ht.1
  have hXm := hXp.measurable_extendByZero hT
  have hYm := hYp.measurable_extendByZero hT
  have hXe : AeEqOn P T X' X := aeEqOn_of_forall_ae_eq hXm h.X_mem.measurable hX'ae
  have hYe : AeEqOn P T Y' Y := aeEqOn_of_forall_ae_eq hYm h.Y_mem.measurable hY'ae
  have hlaw := law_tripleProcess_ae_eq hX'ae hY'ae h.Z_mem.measurable hZ'.measurable hZae
  have hb := AeEqOn.coeff₃ gen.b hXe hYe hZae hlaw
  have hσ := AeEqOn.coeff₃ gen.σ hXe hYe hZae hlaw
  have hf := AeEqOn.coeff₃ gen.f hXe hYe hZae hlaw
  have hsqX : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X' s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X' s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X s ω‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hXe.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := h.X_mem.sq_integrable
  have hsqY : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y' s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y' s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y s ω‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hYe.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := h.Y_mem.sq_integrable
  have hsqσ : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X' Y' Z' s ω)
      (law P (tripleProcess X' Y' Z' s))‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X' Y' Z' s ω)
          (law P (tripleProcess X' Y' Z' s))‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X Y Z s ω)
          (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hσ.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := h.σ_mem.sq_integrable
  have hσ' := isItoIntegrand_σ_of_progressiveOn hgen hXp hYp hZ'.progressive hsqσ
  have hXT : X' T =ᵐ[P] X T := hX'ae T ⟨hT, le_rfl⟩
  have hlawT : law P (X' T) = law P (X T) := Measure.map_congr hXT
  refine ⟨X', Y', Z', hX'ae, hY'ae, hZae, ⟨⟨hX'ad, hXm, hsqX⟩, ⟨hY'ad, hYm, hsqY⟩, hZ', hσ',
    ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · filter_upwards [h.b_integrable, hb] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [h.f_integrable, hf] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [hX'ae t ht, h.forward t ht, S.itoIntegralM2_ae_eq h.σ_mem hσ' hσ ht, hb]
      with ω h0 h1 h2 h3
    rw [h0, h1, h2, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc le_rfl ht.2) h3)]
  · have hTI : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    filter_upwards [hY'ae t ht, h.backward t ht, S.itoIntegralM2_ae_eq h.Z_mem hZ' hZae ht,
      S.itoIntegralM2_ae_eq h.Z_mem hZ' hZae hTI, hf, hXT] with ω h0 h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, hlawT, h5, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc ht.1 le_rfl) h4)]

end Transfer

namespace PaperSpec

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients, as
`time_error_adapted` states it, holds for every solution of (1.1) in the paper's class, for
generators whose diffusion is progressively measurable. -/
theorem time_error_adapted.of_solvesMVFBSDEM2_progressiveσ (H : time_error_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsProgressiveσ S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hgen ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hX, hY, hZ, hsol'⟩ := hsol.exists_modification_solvesMVFBSDE hT.le hgen
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 u hu => ?_⟩
  have := hN N h1 h2 u hu
  rwa [errGrid_congr_modification _ hT.le h1 hX hY, errGrid_congr _ hT.le hZ,
    pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ] at this

/-- The corrected Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, as
`a_posterior_conts_errGrid_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators whose diffusion is progressively measurable. -/
theorem a_posterior_conts_errGrid_adapted.of_solvesMVFBSDEM2_progressiveσ
    (H : a_posterior_conts_errGrid_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsProgressiveσ S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hgen ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hX, hY, hZ, hsol'⟩ := hsol.exists_modification_solvesMVFBSDE hT.le hgen
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  rwa [errGrid_congr_modification _ hT.le h1 hX hY, errGrid_congr _ hT.le hZ,
    pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ] at this

end PaperSpec

end MVFBSDE
