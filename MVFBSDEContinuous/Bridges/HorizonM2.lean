/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ProgressiveCorollaries
import MVFBSDEContinuous.Horizon.ItoTransfer

/-!
# Solutions in `ℳ²` on the horizon `[0, T]`

The paper's Section 4 setting (arXiv v3, lines 353–367 and 2373–2385) is a Brownian motion on
`[0, T]`, the augmented filtration of `σ(𝓕₀, W_s : s ≤ t)`, and a solution of (1.1) in `ℳ²`:
adapted, jointly measurable, square-integrable processes. This file states that class for a
finite-horizon setting `S : BrownianSettingOn P T d` and shows that, under (H.1), (H.2),
adapted coefficients and the joint measurability of the diffusion, such a solution has
modifications `X'`, `Y'` of `X`, `Y` and a version `Z'` of `Z` that solve `SolvesMVFBSDEOn`.

The Itô integral `IsMatItoIntegralAt` on `[0, T]` is the `L²` limit of the elementary integrals
of adapted step integrands converging to the integrand; for an integrand in `ℳ²` it is the
integral of any progressively measurable version (`isMatItoIntegralAt_congr`), and it is unique
up to a null set (`isMatItoIntegralAt_unique`).

* `BrownianSettingOn.isRightContinuous_filtration`: the filtration of a finite-horizon setting
  is right-continuous; the proof reads it in the extension of the space by independent noise.
* `BrownianSettingOn.exists_rightCont_of_isMatItoIntegralAt`: the Itô integral on `[0, T]` of an
  `ℳ²` integrand has a right-continuous adapted version.
* `SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z`: `X, Y, Z` and `σ(·, Θ, ℙ_Θ)` lie in `ℳ²`, the drift and
  driver are almost surely integrable, and for every `t ∈ [0, T]`, almost surely, the two
  equations of (1.1) hold with the Itô integrals of `IsMatItoIntegralAt`.
* `SolvesMVFBSDEOnM2.exists_modification_solvesMVFBSDEOn_of_isAdapted_w2`: the modification.
* `SolvesMVFBSDEOnM2.exists_solvesMVFBSDEOn_invariant_w2`: the modification, with the invariance
  of `Y_0`, `ERR_π`, `ERR`, `R_π` and `Z̄_i`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

section Congr

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ} {d : ℕ}

/-- The Itô integral of `IsMatItoIntegralAt` at `t ∈ [0, T]` depends only on the
`dt ⊗ dP`-class of the integrand on `[0, T]`. -/
theorem isMatItoIntegralAt_congr {𝓕 : Filtration ℝ m0} {k : ℕ} {W : Fin d → ℝ → Ω → ℝ}
    {H H' : ℝ → Ω → Mat k d} {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hae : AeEqOn P T H' H)
    {J : Ω → Vec k} (hJ : IsMatItoIntegralAt P 𝓕 T W H t J) :
    IsMatItoIntegralAt P 𝓕 T W H' t J := by
  obtain ⟨Jaj, hJaj, hJe⟩ := hJ
  refine ⟨Jaj, fun a j => ⟨(hJaj a j).1, fun G hG hconv => (hJaj a j).2 G hG ?_⟩, hJe⟩
  refine hconv.congr fun n => lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hω' := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc le_rfl ht.2) hω
  refine lintegral_congr_ae ?_
  filter_upwards [hω', ae_restrict_mem measurableSet_Icc] with s hs hsI
  have hsT : s ∈ Set.Icc 0 T := ⟨hsI.1, hsI.2.trans ht.2⟩
  simp only [extendByZero, Set.indicator_of_mem hsT, hs]

/-- The Itô integral of `IsMatItoIntegralAt` is almost everywhere strongly measurable. -/
lemma aestronglyMeasurable_of_isMatItoIntegralAt {𝓕 : Filtration ℝ m0} {k : ℕ}
    {W : Fin d → ℝ → Ω → ℝ} {H : ℝ → Ω → Mat k d} {t : ℝ} {J : Ω → Vec k}
    (hJ : IsMatItoIntegralAt P 𝓕 T W H t J) : AEStronglyMeasurable J P := by
  obtain ⟨Jaj, hJaj, hJe⟩ := hJ
  have hm : AEMeasurable (fun ω => (WithLp.toLp 2 fun a => ∑ j, Jaj a j ω : Vec k)) P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_lambda _ fun a =>
      Finset.aemeasurable_fun_sum _ fun j _ => (hJaj a j).1.aemeasurable)
  exact hm.aestronglyMeasurable.congr hJe.symm

end Congr

/-- For an integrand of the Itô integral in a `BrownianSetting`, each row of the Itô integral at
`t ∈ [0, T]` is the conditional expectation given `𝔽_t` of that row at `T`. -/
lemma BrownianSetting.condExp_itoIntegral_apply {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (S : BrownianSetting μ d) {T : ℝ} {k : ℕ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand μ S.filtration T H) (a : Fin k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    μ[fun ω => S.itoIntegral hH T ω a | S.filtration t]
      =ᵐ[μ] fun ω => S.itoIntegral hH t ω a := by
  set F : Fin d → ℝ → Ω → ℝ := fun l t => stochasticIntegralBrownian (S.motion.W l)
    S.filtration (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
    (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t
    with hFdef
  have hrow : ∀ t ω, S.itoIntegral hH t ω a = ∑ l, F l t ω := fun t ω => rfl
  have hmart : ∀ l, Martingale (F l) S.filtration μ := fun l =>
    martingale_stochasticIntegralBrownian (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) _ (hH.measurable_entry a l) (hH.progressive_entry a l)
      (hH.lintegral_entry_lt_top a l)
  have hmem : ∀ l t, MemLp (F l t) 2 μ := fun l t =>
    stochasticIntegralBrownian_memLp (S.motion.W l) S.filtration (S.isBrownianFiltration l) _
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t
  have hsum : (fun ω => S.itoIntegral hH T ω a) = ∑ l, F l T := by
    funext ω
    simp only [hrow, Finset.sum_apply]
  rw [hsum]
  refine (condExp_finsetSum (fun l _ => (hmem l T).integrable one_le_two) _).trans ?_
  filter_upwards [ae_all_iff.2 fun l => (hmart l).condExp_ae_eq ht.2] with ω hω
  simp only [Finset.sum_apply, hω, hrow]

namespace Bridges

namespace BrownianSettingOn

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {d : ℕ} (S : BrownianSettingOn P T d)

/-- The time-`0` σ-algebra of the filtration contains the measurable `P`-null sets. -/
lemma measurableSet_filtration_zero_of_null {s : Set Ω} (hs : MeasurableSet s) (h0 : P s = 0) :
    MeasurableSet[S.filtration 0] s := by
  rw [S.filtration_apply]
  exact measurableSet_aug_of_null hs h0

lemma filtration_le_of_neg {j : ℝ} (hj : j < 0) (t : ℝ) : S.filtration j ≤ S.filtration t := by
  rw [S.filtration_apply, S.filtration_apply]
  refine aug_mono (sup_le_sup_left ?_ _)
  exact iSup_le fun k => iSup₂_le fun s hs =>
    absurd (hs.1.trans (hs.2.trans (min_le_left _ _))) (not_le.2 hj)

lemma pathSigma_le_of_le {t : ℝ} (ht : T ≤ t) (j : ℝ) : S.pathSigma j ≤ S.pathSigma t :=
  iSup_le fun k => iSup₂_le fun s hs => le_iSup_of_le k (le_iSup₂_of_le
    (f := fun s (_ : s ∈ Set.Icc 0 (min t T)) => MeasurableSpace.comap (S.W k s) inferInstance)
    s ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (le_min ht le_rfl))⟩ le_rfl)

/-- The filtration of a finite-horizon setting with `T > 0` is right-continuous. -/
theorem isRightContinuous_filtration (hT : 0 < T) : S.filtration.IsRightContinuous := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  refine ⟨fun t A hA => ?_⟩
  rw [Filtration.rightCont_eq] at hA
  have hA' : ∀ j > t, MeasurableSet[S.filtration j] A := fun j hj =>
    MeasurableSpace.measurableSet_iInf.1 (MeasurableSpace.measurableSet_iInf.1 hA j) hj
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact S.filtration_le_of_neg (j := t / 2) (by linarith) t _ (hA' _ (by linarith))
  rcases lt_or_ge t T with htT | htT
  · haveI := (S.extend hT.le B).isRightContinuous_filtration
    have hE : MeasurableSet[(S.extend hT.le B).filtration t] (Prod.fst ⁻¹' A) := by
      refine Filtration.IsRightContinuous.measurableSet ?_
      rw [Filtration.rightCont_eq]
      refine MeasurableSpace.measurableSet_iInf.2 fun j =>
        MeasurableSpace.measurableSet_iInf.2 fun hj => ?_
      have hj' : min j T ∈ Set.Icc 0 T := ⟨le_min (ht0.trans hj.le) hT.le, min_le_right _ _⟩
      have h1 := S.comap_filtration_le_extend hT.le B hj' _ ⟨A, hA' _ (lt_min hj htT), rfl⟩
      exact (S.extend hT.le B).filtration.mono (min_le_left _ _) _ h1
    rw [S.extend_filtration_eq hT.le B ⟨ht0, htT.le⟩] at hE
    obtain ⟨C, hC, hAC⟩ := exists_preimage_of_measurableSet_aug hE
    have hm : MeasurableSet A := S.filtration.le (t + 1) _ (hA' _ (by linarith))
    rw [S.filtration_apply]
    refine ⟨hm, C, hC, ?_⟩
    have h2 := measure_symmDiff_eq_zero_iff.2 hAC
    rwa [← Set.preimage_symmDiff, measure_preimage_fst] at h2
  · have h := hA' (t + 1) (by linarith)
    rw [S.filtration_apply] at h ⊢
    exact aug_mono (sup_le_sup_left (S.pathSigma_le_of_le htT (t + 1)) _) _ h

/-- The Itô integral on `[0, T]` of an `ℳ²` integrand is unique up to a null set. -/
theorem isMatItoIntegralAt_unique (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {J₁ J₂ : Ω → Vec k}
    (h₁ : IsMatItoIntegralAt P S.filtration T S.W H t J₁)
    (h₂ : IsMatItoIntegralAt P S.filtration T S.W H t J₂) : J₁ =ᵐ[P] J₂ := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  obtain ⟨V, hV, hVH⟩ := hH.exists_isItoIntegrand_ae_eq
  have e₁ := S.itoIntegral_extend hT B hV (S.isItoIntegrand_extend hT.le B hV) (fun _ _ => rfl)
    ht (isMatItoIntegralAt_congr ht hVH h₁)
  have e₂ := S.itoIntegral_extend hT B hV (S.isItoIntegrand_extend hT.le B hV) (fun _ _ => rfl)
    ht (isMatItoIntegralAt_congr ht hVH h₂)
  exact (ae_eq_comp_fst_iff (P' := P')).1 (e₁.trans e₂.symm)

/-- The Itô integral on `[0, T]` of an `ℳ²` integrand is square integrable. -/
theorem memLp_of_isMatItoIntegralAt (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {J : Ω → Vec k}
    (hJ : IsMatItoIntegralAt P S.filtration T S.W H t J) : MemLp J 2 P := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  obtain ⟨V, hV, hVH⟩ := hH.exists_isItoIntegrand_ae_eq
  have e := S.itoIntegral_extend hT B hV (S.isItoIntegrand_extend hT.le B hV) (fun _ _ => rfl)
    ht (isMatItoIntegralAt_congr ht hVH hJ)
  have h2 := ((S.extend hT.le B).memLp_itoIntegral (S.isItoIntegrand_extend hT.le B hV) ht).ae_eq
    e.symm
  exact (memLp_comp_fst_iff (aestronglyMeasurable_of_isMatItoIntegralAt hJ)).1 h2

/-- The Itô integral at time `0` of an `ℳ²` integrand vanishes almost surely. -/
theorem ae_eq_zero_of_isMatItoIntegralAt_zero (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {J : Ω → Vec k}
    (hJ : IsMatItoIntegralAt P S.filtration T S.W H 0 J) : J =ᵐ[P] 0 := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  obtain ⟨V, hV, hVH⟩ := hH.exists_isItoIntegrand_ae_eq
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have e := S.itoIntegral_extend hT B hV (S.isItoIntegrand_extend hT.le B hV) (fun _ _ => rfl)
    h0 (isMatItoIntegralAt_congr h0 hVH hJ)
  have hz := ItoStep.itoIntegral_zero_ae (S.extend hT.le B) (S.isItoIntegrand_extend hT.le B hV)
  refine (ae_eq_comp_fst_iff (P' := P') (g := (0 : Ω → Vec k))).1 ?_
  filter_upwards [e, hz] with p hp hq
  rw [hp, hq]
  rfl

/-- For a family of Itô integrals `J_t` on `[0, T]` of an `ℳ²` integrand, each row of `J_t` is
almost surely the conditional expectation given `S.filtration t` of that row of `J_T`. -/
theorem ae_eq_condExp_of_isMatItoIntegralAt (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {J : ℝ → Ω → Vec k}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)) (a : Fin k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (fun ω => J t ω a) =ᵐ[P] P[fun ω => J T ω a | S.filtration t] := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  obtain ⟨V, hV, hVH⟩ := hH.exists_isItoIntegrand_ae_eq
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have eT := S.itoIntegral_extend hT B hV (S.isItoIntegrand_extend hT.le B hV) (fun _ _ => rfl)
    hTI (isMatItoIntegralAt_congr hTI hVH (hJ T hTI))
  have et := S.itoIntegral_extend hT B hV (S.isItoIntegrand_extend hT.le B hV) (fun _ _ => rfl)
    ht (isMatItoIntegralAt_congr ht hVH (hJ t ht))
  have hcT : AEStronglyMeasurable (fun ω => J T ω a) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) a).comp_aestronglyMeasurable
      (aestronglyMeasurable_of_isMatItoIntegralAt (hJ T hTI))
  have h1 := S.condExp_extend hT.le B ht hcT
  have h2 : (P.prod P')[fun p => J T p.1 a | (S.extend hT.le B).filtration t]
      =ᵐ[P.prod P'] (P.prod P')[fun p => (S.extend hT.le B).itoIntegral
        (S.isItoIntegrand_extend hT.le B hV) T p a | (S.extend hT.le B).filtration t] :=
    condExp_congr_ae (eT.mono fun p hp => by simp only [hp])
  have h3 := (S.extend hT.le B).condExp_itoIntegral_apply (S.isItoIntegrand_extend hT.le B hV)
    a ht
  refine (ae_eq_comp_fst_iff (P' := P')).1 ?_
  filter_upwards [et, h1, h2, h3] with p q1 q2 q3 q4
  rw [q1, ← q4, ← q3]
  exact q2

/-- The Itô integral `t ↦ J_t` on `[0, T]` of an `ℳ²` integrand has a version that is adapted on
`[0, T]` and right-continuous at every time `t ≥ 0`, along every path. -/
theorem exists_rightCont_of_isMatItoIntegralAt (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {J : ℝ → Ω → Vec k}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)) :
    ∃ R : ℝ → Ω → Vec k, (∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (R t)) ∧
      (∀ ω, ∀ t, 0 ≤ t → Tendsto (fun s => R s ω) (𝓝[>] t) (𝓝 (R t ω))) ∧
      ∀ t ∈ Set.Icc 0 T, R t =ᵐ[P] J t := by
  haveI := S.isRightContinuous_filtration hT
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  set ξ : Fin k → Ω → ℝ := fun a ω => J T ω a with hξdef
  have hJ2 := S.memLp_of_isMatItoIntegralAt hT hH hTI (hJ T hTI)
  have hξ : ∀ a, MemLp (ξ a) 2 P := fun a =>
    hJ2.of_le ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) a).comp_aestronglyMeasurable
      hJ2.1) (Eventually.of_forall fun ω => PiLp.norm_apply_le (J T ω) a)
  set R : Fin k → ℝ → Ω → ℝ := fun a t ω =>
    LevyStochCalc.Probability.condExpModif P S.filtration (ξ a) (Real.toNNReal t) ω with hRdef
  have hRad : ∀ a, ∀ t, 0 ≤ t → Measurable[S.filtration t] (R a t) := by
    intro a t ht
    have h := LevyStochCalc.Probability.adapted_condExpModif (μ := P) (ℱ := S.filtration)
      (ξ := ξ a) (Real.toNNReal t)
    rw [LevyStochCalc.Probability.restrictNNReal_apply, Real.coe_toNNReal t ht] at h
    exact h
  have hRae : ∀ a, ∀ t ∈ Set.Icc 0 T, R a t =ᵐ[P] fun ω => J t ω a := by
    intro a t ht
    have h := LevyStochCalc.Probability.condExpModif_ae_eq (μ := P) (ℱ := S.filtration)
      (hξ a) (Real.toNNReal t)
    rw [Real.coe_toNNReal t ht.1] at h
    exact h.trans (S.ae_eq_condExp_of_isMatItoIntegralAt hT hH hJ a ht).symm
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
    exact hω a

end BrownianSettingOn

end Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}

/-- A solution of the MV-FBSDE (1.1) on `[0, T]` in the paper's class, in the finite-horizon
setting `S`: `X, Y, Z ∈ ℳ²`, the evaluated diffusion `σ(·, Θ, ℙ_Θ)` lies in `ℳ²`,
`b(·, Θ, ℙ_Θ)` and `f(·, Θ, ℙ_Θ)` are almost surely integrable on `[0, T]`, and for every
`t ∈ [0, T]`, almost surely,
`X_t = ξ₀ + ∫_0^t b(s, Θ_s, ℙ_{Θ_s}) ds + ∫_0^t σ(s, Θ_s, ℙ_{Θ_s}) dW_s` and
`Y_t = g(X_T, ℙ_{X_T}) + ∫_t^T f(s, Θ_s, ℙ_{Θ_s}) ds - (∫_0^T Z_s dW_s - ∫_0^t Z_s dW_s)`, the
Itô integrals being those of `IsMatItoIntegralAt`. -/
structure SolvesMVFBSDEOnM2 {T : ℝ} (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    Prop where
  X_mem : InM2 P S.filtration T X
  Y_mem : InM2 P S.filtration T Y
  Z_mem : InM2 P S.filtration T Z
  σ_mem : InM2 P S.filtration T fun s ω =>
    gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))
  b_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  f_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  forward : ∀ t ∈ Set.Icc 0 T, ∃ J : Ω → Vec n,
    IsMatItoIntegralAt P S.filtration T S.W
      (fun s ω => gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) t J ∧
    X t =ᵐ[P] fun ω => ξ₀ ω
      + (∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
      + J ω
  backward : ∀ t ∈ Set.Icc 0 T, ∃ JT Jt : Ω → Vec m,
    IsMatItoIntegralAt P S.filtration T S.W Z T JT ∧
    IsMatItoIntegralAt P S.filtration T S.W Z t Jt ∧
    Y t =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T))
      + (∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
      - (JT ω - Jt ω)

/-- Every solution of `SolvesMVFBSDEOn` is a solution in the paper's class. -/
theorem SolvesMVFBSDEOn.solvesMVFBSDEOnM2 {T : ℝ} {S : Bridges.BrownianSettingOn P T d}
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (h : SolvesMVFBSDEOn S ξ₀ gen X Y Z) :
    SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z :=
  ⟨h.X_mem, h.Y_mem, h.Z_mem.inM2, h.σ_mem.inM2, h.b_integrable, h.f_integrable, h.forward,
    h.backward⟩

open MVFBSDE.ItoStep MVFBSDE.PathReg

section Transfer

variable [IsProbabilityMeasure P] {T : ℝ} {S : Bridges.BrownianSettingOn P T d}
  {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
  {Z : ℝ → Ω → Mat m d}

/-- Under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) on `[0, T]` in the paper's class,
`𝔼 ∫_0^T |b(s, Θ_s, ℙ_{Θ_s})|² ds` and `𝔼 ∫_0^T |f(s, Θ_s, ℙ_{Θ_s})|² ds` are finite. -/
lemma SolvesMVFBSDEOnM2.lintegral_drift_driver_lt_top (hT : 0 < T)
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z) :
    (∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P < ∞) ∧
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.f ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  set 𝓕 := S.filtration with h𝓕
  have hL : 0 ≤ L := hH.lipschitz.nonneg
  obtain ⟨Z₁, hZ₁, hZ₁ae'⟩ := h.Z_mem.exists_isItoIntegrand_ae_eq
  have hZ₁ae : AeEqOn P T Z₁ Z := hZ₁ae'
  have hgb : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) := by
    filter_upwards [hρ.ae, hH.lipschitz.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).1, fun t ht => (hl.1 t ht).1⟩
  have hgf : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) := by
    filter_upwards [hρ.ae, hH.lipschitz.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.2, fun t ht => (hl.1 t ht).2.2⟩
  obtain ⟨rb, hrb, βb, hβbm, hβbi, hbb⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgb
    (fun t ht => (hH.integrable.coeff.b t ht).1.mono (𝓕.le t))
    (fun t ht => (hH.integrable.coeff.b t ht).2)
  obtain ⟨rf, hrf, βf, hβfm, hβfi, hbf⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgf
    (fun t ht => (hH.integrable.coeff.f t ht).1.mono (𝓕.le t))
    (fun t ht => (hH.integrable.coeff.f t ht).2)
  have hΘn := (lintegral_tripleExt_lt_top h.X_mem h.Y_mem hZ₁).ne
  have hb1 := lintegral_coeff_sq_le hbb hβbm h.X_mem h.Y_mem hZ₁ le_rfl le_rfl
  have hf1 := lintegral_coeff_sq_le hbf hβfm h.X_mem h.Y_mem hZ₁ le_rfl le_rfl
  have hbe := hZ₁ae.coeff (X := X) (Y := Y) gen.b h.Z_mem.measurable hZ₁.measurable
  have hfe := hZ₁ae.coeff (X := X) (Y := Y) gen.f h.Z_mem.measurable hZ₁.measurable
  have hcongr : ∀ {F : Type _} [NormedAddCommGroup F] {U V : ℝ → Ω → F}, AeEqOn P T U V →
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P := fun hUV =>
    lintegral_congr_ae (hUV.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
      simp only [hs]))
  have hrb' := hrb.ne
  have hrf' := hrf.ne
  have hβbi' := hβbi.ne
  have hβfi' := hβfi.ne
  refine ⟨?_, ?_⟩
  · rw [hcongr hbe]
    refine hb1.trans_lt (lt_top_iff_ne_top.2 ?_)
    finiteness
  · rw [hcongr hfe]
    refine hf1.trans_lt (lt_top_iff_ne_top.2 ?_)
    finiteness

/-- Under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) on `[0, T]` in the paper's class,
`X_t` and `Y_t` are square integrable at every `t ∈ [0, T]`. -/
lemma SolvesMVFBSDEOnM2.memLp_X_Y (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z) :
    (∀ t ∈ Set.Icc 0 T, MemLp (X t) 2 P) ∧ ∀ t ∈ Set.Icc 0 T, MemLp (Y t) 2 P := by
  set 𝓕 := S.filtration with h𝓕
  obtain ⟨hbint, hfint⟩ := h.lintegral_drift_driver_lt_top hT hH hρ
  have hξ : MemLp ξ₀ 2 P := hH.integrable.init.2
  have hξm : AEStronglyMeasurable ξ₀ P := hξ.1
  have hX2 : ∀ t ∈ Set.Icc 0 T, MemLp (X t) 2 P := by
    intro t ht
    obtain ⟨J, hJ, hXJ⟩ := h.forward t ht
    set D : Ω → Vec n := fun ω => ∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s)) with hDdef
    have hI2 := S.memLp_of_isMatItoIntegralAt hT h.σ_mem ht hJ
    have hDae : D =ᵐ[P] fun ω => X t ω - ξ₀ ω - J ω := by
      filter_upwards [hXJ] with ω hω
      rw [hω]
      simp only [hDdef]
      abel
    have hDm : AEStronglyMeasurable D P :=
      ((((h.X_mem.adapted t ht).mono (𝓕.le t)).aestronglyMeasurable.sub hξm).sub
        hI2.1).congr hDae.symm
    have hDsq : meanSq P D < ∞ := by
      refine (meanSq_setIntegral_le (a := 0) (b := t) h.b_integrable le_rfl ht.2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
        (Set.Icc_subset_Icc le_rfl ht.2)) hbint
    have hD2 : MemLp D 2 P := memLp_of_meanSq_lt_top hDm hDsq
    refine ((hξ.add hD2).add hI2).ae_eq ?_
    filter_upwards [hXJ] with ω hω
    rw [hω]
    rfl
  refine ⟨hX2, fun t ht => ?_⟩
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  obtain ⟨JT, Jt, hJT, hJt, hYJ⟩ := h.backward t ht
  have hXT := hX2 T hTI
  have hν : law P (X T) ∈ P2 (Vec n) := law_mem_P2 hXT
  set w : ℝ := (wasserstein2 (law P (X T)) (Measure.dirac 0)).toReal with hw
  set gT : Ω → Vec m := fun ω => gen.g ω (X T ω) (law P (X T)) with hgTdef
  have hgTm : AEStronglyMeasurable gT P := by
    have h1 := hH.measurable.g _ hν
    exact (h1.comp (measurable_id.prodMk
      ((h.X_mem.adapted T hTI).mono (𝓕.le T)).measurable)).aestronglyMeasurable
  have hg0 : MemLp (fun ω => gen.g ω 0 (Measure.dirac 0)) 2 P := hH.integrable.coeff.g.2
  have hgT2 : MemLp gT 2 P := by
    refine (hg0.norm.add ((hXT.norm.add (memLp_const w)).const_mul L)).of_le hgTm ?_
    filter_upwards [hH.lipschitz.ae] with ω hω
    have hlip := hω.2 (X T ω) 0 (law P (X T)) hν (Measure.dirac 0) dirac_zero_mem_P2
    have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
    have hL : 0 ≤ L := hH.lipschitz.nonneg
    have hpos : 0 ≤ ‖gen.g ω 0 (Measure.dirac 0)‖ + L * (‖X T ω‖ + w) := by positivity
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hpos]
    calc ‖gT ω‖ = ‖(gT ω - gen.g ω 0 (Measure.dirac 0)) + gen.g ω 0 (Measure.dirac 0)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖gT ω - gen.g ω 0 (Measure.dirac 0)‖ + ‖gen.g ω 0 (Measure.dirac 0)‖ :=
          norm_add_le _ _
      _ ≤ L * (‖X T ω - 0‖ + w) + ‖gen.g ω 0 (Measure.dirac 0)‖ := by gcongr
      _ = ‖gen.g ω 0 (Measure.dirac 0)‖ + L * (‖X T ω‖ + w) := by rw [sub_zero]; ring
  set F : Ω → Vec m := fun ω => ∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω)
    (law P (tripleProcess X Y Z s)) with hFdef
  have hIT := S.memLp_of_isMatItoIntegralAt hT h.Z_mem hTI hJT
  have hIt := S.memLp_of_isMatItoIntegralAt hT h.Z_mem ht hJt
  have hFae : F =ᵐ[P] fun ω => Y t ω - gT ω + (JT ω - Jt ω) := by
    filter_upwards [hYJ] with ω hω
    rw [hω]
    simp only [hFdef, hgTdef]
    abel
  have hFm : AEStronglyMeasurable F P :=
    ((((h.Y_mem.adapted t ht).mono (𝓕.le t)).aestronglyMeasurable.sub hgTm).add
      (hIT.1.sub hIt.1)).congr hFae.symm
  have hFsq : meanSq P F < ∞ := by
    refine (meanSq_setIntegral_le (a := t) (b := T) h.f_integrable ht.1 le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc ht.1 le_rfl)) hfint
  have hF2 : MemLp F 2 P := memLp_of_meanSq_lt_top hFm hFsq
  refine ((hgT2.add hF2).sub (hIT.sub hIt)).ae_eq ?_
  filter_upwards [hYJ] with ω hω
  rw [hω]
  rfl

/-- For a solution `(X, Y, Z)` of (1.1) on `[0, T]` in the paper's class, the forward process `X`
has a modification on `[0, T]` that is adapted on `[0, T]` and right-continuous at every time
`t ≥ 0`, along every path. -/
theorem SolvesMVFBSDEOnM2.exists_rightCont_X (hT : 0 < T)
    (h : SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z) :
    ∃ X' : ℝ → Ω → Vec n, (∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (X' t)) ∧
      (∀ ω, ∀ t, 0 ≤ t → Tendsto (fun s => X' s ω) (𝓝[>] t) (𝓝 (X' t ω))) ∧
      ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t := by
  have hT0 := hT.le
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  choose! J hJ hXJ using h.forward
  obtain ⟨Jr, hJad, hJrc, hJae⟩ := S.exists_rightCont_of_isMatItoIntegralAt hT h.σ_mem hJ
  have hJ0 := S.ae_eq_zero_of_isMatItoIntegralAt_zero hT h.σ_mem (hJ 0 h0)
  set φ : Ω → ℝ → Vec n := fun ω s =>
    gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)) with hφdef
  set U : ℝ → Ω → Vec n := fun t ω => X t ω - X 0 ω - Jr t ω with hUdef
  set V : ℝ → Ω → Vec n := fun t ω => ∫ s in (0 : ℝ)..t, φ ω s with hVdef
  have hU : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (U t) := fun t ht =>
    ((h.X_mem.adapted t ht).sub ((h.X_mem.adapted 0 h0).mono (S.filtration.mono ht.1))).sub
      (hJad t ht)
  have hV : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Set.Icc 0 T) := by
    filter_upwards [h.b_integrable] with ω hω
    exact continuousOn_primitive hT0 hω
  have hUV : ∀ t ∈ Set.Icc 0 T, U t =ᵐ[P] V t := by
    intro t ht
    filter_upwards [hXJ t ht, hXJ 0 h0, hJae t ht, hJ0] with ω h1 h2 h3 h4
    have hz : ∫ s in Set.Icc (0 : ℝ) 0, φ ω s = 0 := by
      rw [setIntegral_Icc_eq_intervalIntegral le_rfl, intervalIntegral.integral_same]
    simp only [hUdef, hVdef]
    rw [h1, h2, h3, ← setIntegral_Icc_eq_intervalIntegral ht.1, h4]
    simp only [hφdef] at hz ⊢
    rw [hz]
    simp only [Pi.zero_apply]
    abel
  obtain ⟨U', hU'ad, hU'c, hU'ae⟩ :=
    exists_continuous_modification (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0)
      hT0 hU hV hUV
  refine ⟨fun t ω => X 0 ω + U' t ω + Jr t ω, fun t ht => ?_, fun ω t ht => ?_, fun t ht => ?_⟩
  · exact (((h.X_mem.adapted 0 h0).mono (S.filtration.mono ht.1)).add (hU'ad t ht)).add
      (hJad t ht)
  · exact (tendsto_const_nhds.add
      (((hU'c ω).tendsto t).mono_left nhdsWithin_le_nhds)).add (hJrc ω t ht)
  · filter_upwards [hU'ae t ht] with ω hω
    simp only [hω, hUdef]
    abel

/-- For a solution `(X, Y, Z)` of (1.1) on `[0, T]` in the paper's class, the backward process
`Y` has a modification on `[0, T]` that is adapted on `[0, T]` and right-continuous at every time
`t ≥ 0`, along every path. -/
theorem SolvesMVFBSDEOnM2.exists_rightCont_Y (hT : 0 < T)
    (h : SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z) :
    ∃ Y' : ℝ → Ω → Vec m, (∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (Y' t)) ∧
      (∀ ω, ∀ t, 0 ≤ t → Tendsto (fun s => Y' s ω) (𝓝[>] t) (𝓝 (Y' t ω))) ∧
      ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t := by
  have hT0 := hT.le
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  have hTI : T ∈ Set.Icc 0 T := ⟨hT0, le_rfl⟩
  choose! JT Jt hJT hJt hYJ using h.backward
  obtain ⟨Jr, hJad, hJrc, hJae⟩ := S.exists_rightCont_of_isMatItoIntegralAt hT h.Z_mem hJt
  have hJ0 := S.ae_eq_zero_of_isMatItoIntegralAt_zero hT h.Z_mem (hJt 0 h0)
  have hu : ∀ t ∈ Set.Icc 0 T, JT t =ᵐ[P] Jt T := fun t ht =>
    S.isMatItoIntegralAt_unique hT h.Z_mem hTI (hJT t ht) (hJt T hTI)
  set φ : Ω → ℝ → Vec m := fun ω s =>
    gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)) with hφdef
  set U : ℝ → Ω → Vec m := fun t ω => Y t ω - Y 0 ω - Jr t ω with hUdef
  set V : ℝ → Ω → Vec m := fun t ω => -∫ s in (0 : ℝ)..t, φ ω s with hVdef
  have hU : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[S.filtration t] (U t) := fun t ht =>
    ((h.Y_mem.adapted t ht).sub ((h.Y_mem.adapted 0 h0).mono (S.filtration.mono ht.1))).sub
      (hJad t ht)
  have hV : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Set.Icc 0 T) := by
    filter_upwards [h.f_integrable] with ω hω
    exact (continuousOn_primitive hT0 hω).neg
  have hUV : ∀ t ∈ Set.Icc 0 T, U t =ᵐ[P] V t := by
    intro t ht
    filter_upwards [hYJ t ht, hYJ 0 h0, hJae t ht, hJ0, hu t ht, hu 0 h0, h.f_integrable]
      with ω h1 h2 h3 h4 h5 h6 h7
    have hsub := setIntegral_Icc_sub_eq h7 ht
    simp only [hUdef, hVdef]
    rw [h1, h2, h3, h5, h6, h4, ← hsub]
    simp only [Pi.zero_apply]
    abel
  obtain ⟨U', hU'ad, hU'c, hU'ae⟩ :=
    exists_continuous_modification (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0)
      hT0 hU hV hUV
  refine ⟨fun t ω => Y 0 ω + U' t ω + Jr t ω, fun t ht => ?_, fun ω t ht => ?_, fun t ht => ?_⟩
  · exact (((h.Y_mem.adapted 0 h0).mono (S.filtration.mono ht.1)).add (hU'ad t ht)).add
      (hJad t ht)
  · exact (tendsto_const_nhds.add
      (((hU'c ω).tendsto t).mono_left nhdsWithin_le_nhds)).add (hJrc ω t ht)
  · filter_upwards [hU'ae t ht] with ω hω
    simp only [hω, hUdef]
    abel

/-- A solution `(X, Y, Z)` of (1.1) on `[0, T]` in the paper's class, under (H.1), (H.2) and
`Generator.IsMeasurableLawσ`, has modifications `X'` of `X` and `Y'` of `Y` on `[0, T]` and a
version `Z'` of `Z` (equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`) such that
`(X', Y', Z')` solves `SolvesMVFBSDEOn`. -/
theorem SolvesMVFBSDEOnM2.exists_modification_solvesMVFBSDEOn_of_isMeasurableLawσ
    (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hgen : gen.IsMeasurableLawσ S.filtration T)
    (h : SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      (∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      AeEqOn P T Z' Z ∧ SolvesMVFBSDEOn S ξ₀ gen X' Y' Z' := by
  have hT0 := hT.le
  obtain ⟨hX2, hY2⟩ := h.memLp_X_Y hT hH hρ
  obtain ⟨X', hX'ad, hX'rc, hX'ae⟩ := h.exists_rightCont_X hT
  obtain ⟨Y', hY'ad, hY'rc, hY'ae⟩ := h.exists_rightCont_Y hT
  obtain ⟨Z₁, hZ₁, hZ₁ae'⟩ := h.Z_mem.exists_isItoIntegrand_ae_eq
  have hZ₁ae : AeEqOn P T Z₁ Z := hZ₁ae'
  -- `Z₁` set to zero at the times where it is not square integrable
  set Gs : Set ℝ := {s | ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P < ∞} with hGsdef
  have hmeasG : Measurable fun s => ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P :=
    (hZ₁.measurable.enorm.pow_const 2).lintegral_prod_left'
  have hGs : MeasurableSet Gs := measurableSet_lt hmeasG measurable_const
  have hGae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), s ∈ Gs := by
    have hint := lintegral_meanSq_lt_top' (P := P) hZ₁.measurable hZ₁.sq_integrable
    have heq : ∀ s ∈ Set.Icc 0 T, meanSq P (Z₁ s) = ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P := by
      intro s hs; simp [meanSq, extendByZero, Set.indicator_of_mem hs]
    have hint' : ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P < ∞ := by
      rwa [← setLIntegral_congr_fun measurableSet_Icc heq]
    filter_upwards [ae_lt_top hmeasG hint'.ne] with s hs using hs
  set Z' : ℝ → Ω → Mat m d := fun s ω => Gs.indicator (fun s => Z₁ s ω) s with hZ'def
  have hZ' : IsItoIntegrand P S.filtration T Z' := by
    refine ⟨?_, fun t ht => ?_, ?_⟩
    · have heq : (fun p : Ω × ℝ => extendByZero T Z' p.2 p.1) =
          (Prod.snd ⁻¹' Gs).indicator fun p : Ω × ℝ => extendByZero T Z₁ p.2 p.1 := by
        funext p
        by_cases h1 : p.2 ∈ Set.Icc 0 T <;> by_cases h2 : p.2 ∈ Gs <;>
          simp [extendByZero, hZ'def, h1, h2]
      rw [heq]
      exact hZ₁.measurable.indicator (measurable_snd hGs)
    · have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => Z' s p.1) p.2) =
          (Prod.snd ⁻¹' Gs).indicator
            fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => Z₁ s p.1) p.2 := by
        funext p
        by_cases h1 : p.2 ∈ Set.Icc 0 t <;> by_cases h2 : p.2 ∈ Gs <;>
          simp [hZ'def, h1, h2]
      rw [heq]
      letI : MeasurableSpace Ω := S.filtration t
      exact (hZ₁.progressive t ht).indicator (measurable_snd hGs)
    · refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => ?_) hZ₁.sq_integrable
      by_cases h2 : s ∈ Gs
      · simp [hZ'def, h2]
      · simp [hZ'def, h2]
  have hZae : AeEqOn P T Z' Z := by
    filter_upwards [hZ₁ae] with ω hω
    filter_upwards [hω, hGae] with s h1 h2
    simp only [hZ'def, Set.indicator_of_mem h2, h1]
  have hZ'2 : ∀ s ∈ Set.Icc 0 T, MemLp (Z' s) 2 P := by
    intro s hs
    by_cases h2 : s ∈ Gs
    · have heq : Z' s = fun ω => extendByZero T Z₁ s ω := by
        funext ω; simp [hZ'def, extendByZero, Set.indicator_of_mem h2, Set.indicator_of_mem hs]
      rw [heq]
      exact memLp_of_meanSq_lt_top
        (hZ₁.measurable.comp measurable_prodMk_right).aestronglyMeasurable h2
    · have heq : Z' s = fun _ => 0 := by
        funext ω; simp [hZ'def, Set.indicator_of_notMem h2]
      rw [heq]
      exact memLp_const 0
  -- the modified triple
  have hXp : ProgressiveOn S.filtration T X' :=
    progressiveOn_of_rightContinuous hX'ad fun ω t ht => hX'rc ω t ht.1
  have hYp : ProgressiveOn S.filtration T Y' :=
    progressiveOn_of_rightContinuous hY'ad fun ω t ht => hY'rc ω t ht.1
  have hXm := hXp.measurable_extendByZero hT0
  have hYm := hYp.measurable_extendByZero hT0
  have hXe : AeEqOn P T X' X := aeEqOn_of_forall_ae_eq hXm h.X_mem.measurable hX'ae
  have hYe : AeEqOn P T Y' Y := aeEqOn_of_forall_ae_eq hYm h.Y_mem.measurable hY'ae
  have hP2 : ∀ s ∈ Set.Icc 0 T, law P (tripleProcess X' Y' Z' s) ∈ P2 (Triple n m d) :=
    fun s hs => law_mem_P2 (memLp_tripleMk ((hX2 s hs).ae_eq (hX'ae s hs).symm)
      ((hY2 s hs).ae_eq (hY'ae s hs).symm) (hZ'2 s hs))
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
  have hσ' := isItoIntegrand_σ_of_isMeasurableLawσ
    (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hgen hρ hXp hYp
    hZ'.progressive hP2 hsqσ
  have hXT : X' T =ᵐ[P] X T := hX'ae T ⟨hT0, le_rfl⟩
  have hlawT : law P (X' T) = law P (X T) := Measure.map_congr hXT
  have hTI : T ∈ Set.Icc 0 T := ⟨hT0, le_rfl⟩
  refine ⟨X', Y', Z', hX'ae, hY'ae, hZae, ⟨⟨hX'ad, hXm, hsqX⟩, ⟨hY'ad, hYm, hsqY⟩, hZ', hσ',
    ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · filter_upwards [h.b_integrable, hb] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [h.f_integrable, hf] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · obtain ⟨J, hJ, hXJ⟩ := h.forward t ht
    refine ⟨J, isMatItoIntegralAt_congr ht hσ hJ, ?_⟩
    filter_upwards [hX'ae t ht, hXJ, hb] with ω h0 h1 h3
    rw [h0, h1, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc le_rfl ht.2) h3)]
  · obtain ⟨JT, Jt, hJT, hJt, hYJ⟩ := h.backward t ht
    refine ⟨JT, Jt, isMatItoIntegralAt_congr hTI hZae hJT, isMatItoIntegralAt_congr ht hZae hJt,
      ?_⟩
    filter_upwards [hY'ae t ht, hYJ, hf, hXT] with ω h0 h1 h4 h5
    rw [h0, h1, hlawT, h5, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc ht.1 le_rfl) h4)]

/-- A solution `(X, Y, Z)` of (1.1) on `[0, T]` in the paper's class, under (H.1), (H.2),
`Generator.IsAdapted` and the paper's printed measurability of the diffusion
(`Generator.IsJointlyMeasurableLawσW2`), has modifications `X'` of `X` and `Y'` of `Y` on
`[0, T]` and a version `Z'` of `Z` (equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`) such
that `(X', Y', Z')` solves `SolvesMVFBSDEOn`. -/
theorem SolvesMVFBSDEOnM2.exists_modification_solvesMVFBSDEOn_of_isAdapted_w2
    (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hAd : gen.IsAdapted S.filtration T)
    (hjoint : gen.IsJointlyMeasurableLawσW2 T) (h : SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      (∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      AeEqOn P T Z' Z ∧ SolvesMVFBSDEOn S ξ₀ gen X' Y' Z' :=
  h.exists_modification_solvesMVFBSDEOn_of_isMeasurableLawσ hT hH hρ
    (Generator.isMeasurableLawσ_of_isAdapted_w2
      (fun _ hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hjoint hAd hH.lipschitz)

/-- A solution `(X, Y, Z)` of (1.1) on `[0, T]` in the paper's class, under (H.1), (H.2),
`Generator.IsAdapted` and `Generator.IsJointlyMeasurableLawσW2`, has modifications `X'`, `Y'` of
`X`, `Y` and a version `Z'` of `Z` such that `(X', Y', Z')` solves `SolvesMVFBSDEOn`, with
`Y'_0 = Y_0` almost surely and the same `ERR_π`, `ERR`, `R_π` and `Z̄_i`. -/
theorem SolvesMVFBSDEOnM2.exists_solvesMVFBSDEOn_invariant_w2 (hT : 0 < T)
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hAd : gen.IsAdapted S.filtration T)
    (hjoint : gen.IsJointlyMeasurableLawσW2 T) (h : SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOn S ξ₀ gen X' Y' Z' ∧ Y' 0 =ᵐ[P] Y 0 ∧
      (∀ N : ℕ, 1 ≤ N → ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
        (Zh : Fin N → Ω → Mat m d),
        errGrid P S.filtration T N X' Y' Z' Xh Yh Zh = errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
      (∀ (N : ℕ) (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
        (Zh : Fin N → Ω → Mat m d),
        errCont P T N X' Y' Z' Xh Yh Zh = errCont P T N X Y Z Xh Yh Zh) ∧
      (∀ N : ℕ, pathRegularity P S.filtration T N X' Y' Z'
        = pathRegularity P S.filtration T N X Y Z) ∧
      (∀ (N : ℕ) (i : Fin N), zBar P S.filtration T N Z' i =ᵐ[P] zBar P S.filtration T N Z i) := by
  obtain ⟨X', Y', Z', hX, hY, hZ, hs⟩ :=
    h.exists_modification_solvesMVFBSDEOn_of_isAdapted_w2 hT hH hρ hAd hjoint
  refine ⟨X', Y', Z', hs, hY 0 ⟨le_rfl, hT.le⟩, fun N hN Xh Yh Zh => ?_,
    fun N Xh Yh Zh => ?_, fun N => ?_, fun N i => zBar_congr_ae _ hT.le hZ i⟩
  · rw [errGrid_congr_modification _ hT.le hN hX hY, errGrid_congr _ hT.le hZ]
  · rw [errCont_congr_modification hT.le hX hY, errCont_congr hT.le hZ]
  · rw [pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ]

end Transfer

end MVFBSDE
