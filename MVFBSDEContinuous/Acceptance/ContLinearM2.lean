/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContStepVersion

/-!
# Operations on `ℳ²` on a finite-horizon setting

* `inM2_of_memLp_prod`: an adapted, jointly measurable process square integrable for `P ⊗ dt` on
  `[0, T]` lies in `ℳ²`.
* `InM2.add'`, `InM2.clm`: sums and continuous linear images of processes in `ℳ²`.
* `inM2_const_time`: a random variable in `L²(𝓕_0)`, constant in time, lies in `ℳ²`.
* `stronglyMeasurable_setIntegral_of_inM2`: for `U ∈ ℳ²` the time integral `∫_0^t U ds` is
  `𝓕_t`-measurable, the filtration containing the null sets.
* `inM2_setIntegral`: the running integral `t ↦ ∫_0^t U ds` of `U ∈ ℳ²` lies in `ℳ²`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {d : ℕ} {𝓕 : Filtration ℝ m0}
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- An adapted, jointly measurable process, square integrable for `P ⊗ dt` on `[0, T]`, lies in
`ℳ²`. -/
lemma inM2_of_memLp_prod {U : ℝ → Ω → E} (had : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (U t))
    (hm : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1)
    (h : MemLp (fun p : Ω × ℝ => U p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))) :
    InM2 P 𝓕 T U := by
  refine ⟨had, hm, ?_⟩
  have e := lintegral_prod (fun p : Ω × ℝ => ‖U p.2 p.1‖ₑ ^ 2) (h.1.enorm.pow_const 2)
  calc _ = ∫⁻ p, ‖U p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := e.symm
    _ < ⊤ := by
      rw [ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq]
      exact ENNReal.pow_lt_top h.2

/-- The sum of two processes in `ℳ²` lies in `ℳ²`. -/
lemma _root_.MVFBSDE.InM2.add' {U V : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) (hV : InM2 P 𝓕 T V) :
    InM2 P 𝓕 T fun t ω => U t ω + V t ω := by
  refine inM2_of_memLp_prod (fun t ht => (hU.adapted t ht).add (hV.adapted t ht)) ?_
    (hU.memLp_prod.add hV.memLp_prod)
  have e : (fun p : Ω × ℝ => extendByZero T (fun t ω => U t ω + V t ω) p.2 p.1)
      = fun p => extendByZero T U p.2 p.1 + extendByZero T V p.2 p.1 := by
    funext p
    by_cases h : p.2 ∈ Set.Icc 0 T <;> simp [extendByZero, h]
  rw [e]
  exact hU.measurable.add hV.measurable

/-- A continuous linear image of a process in `ℳ²` lies in `ℳ²`. -/
lemma _root_.MVFBSDE.InM2.clm {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [NormedSpace ℝ E] [NormedSpace ℝ F] (A : E →L[ℝ] F)
    {U : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) : InM2 P 𝓕 T fun t ω => A (U t ω) := by
  refine inM2_of_memLp_prod (fun t ht => A.continuous.comp_stronglyMeasurable (hU.adapted t ht))
    ?_ (A.comp_memLp' hU.memLp_prod)
  have e : (fun p : Ω × ℝ => extendByZero T (fun t ω => A (U t ω)) p.2 p.1)
      = fun p => A (extendByZero T U p.2 p.1) := by
    funext p
    by_cases h : p.2 ∈ Set.Icc 0 T <;> simp [extendByZero, h]
  rw [e]
  exact A.continuous.measurable.comp hU.measurable

/-- A random variable in `L²(𝓕_0)`, constant in time, lies in `ℳ²`. -/
lemma inM2_const_time {c : Ω → E} (hc : MemL2At P (𝓕 0) c) : InM2 P 𝓕 T fun _ ω => c ω := by
  refine inM2_of_memLp_prod (fun t ht => hc.1.mono (𝓕.mono ht.1)) ?_ ?_
  · have e : (fun p : Ω × ℝ => extendByZero T (fun _ ω => c ω) p.2 p.1)
        = {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T}.indicator fun p => c p.1 := by
      funext p
      by_cases h : p.2 ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem (show p ∈ {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T} from h)]
        simp [extendByZero, h]
      · rw [Set.indicator_of_notMem (show p ∉ {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T} from h)]
        simp [extendByZero, h]
    rw [e]
    exact (((hc.1.mono (𝓕.le 0)).measurable).comp measurable_fst).indicator
      (measurable_snd measurableSet_Icc)
  · exact LevyStochCalc.Ito.FiniteHorizon.memLp_comp_fst hc.2 T

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- **The time integral of a process in `ℳ²` is adapted.** For `U ∈ ℳ²` and `t ∈ [0, T]`,
`ω ↦ ∫_0^t U_s(ω) ds` is `𝓕_t`-measurable. -/
lemma stronglyMeasurable_setIntegral_of_inM2 (S : Bridges.BrownianSettingOn P T d)
    {U : ℝ → Ω → E} (hU : InM2 P S.filtration T U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    StronglyMeasurable[S.filtration t] fun ω => ∫ s in Set.Icc 0 t, U s ω := by
  obtain ⟨V, hV, hVU⟩ := hU.exists_isItoIntegrand_ae_eq
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have hVt : StronglyMeasurable[S.filtration t] fun ω => ∫ s in Set.Icc 0 t, V s ω := by
    have h1 := hV.progressive t ht
    letI : MeasurableSpace Ω := S.filtration t
    have h2 : StronglyMeasurable fun ω =>
        ∫ s, (Set.Icc 0 t).indicator (fun s => V s ω) s ∂(volume.restrict (Set.Icc 0 t)) :=
      h1.integral_prod_right'
    have e : (fun ω => ∫ s, (Set.Icc 0 t).indicator (fun s => V s ω) s
        ∂(volume.restrict (Set.Icc 0 t))) = fun ω => ∫ s in Set.Icc 0 t, V s ω :=
      funext fun ω => setIntegral_congr_fun measurableSet_Icc fun s hs =>
        Set.indicator_of_mem hs _
    rw [← e]
    exact h2
  have hU0 : StronglyMeasurable[m0] fun ω => ∫ s in Set.Icc 0 t, U s ω := by
    have h2 : StronglyMeasurable fun ω =>
        ∫ s, extendByZero T U s ω ∂(volume.restrict (Set.Icc 0 t)) :=
      (hU.measurable.stronglyMeasurable).integral_prod_right'
    have e : (fun ω => ∫ s, extendByZero T U s ω ∂(volume.restrict (Set.Icc 0 t)))
        = fun ω => ∫ s in Set.Icc 0 t, U s ω :=
      funext fun ω => setIntegral_congr_fun measurableSet_Icc fun s hs => by
        simp [extendByZero, Set.indicator_of_mem (hsub hs)]
    rw [← e]
    exact h2
  have hae : (fun ω => ∫ s in Set.Icc 0 t, U s ω) =ᵐ[P] fun ω => ∫ s in Set.Icc 0 t, V s ω := by
    filter_upwards [hVU] with ω hω
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hω).mono
      fun s hs => hs.symm)
  exact stronglyMeasurable_aug_of_ae_eq hU0 hVt hae

/-- **The running integral of a process in `ℳ²` lies in `ℳ²`.** -/
lemma inM2_setIntegral (S : Bridges.BrownianSettingOn P T d) (hT : 0 ≤ T) {k : ℕ}
    {U : ℝ → Ω → Vec k} (hU : InM2 P S.filtration T U) :
    InM2 P S.filtration T fun t ω => ∫ s in Set.Icc 0 t, U s ω := by
  have hext : ∀ ω, ∀ r ∈ Set.Icc 0 T, extendByZero T U r ω = U r ω := fun ω r hr => by
    simp [extendByZero, Set.indicator_of_mem hr]
  have hfm : StronglyMeasurable fun p : Ω × ℝ => extendByZero T U p.2 p.1 :=
    hU.measurable.stronglyMeasurable
  have hrun : ∀ ω, ∀ s ∈ Set.Icc 0 T,
      LevyStochCalc.Ito.FiniteHorizon.runningIntegral (extendByZero T U) T (ω, s)
        = ∫ r in Set.Icc 0 s, U r ω := fun ω s hs => by
    rw [LevyStochCalc.Ito.FiniteHorizon.runningIntegral_eq hs]
    exact setIntegral_congr_fun measurableSet_Icc fun r hr =>
      hext ω r (Set.Icc_subset_Icc le_rfl hs.2 hr)
  have hfL : MemLp (fun p : Ω × ℝ => extendByZero T U p.2 p.1) 2
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
    refine hU.memLp_prod.ae_eq ?_
    have h := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T))
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)
      (ν := volume.restrict (Set.Icc (0 : ℝ) T))).ae h] with p hp
    exact (hext p.1 p.2 hp).symm
  refine inM2_of_memLp_prod (fun t ht => stronglyMeasurable_setIntegral_of_inM2 S hU ht) ?_ ?_
  · have e : (fun p : Ω × ℝ => extendByZero T (fun t ω => ∫ s in Set.Icc 0 t, U s ω) p.2 p.1)
        = {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T}.indicator
          (LevyStochCalc.Ito.FiniteHorizon.runningIntegral (extendByZero T U) T) := by
      funext p
      by_cases h : p.2 ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem (show p ∈ {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T} from h)]
        simp only [extendByZero, Set.indicator_of_mem h]
        exact (hrun p.1 p.2 h).symm
      · rw [Set.indicator_of_notMem (show p ∉ {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T} from h)]
        simp [extendByZero, h]
    rw [e]
    exact (LevyStochCalc.Ito.FiniteHorizon.stronglyMeasurable_runningIntegral hfm).measurable
      |>.indicator (measurable_snd measurableSet_Icc)
  · refine (LevyStochCalc.Ito.FiniteHorizon.memLp_runningIntegral hfm hfL hT).ae_eq ?_
    have h := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T))
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)
      (ν := volume.restrict (Set.Icc (0 : ℝ) T))).ae h] with p hp
    exact hrun p.1 p.2 hp

end ContStep

end Acceptance

end MVFBSDE
