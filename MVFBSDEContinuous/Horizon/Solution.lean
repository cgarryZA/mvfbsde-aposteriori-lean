/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Horizon.Transfer

/-!
# Solutions on `[0, T]` and on the extension

A generator, a process and an integrand on `Ω` read on the first factor of `Ω × Ω'` keep the
hypotheses of Section 4 that concern single random variables: the Lipschitz condition (H.1)(2),
the integrability (H.1)(3), adaptedness, (H.2), membership in `ℳ²` and in the integrands of the
Itô integral. The Itô integral of `IsMatItoIntegralAt` on `Ω`, read on the first factor, is the
Itô integral of the extension (`itoIntegral_extend`), so a solution of (1.1) on `[0, T]` in the
finite-horizon setting is a solution in the extension (`SolvesMVFBSDEOn.extend`).

The monotonicity (H.1)(1) is not transferred: it quantifies over every square-integrable random
triple of the space, and a triple of `Ω × Ω'` need not be a function of the first factor.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

variable {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {n m d : ℕ}

local notation "PP" => @Measure.prod Ω Ω' m0 m0' P P'

/-- The generator `gen` read on the first factor of `Ω × Ω'`. -/
def Generator.compFst (gen : Generator Ω n m d) (Ω' : Type*) : Generator (Ω × Ω') n m d where
  b p := gen.b p.1
  σ p := gen.σ p.1
  f p := gen.f p.1
  g p := gen.g p.1

namespace Bridges

lemma LipschitzH1.compFst {T L : ℝ} {gen : Generator Ω n m d} (h : LipschitzH1 P T gen L) :
    LipschitzH1 PP T (gen.compFst Ω') L :=
  ⟨h.nonneg, (ae_comp_fst_iff (P' := P') (q := fun ω => (∀ t ∈ Set.Icc 0 T,
    IsLipschitzW2 L (gen.b ω t) ∧ IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t)) ∧
    IsLipschitzW2 L (gen.g ω))).2 h.ae⟩

lemma TimeRegularity.compFst {T : ℝ} {gen : Generator Ω n m d} {ρ : ℝ≥0∞ → ℝ≥0∞}
    (h : TimeRegularity P T gen ρ) : TimeRegularity PP T (gen.compFst Ω') ρ :=
  ⟨h.monotone, h.map_zero, h.continuousAt_zero,
    (ae_comp_fst_iff (P' := P') (q := fun ω => ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      ∀ θ : Triple n m d, ∀ μ ∈ P2 (Triple n m d),
        ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|) ∧
        ‖gen.σ ω t θ μ - gen.σ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|) ∧
        ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|))).2 h.ae⟩

namespace BrownianSettingOn

variable {T : ℝ} (S : BrownianSettingOn P T d) (hT : 0 ≤ T) (B : MultidimBrownianMotion P' d)

lemma integrabilityH1_extend {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    (h : IntegrabilityH1 P S.filtration T ξ₀ gen) :
    IntegrabilityH1 PP (S.extend hT B).filtration T (fun p => ξ₀ p.1) (gen.compFst Ω') :=
  ⟨S.memL2At_extend hT B ⟨le_rfl, hT⟩ h.init,
    ⟨fun t ht => S.memL2At_extend hT B ht (h.coeff.b t ht),
      fun t ht => S.memL2At_extend hT B ht (h.coeff.σ t ht),
      fun t ht => S.memL2At_extend hT B ht (h.coeff.f t ht),
      S.memL2At_extend hT B ⟨hT, le_rfl⟩ h.coeff.g⟩⟩

/-- The map `((ω, ω'), x) ↦ (ω, x)` is measurable from the filtration of the extension at `t`
(times `x`) to `S.filtration t` (times `x`). -/
lemma measurable_fst_prodMap {F : Type*} [mF : MeasurableSpace F] {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    @Measurable ((Ω × Ω') × F) (Ω × F) (((S.extend hT B).filtration t).prod mF)
      ((S.filtration t).prod mF) fun q => (q.1.1, q.2) := by
  have h1 : @Measurable ((Ω × Ω') × F) Ω (((S.extend hT B).filtration t).prod mF)
      (S.filtration t) fun q => q.1.1 :=
    @Measurable.comp _ _ _ (((S.extend hT B).filtration t).prod mF) ((S.extend hT B).filtration t)
      (S.filtration t) _ _ (Measurable.of_comap_le (S.comap_filtration_le_extend hT B ht))
      (@measurable_fst _ _ ((S.extend hT B).filtration t) mF)
  exact @Measurable.prodMk _ (((S.extend hT B).filtration t).prod mF) _ _ (S.filtration t) mF
    _ _ h1 (@measurable_snd _ _ ((S.extend hT B).filtration t) mF)

lemma isAdapted_extend {gen : Generator Ω n m d} (h : gen.IsAdapted S.filtration T) :
    (gen.compFst Ω').IsAdapted (S.extend hT B).filtration T where
  b t ht μ hμ := (h.b t ht μ hμ).comp (S.measurable_fst_prodMap hT B ht)
  σ t ht μ hμ := (h.σ t ht μ hμ).comp (S.measurable_fst_prodMap hT B ht)
  f t ht μ hμ := (h.f t ht μ hμ).comp (S.measurable_fst_prodMap hT B ht)
  g ν hν := (h.g ν hν).comp (S.measurable_fst_prodMap hT B ⟨hT, le_rfl⟩)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

lemma measurable_extendByZero_comp (U : ℝ → Ω → E)
    (h : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1) :
    Measurable fun q : (Ω × Ω') × ℝ => extendByZero T (fun s p => U s p.1) q.2 q.1 :=
  h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

lemma lintegral_sq_comp (U : ℝ → Ω → E) :
    ∫⁻ p, ∫⁻ s in Set.Icc 0 T, ‖(fun s (p : Ω × Ω') => U s p.1) s p‖ₑ ^ 2 ∂volume ∂PP =
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P :=
  lintegral_comp_fst (fun ω => ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume)

lemma inM2_extend {U : ℝ → Ω → E} (h : InM2 P S.filtration T U) :
    InM2 PP (S.extend hT B).filtration T fun s p => U s p.1 where
  adapted t ht := S.stronglyMeasurable_extend hT B ht (h.adapted t ht)
  measurable := measurable_extendByZero_comp U h.measurable
  sq_integrable := by rw [lintegral_sq_comp]; exact h.sq_integrable

lemma isItoIntegrand_extend {U : ℝ → Ω → E} (h : IsItoIntegrand P S.filtration T U) :
    IsItoIntegrand PP (S.extend hT B).filtration T fun s p => U s p.1 where
  measurable := measurable_extendByZero_comp U h.measurable
  progressive t ht := (h.progressive t ht).comp_measurable (S.measurable_fst_prodMap hT B ht)
  sq_integrable := by rw [lintegral_sq_comp]; exact h.sq_integrable

end BrownianSettingOn

end Bridges

/-- An integrand of the Itô integral on `[0, T]` depends only on its values on `[0, T]`. -/
lemma IsItoIntegrand.congr {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ m0} {T : ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {U V : ℝ → Ω → E} (hU : IsItoIntegrand P 𝓕 T U) (h : ∀ s ∈ Set.Icc 0 T, U s = V s) :
    IsItoIntegrand P 𝓕 T V := by
  have hext : ∀ s ω, extendByZero T U s ω = extendByZero T V s ω := by
    intro s ω
    by_cases hs : s ∈ Set.Icc 0 T
    · simp [extendByZero, Set.indicator_of_mem hs, h s hs]
    · simp [extendByZero, Set.indicator_of_notMem hs]
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · simpa only [hext] using hU.measurable
  · have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => U s p.1) p.2) =
        fun p => (Set.Icc 0 t).indicator (fun s => V s p.1) p.2 := by
      funext p
      by_cases hs : p.2 ∈ Set.Icc 0 t
      · simp [Set.indicator_of_mem hs, h p.2 ⟨hs.1, hs.2.trans ht.2⟩]
      · simp [Set.indicator_of_notMem hs]
    rw [← heq]
    exact hU.progressive t ht
  · refine lt_of_le_of_lt (le_of_eq ?_) hU.sq_integrable
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [h s hs]

end MVFBSDE
