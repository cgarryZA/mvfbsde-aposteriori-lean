/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.WellPosedPrinted
import MVFBSDEContinuous.Acceptance.ContLinearCaseOne
import MVFBSDEContinuous.Acceptance.WellPosedStability
import MVFBSDEContinuous.Bridges.HorizonM2
import MVFBSDEContinuous.Bridges.IntegrabilityReading

/-!
# Well-posedness for (1.1) with (H.1)(3) read in `ℳ²` only

`fbsde_wellposed_printed` from `fbsde_wellposed_M2`. The coefficients at `(0, δ₀)` of a
generator satisfying `AssumptionH1Printed` and `b, σ, f (·, ·, 0, δ₀) ∈ ℳ²` have finite second
moment outside a Borel set `N` of times of Lebesgue measure zero (`trimSet`, by Tonelli). The
generator `trimGen N gen` subtracts, at the times of `N`, the value of each coefficient at
`(0, δ₀)`: differences of coefficients are unchanged, so (H.1)(1), (H.1)(2), adaptedness and
the joint measurabilities are kept, and the coefficients at `(0, δ₀)` vanish on `N`, so
`trimGen N gen` satisfies `AssumptionH1`. The equations of `PaperSolutionAE` see `b`, `σ`, `f`
only through `dt`-integrals and `dt ⊗ dP`-classes, so the solutions for the two generators are
the same (`paperSolutionAE_congr`).

* `AssumptionH1.toPrinted`, `AssumptionH1Printed.toAssumptionH1`: `AssumptionH1` is
  `AssumptionH1Printed` together with the three conditions `CoeffIntegrability.b`, `.σ`, `.f`.
* `fbsde_exists_printed`, `fbsde_unique_printed`, `fbsde_wellposed_printed`.
* `fbsde_wellposed_printed_hypotheses`: the hypotheses hold together, with a solution.
* `spikeLinearGen_printed_not_assumptionH1`: a generator satisfying `AssumptionH1Printed`,
  adaptedness and the `ℳ²` conditions, but not `AssumptionH1` for any constants.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}
  {𝓕 : Filtration ℝ m0} {T : ℝ} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}

/-- (H.1) implies its reading without square integrability of `b, σ, f (·, t, 0, δ₀)` at every
time. -/
theorem AssumptionH1.toPrinted (h : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L) :
    AssumptionH1Printed P 𝓕 T ξ₀ gen G α β₁ β₂ L :=
  ⟨h.measurable, h.monotone, h.lipschitz, h.integrable.init, h.integrable.coeff.g⟩

/-- `AssumptionH1Printed` and square integrability of `b, σ, f (·, t, 0, δ₀)` in `L²(𝓕_t)` at
every `t ∈ [0, T]` give (H.1). -/
theorem AssumptionH1Printed.toAssumptionH1 (h : AssumptionH1Printed P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (hb : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.b ω t 0 (Measure.dirac 0))
    (hσ : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.σ ω t 0 (Measure.dirac 0))
    (hf : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.f ω t 0 (Measure.dirac 0)) :
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L :=
  ⟨h.measurable, h.monotone, h.lipschitz, ⟨h.init, ⟨hb, hσ, hf, h.terminal⟩⟩⟩

namespace Acceptance

namespace WellPosedPrinted

section Shift

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- A coefficient minus a function `c(ω, t)` of the random and time arguments only. -/
def shiftCoeff (c : Ω → ℝ → E) (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E) :
    Ω → ℝ → Triple n m d → Measure (Triple n m d) → E :=
  fun ω t θ μ => φ ω t θ μ - c ω t

/-- The generator with `b`, `σ`, `f` shifted by functions of `(ω, t)` only, and `g` unchanged. -/
def shiftGen (cb : Ω → ℝ → Vec n) (cσ : Ω → ℝ → Mat n d) (cf : Ω → ℝ → Vec m)
    (gen : Generator Ω n m d) : Generator Ω n m d where
  b := shiftCoeff cb gen.b
  σ := shiftCoeff cσ gen.σ
  f := shiftCoeff cf gen.f
  g := gen.g

variable {cb : Ω → ℝ → Vec n} {cσ : Ω → ℝ → Mat n d} {cf : Ω → ℝ → Vec m}

lemma shiftGen_b : (shiftGen cb cσ cf gen).b = shiftCoeff cb gen.b := rfl
lemma shiftGen_σ : (shiftGen cb cσ cf gen).σ = shiftCoeff cσ gen.σ := rfl
lemma shiftGen_f : (shiftGen cb cσ cf gen).f = shiftCoeff cf gen.f := rfl
lemma shiftGen_g : (shiftGen cb cσ cf gen).g = gen.g := rfl

lemma shiftCoeff_sub {c : Ω → ℝ → E} {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    (ω : Ω) (t : ℝ) (θ₁ θ₂ : Triple n m d) (μ₁ μ₂ : Measure (Triple n m d)) :
    shiftCoeff c φ ω t θ₁ μ₁ - shiftCoeff c φ ω t θ₂ μ₂ = φ ω t θ₁ μ₁ - φ ω t θ₂ μ₂ :=
  sub_sub_sub_cancel_right _ _ _

lemma shiftCoeff_neg_add {c : Ω → ℝ → E}
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    (ω : Ω) (t : ℝ) (θ₁ θ₂ : Triple n m d) (μ₁ μ₂ : Measure (Triple n m d)) :
    -shiftCoeff c φ ω t θ₁ μ₁ + shiftCoeff c φ ω t θ₂ μ₂ = -φ ω t θ₁ μ₁ + φ ω t θ₂ μ₂ := by
  simp only [shiftCoeff]; abel

lemma isLipschitzW2_shiftCoeff {c : Ω → ℝ → E}
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} {ω : Ω} {t : ℝ}
    (h : IsLipschitzW2 L (φ ω t)) : IsLipschitzW2 L (shiftCoeff c φ ω t) := by
  intro θ₁ θ₂ μ₁ h₁ μ₂ h₂
  rw [shiftCoeff_sub]
  exact h θ₁ θ₂ μ₁ h₁ μ₂ h₂

lemma measurable_shiftCoeff {mΩ : MeasurableSpace Ω} {c : Ω → ℝ → E}
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} {t : ℝ}
    {μ : Measure (Triple n m d)}
    (h : Measurable[mΩ.prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ)
    (hc : Measurable[mΩ] fun ω => c ω t) :
    Measurable[mΩ.prod inferInstance] fun p : Ω × Triple n m d => shiftCoeff c φ p.1 t p.2 μ :=
  h.sub (hc.comp (@measurable_fst _ _ mΩ _))

/-- The joint measurability on `Ω × ℝ × Triple × 𝒫₂` of `Generator.DriftMeasurableW2`, for a
coefficient with values in `E`. -/
def MeasurableW2 (T : ℝ) (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E) : Prop :=
  Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
    fun q : (Ω × ℝ) × (Triple n m d × {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
      (Set.Icc 0 T).indicator (fun s => φ q.1.1 s q.2.1 q.2.2.1) q.1.2

lemma measurableW2_shiftCoeff {c : Ω → ℝ → E}
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} (hφ : MeasurableW2 (m0 := m0) T φ)
    (hc : Measurable fun p : Ω × ℝ => (Set.Icc 0 T).indicator (fun s => c p.1 s) p.2) :
    MeasurableW2 (m0 := m0) T (shiftCoeff c φ) := by
  unfold MeasurableW2 at *
  convert hφ.sub (hc.comp measurable_fst) using 1
  funext q
  by_cases hs : q.1.2 ∈ Set.Icc 0 T <;> simp [shiftCoeff, hs]

theorem isMeasurable_shiftGen (h : gen.IsMeasurable (m0 := m0) T)
    (hb : ∀ t ∈ Set.Icc 0 T, Measurable fun ω => cb ω t)
    (hσ : ∀ t ∈ Set.Icc 0 T, Measurable fun ω => cσ ω t)
    (hf : ∀ t ∈ Set.Icc 0 T, Measurable fun ω => cf ω t) :
    (shiftGen cb cσ cf gen).IsMeasurable (m0 := m0) T where
  b t ht μ hμ := measurable_shiftCoeff (h.b t ht μ hμ) (hb t ht)
  σ t ht μ hμ := measurable_shiftCoeff (h.σ t ht μ hμ) (hσ t ht)
  f t ht μ hμ := measurable_shiftCoeff (h.f t ht μ hμ) (hf t ht)
  g := h.g

theorem isAdapted_shiftGen (h : gen.IsAdapted 𝓕 T)
    (hb : ∀ t ∈ Set.Icc 0 T, Measurable[𝓕 t] fun ω => cb ω t)
    (hσ : ∀ t ∈ Set.Icc 0 T, Measurable[𝓕 t] fun ω => cσ ω t)
    (hf : ∀ t ∈ Set.Icc 0 T, Measurable[𝓕 t] fun ω => cf ω t) :
    (shiftGen cb cσ cf gen).IsAdapted 𝓕 T where
  b t ht μ hμ := measurable_shiftCoeff (h.b t ht μ hμ) (hb t ht)
  σ t ht μ hμ := measurable_shiftCoeff (h.σ t ht μ hμ) (hσ t ht)
  f t ht μ hμ := measurable_shiftCoeff (h.f t ht μ hμ) (hf t ht)
  g := h.g

theorem monotone_shiftGen (h : MonotonicityH1 P T gen G α β₁ β₂) :
    MonotonicityH1 P T (shiftGen cb cσ cf gen) G α β₁ β₂ where
  constants := h.constants
  coeff t ht X₁ X₂ Y₁ Y₂ Z₁ Z₂ h1 h2 h3 h4 h5 h6 := by
    simpa only [shiftGen_b, shiftGen_σ, shiftGen_f, shiftCoeff_sub, shiftCoeff_neg_add] using
      h.coeff t ht X₁ X₂ Y₁ Y₂ Z₁ Z₂ h1 h2 h3 h4 h5 h6
  terminal := h.terminal

theorem lipschitz_shiftGen (h : LipschitzH1 P T gen L) :
    LipschitzH1 P T (shiftGen cb cσ cf gen) L where
  nonneg := h.nonneg
  ae := h.ae.mono fun _ hω => ⟨fun t ht => ⟨isLipschitzW2_shiftCoeff (hω.1 t ht).1,
    isLipschitzW2_shiftCoeff (hω.1 t ht).2.1, isLipschitzW2_shiftCoeff (hω.1 t ht).2.2⟩, hω.2⟩

/-- Shifting the coefficients by measurable functions of `(ω, t)` keeps `AssumptionH1Printed`. -/
theorem printed_shiftGen (h : AssumptionH1Printed P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (hb : ∀ t ∈ Set.Icc 0 T, Measurable fun ω => cb ω t)
    (hσ : ∀ t ∈ Set.Icc 0 T, Measurable fun ω => cσ ω t)
    (hf : ∀ t ∈ Set.Icc 0 T, Measurable fun ω => cf ω t) :
    AssumptionH1Printed P 𝓕 T ξ₀ (shiftGen cb cσ cf gen) G α β₁ β₂ L :=
  ⟨isMeasurable_shiftGen h.measurable hb hσ hf, monotone_shiftGen h.monotone,
    lipschitz_shiftGen h.lipschitz, h.init, h.terminal⟩

end Shift

section Trim

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The times at which `U_s`, extended by zero outside `[0, T]`, has infinite second moment. -/
def badTimes (P : Measure Ω) (T : ℝ) (U : ℝ → Ω → E) : Set ℝ :=
  {s | ∫⁻ ω, ‖extendByZero T U s ω‖ₑ ^ 2 ∂P = ∞}

lemma badTimes_subset (U : ℝ → Ω → E) : badTimes P T U ⊆ Set.Icc 0 T := by
  intro s hs
  by_contra h
  simp [badTimes, extendByZero, Set.indicator_of_notMem h] at hs

lemma measurableSet_badTimes [SFinite P] {U : ℝ → Ω → E}
    (hU : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1) :
    MeasurableSet (badTimes P T U) :=
  (hU.enorm.pow_const 2).lintegral_prod_left' (measurableSet_singleton ∞)

lemma volume_badTimes [SFinite P] {U : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) :
    volume (badTimes P T U) = 0 := by
  have hFm : Measurable fun s => ∫⁻ ω, ‖extendByZero T U s ω‖ₑ ^ 2 ∂P :=
    (hU.measurable.enorm.pow_const 2).lintegral_prod_left'
  have hsq : ∀ ω, ∫⁻ s, ‖extendByZero T U s ω‖ₑ ^ 2 = ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 := by
    intro ω
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Icc 0 T <;> simp [extendByZero, hs]
  have hswap : ∫⁻ s, ∫⁻ ω, ‖extendByZero T U s ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ∫⁻ s, ‖extendByZero T U s ω‖ₑ ^ 2 ∂volume ∂P :=
    (lintegral_lintegral_swap (f := fun ω s => ‖extendByZero T U s ω‖ₑ ^ 2)
      (hU.measurable.enorm.pow_const 2).aemeasurable).symm
  have hfin : ∫⁻ s, ∫⁻ ω, ‖extendByZero T U s ω‖ₑ ^ 2 ∂P ≠ ∞ := by
    rw [hswap]
    simp only [hsq]
    exact hU.sq_integrable.ne
  have hae := ae_lt_top hFm hfin
  rw [ae_iff] at hae
  simpa [badTimes, not_lt, top_le_iff] using hae

/-- The function `c(ω, t) = 1_N(t) φ(ω, t, 0, δ₀)`. -/
def trimCorr (N : Set ℝ) (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E) :
    Ω → ℝ → E :=
  fun ω t => N.indicator (fun s => φ ω s 0 (Measure.dirac 0)) t

variable {N : Set ℝ} {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}

lemma shiftCoeff_trimCorr_of_notMem {ω : Ω} {t : ℝ} (h : t ∉ N) (θ : Triple n m d)
    (μ : Measure (Triple n m d)) : shiftCoeff (trimCorr N φ) φ ω t θ μ = φ ω t θ μ := by
  simp [shiftCoeff, trimCorr, h]

lemma shiftCoeff_trimCorr_zero (ω : Ω) (t : ℝ) :
    shiftCoeff (trimCorr N φ) φ ω t 0 (Measure.dirac 0)
      = Nᶜ.indicator (fun s => φ ω s 0 (Measure.dirac 0)) t := by
  by_cases h : t ∈ N <;> simp [shiftCoeff, trimCorr, h]

lemma measurable_zero {mΩ : MeasurableSpace Ω} {t : ℝ}
    (h : Measurable[mΩ.prod inferInstance]
      fun p : Ω × Triple n m d => φ p.1 t p.2 (Measure.dirac 0)) :
    Measurable[mΩ] fun ω => φ ω t 0 (Measure.dirac 0) :=
  h.comp ((@measurable_id _ mΩ).prodMk (measurable_const (a := (0 : Triple n m d))))

lemma measurable_trimCorr {mΩ : MeasurableSpace Ω} {t : ℝ}
    (h0 : Measurable[mΩ] fun ω => φ ω t 0 (Measure.dirac 0)) :
    Measurable[mΩ] fun ω => trimCorr N φ ω t := by
  by_cases ht : t ∈ N
  · simpa only [trimCorr, Set.indicator_of_mem ht] using h0
  · simp only [trimCorr, Set.indicator_of_notMem ht]
    exact measurable_const

lemma measurable_indicator_trimCorr
    (hU : Measurable fun p : Ω × ℝ =>
      extendByZero T (fun t ω => φ ω t 0 (Measure.dirac 0)) p.2 p.1)
    (hN : MeasurableSet N) (hNT : N ⊆ Set.Icc 0 T) :
    Measurable fun p : Ω × ℝ => (Set.Icc 0 T).indicator (fun s => trimCorr N φ p.1 s) p.2 := by
  convert hU.indicator (hN.preimage measurable_snd) using 1
  funext p
  by_cases h1 : p.2 ∈ N
  · have h2 := hNT h1
    simp only [Set.indicator, trimCorr, extendByZero, Set.mem_preimage, h1, h2, if_true]
  · simp only [Set.indicator, trimCorr, extendByZero, Set.mem_preimage, h1, if_false, ite_self]

lemma memL2At_trim {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hN : badTimes P T (fun t ω => φ ω t 0 (Measure.dirac 0)) ⊆ N)
    (hm : StronglyMeasurable[𝓕 t] fun ω => φ ω t 0 (Measure.dirac 0)) :
    MemL2At P (𝓕 t) fun ω => shiftCoeff (trimCorr N φ) φ ω t 0 (Measure.dirac 0) := by
  simp only [shiftCoeff_trimCorr_zero]
  by_cases htN : t ∈ N
  · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.2 htN)]
    exact ⟨stronglyMeasurable_const, MemLp.zero'⟩
  · simp only [Set.indicator_of_mem (Set.mem_compl htN)]
    refine ⟨hm, memLp_of_meanSq_lt_top (hm.mono (𝓕.le t)).aestronglyMeasurable ?_⟩
    have hnb : t ∉ badTimes P T (fun t ω => φ ω t 0 (Measure.dirac 0)) := fun h => htN (hN h)
    simp only [badTimes, Set.mem_setOf_eq, extendByZero, Set.indicator_of_mem ht] at hnb
    exact lt_top_iff_ne_top.2 hnb

lemma inM2_trim (hU : InM2 P 𝓕 T fun t ω => φ ω t 0 (Measure.dirac 0)) (hN : MeasurableSet N) :
    InM2 P 𝓕 T fun t ω => shiftCoeff (trimCorr N φ) φ ω t 0 (Measure.dirac 0) := by
  simp only [shiftCoeff_trimCorr_zero]
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · by_cases h : t ∈ N
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
      exact stronglyMeasurable_const
    · simpa only [Set.indicator_of_mem (Set.mem_compl h)] using hU.adapted t ht
  · convert hU.measurable.indicator (hN.compl.preimage measurable_snd) using 1
    funext p
    by_cases h1 : p.2 ∈ N <;> by_cases h2 : p.2 ∈ Set.Icc 0 T <;>
      simp only [Set.indicator, extendByZero, Set.mem_preimage, Set.mem_compl_iff, h1, h2,
        not_true_eq_false, not_false_eq_true, if_true, if_false]
  · refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => ?_) hU.sq_integrable
    by_cases h : s ∈ N <;> simp [h]

lemma measurableW2_trim (hφ : MeasurableW2 (m0 := m0) T φ)
    (hU : Measurable fun p : Ω × ℝ =>
      extendByZero T (fun t ω => φ ω t 0 (Measure.dirac 0)) p.2 p.1)
    (hN : MeasurableSet N) (hNT : N ⊆ Set.Icc 0 T) :
    MeasurableW2 (m0 := m0) T (shiftCoeff (trimCorr N φ) φ) :=
  measurableW2_shiftCoeff hφ (measurable_indicator_trimCorr hU hN hNT)

end Trim

section TrimGen

/-- The generator equal to `gen` except at the times of `N`, where `b`, `σ`, `f` are shifted by
minus their values at `(0, δ₀)`. -/
def trimGen (N : Set ℝ) (gen : Generator Ω n m d) : Generator Ω n m d :=
  shiftGen (trimCorr N gen.b) (trimCorr N gen.σ) (trimCorr N gen.f) gen

/-- The times at which one of `b, σ, f (·, s, 0, δ₀)` has infinite second moment. -/
def trimSet (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d) : Set ℝ :=
  badTimes P T (fun t ω => gen.b ω t 0 (Measure.dirac 0))
    ∪ badTimes P T (fun t ω => gen.σ ω t 0 (Measure.dirac 0))
    ∪ badTimes P T (fun t ω => gen.f ω t 0 (Measure.dirac 0))

variable [IsProbabilityMeasure P]

lemma trimSet_spec (hb0 : InM2 P 𝓕 T fun t ω => gen.b ω t 0 (Measure.dirac 0))
    (hσ0 : InM2 P 𝓕 T fun t ω => gen.σ ω t 0 (Measure.dirac 0))
    (hf0 : InM2 P 𝓕 T fun t ω => gen.f ω t 0 (Measure.dirac 0)) :
    MeasurableSet (trimSet P T gen) ∧ volume (trimSet P T gen) = 0 ∧
      trimSet P T gen ⊆ Set.Icc 0 T := by
  refine ⟨((measurableSet_badTimes hb0.measurable).union
    (measurableSet_badTimes hσ0.measurable)).union (measurableSet_badTimes hf0.measurable),
    measure_union_null (measure_union_null (volume_badTimes hb0) (volume_badTimes hσ0))
      (volume_badTimes hf0), ?_⟩
  exact Set.union_subset (Set.union_subset (badTimes_subset _) (badTimes_subset _))
    (badTimes_subset _)

theorem assumptionH1_trimGen (hH : AssumptionH1Printed P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (hAd : gen.IsAdapted 𝓕 T) :
    AssumptionH1 P 𝓕 T ξ₀ (trimGen (trimSet P T gen) gen) G α β₁ β₂ L := by
  have hδ : Measure.dirac (0 : Triple n m d) ∈ P2 (Triple n m d) := dirac_zero_mem_P2
  have hmeas : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E},
      (∀ t ∈ Set.Icc 0 T, Measurable fun p : Ω × Triple n m d => φ p.1 t p.2 (Measure.dirac 0))
        → ∀ t ∈ Set.Icc 0 T, Measurable fun ω => trimCorr (trimSet P T gen) φ ω t :=
    fun h t ht => measurable_trimCorr (measurable_zero (h t ht))
  refine (printed_shiftGen hH (hmeas fun t ht => hH.measurable.b t ht _ hδ)
    (hmeas fun t ht => hH.measurable.σ t ht _ hδ)
    (hmeas fun t ht => hH.measurable.f t ht _ hδ)).toAssumptionH1 ?_ ?_ ?_
  · exact fun t ht => memL2At_trim ht (fun s hs => Or.inl (Or.inl hs))
      (measurable_zero (hAd.b t ht _ hδ)).stronglyMeasurable
  · exact fun t ht => memL2At_trim ht (fun s hs => Or.inl (Or.inr hs))
      (measurable_zero (hAd.σ t ht _ hδ)).stronglyMeasurable
  · exact fun t ht => memL2At_trim ht (fun s hs => Or.inr hs)
      (measurable_zero (hAd.f t ht _ hδ)).stronglyMeasurable

theorem isAdapted_trimGen (hAd : gen.IsAdapted 𝓕 T) (N : Set ℝ) :
    (trimGen N gen).IsAdapted 𝓕 T := by
  have hδ : Measure.dirac (0 : Triple n m d) ∈ P2 (Triple n m d) := dirac_zero_mem_P2
  exact isAdapted_shiftGen hAd
    (fun t ht => measurable_trimCorr (measurable_zero (hAd.b t ht _ hδ)))
    (fun t ht => measurable_trimCorr (measurable_zero (hAd.σ t ht _ hδ)))
    (fun t ht => measurable_trimCorr (measurable_zero (hAd.f t ht _ hδ)))

/-- Two generators that agree outside a Lebesgue-null set of times and have the same terminal
function have the same solutions in `PaperSolutionAE`. -/
theorem paperSolutionAE_congr {S : Bridges.BrownianSettingOn P T d} {gen' : Generator Ω n m d}
    {N : Set ℝ} (hN : volume N = 0)
    (hb : ∀ ω, ∀ s ∉ N, ∀ θ μ, gen'.b ω s θ μ = gen.b ω s θ μ)
    (hσ : ∀ ω, ∀ s ∉ N, ∀ θ μ, gen'.σ ω s θ μ = gen.σ ω s θ μ)
    (hf : ∀ ω, ∀ s ∉ N, ∀ θ μ, gen'.f ω s θ μ = gen.f ω s θ μ) (hg : gen'.g = gen.g)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : PaperSolutionAE S ξ₀ gen X Y Z) : PaperSolutionAE S ξ₀ gen' X Y Z := by
  have hNae : ∀ᵐ s ∂volume, s ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have hR : ∀ A : Set ℝ, ∀ᵐ s ∂(volume.restrict A), s ∉ N := fun A => ae_restrict_of_ae hNae
  refine ⟨h.X_mem, h.Y_mem, h.Z_mem, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨D, hD, hae⟩ := h.σ_mem
    refine ⟨D, hD, ?_⟩
    filter_upwards [hae] with ω hω
    filter_upwards [hω, hR _] with s hs hs'
    rw [hσ ω s hs']
    exact hs
  · filter_upwards [h.b_integrable] with ω hω
    exact Integrable.congr hω ((hR _).mono fun s hs => (hb ω s hs _ _).symm)
  · filter_upwards [h.f_integrable] with ω hω
    exact Integrable.congr hω ((hR _).mono fun s hs => (hf ω s hs _ _).symm)
  · intro t ht
    obtain ⟨J, hJ, hX⟩ := h.forward t ht
    refine ⟨J, isMatItoIntegralAt_congr ht ?_ hJ, ?_⟩
    · exact ae_of_all _ fun ω => (hR _).mono fun s hs => hσ ω s hs _ _
    · filter_upwards [hX] with ω hω
      rw [hω, integral_congr_ae ((hR _).mono fun s hs => (hb ω s hs _ _).symm)]
  · intro t ht
    obtain ⟨JT, Jt, h1, h2, hY⟩ := h.backward t ht
    refine ⟨JT, Jt, h1, h2, ?_⟩
    filter_upwards [hY] with ω hω
    rw [hω, hg, integral_congr_ae ((hR _).mono fun s hs => (hf ω s hs _ _).symm)]

theorem paperSolutionAE_trimGen_iff {S : Bridges.BrownianSettingOn P T d} {N : Set ℝ}
    (hN : volume N = 0) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} :
    PaperSolutionAE S ξ₀ (trimGen N gen) X Y Z ↔ PaperSolutionAE S ξ₀ gen X Y Z := by
  constructor
  · exact paperSolutionAE_congr (gen := trimGen N gen) (gen' := gen) hN
      (fun ω s hs θ μ => (shiftCoeff_trimCorr_of_notMem (φ := gen.b) hs θ μ).symm)
      (fun ω s hs θ μ => (shiftCoeff_trimCorr_of_notMem (φ := gen.σ) hs θ μ).symm)
      (fun ω s hs θ μ => (shiftCoeff_trimCorr_of_notMem (φ := gen.f) hs θ μ).symm) rfl
  · exact paperSolutionAE_congr (gen := gen) (gen' := trimGen N gen) hN
      (fun ω s hs θ μ => shiftCoeff_trimCorr_of_notMem (φ := gen.b) hs θ μ)
      (fun ω s hs θ μ => shiftCoeff_trimCorr_of_notMem (φ := gen.σ) hs θ μ)
      (fun ω s hs θ μ => shiftCoeff_trimCorr_of_notMem (φ := gen.f) hs θ μ) rfl

end TrimGen

end WellPosedPrinted

open WellPosedPrinted

/-- The hypotheses of `fbsde_wellposed_M2` for `trimGen (trimSet P T gen) gen`, from those of
`fbsde_wellposed_printed` for `gen`. -/
theorem trimGen_hypotheses {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Bridges.BrownianSettingOn P T d} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d}
    (hH : AssumptionH1Printed P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (hAd : gen.IsAdapted S.filtration T) (hσ : gen.SigmaMeasurableW2 T)
    (hb : gen.DriftMeasurableW2 T) (hf : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T fun t ω => gen.b ω t 0 (Measure.dirac 0))
    (hσ0 : InM2 P S.filtration T fun t ω => gen.σ ω t 0 (Measure.dirac 0))
    (hf0 : InM2 P S.filtration T fun t ω => gen.f ω t 0 (Measure.dirac 0)) :
    let gen' := trimGen (trimSet P T gen) gen
    AssumptionH1 P S.filtration T ξ₀ gen' G α β₁ β₂ L ∧ gen'.IsAdapted S.filtration T ∧
      gen'.SigmaMeasurableW2 T ∧ gen'.DriftMeasurableW2 T ∧ gen'.DriverMeasurableW2 T ∧
      InM2 P S.filtration T (fun t ω => gen'.b ω t 0 (Measure.dirac 0)) ∧
      InM2 P S.filtration T (fun t ω => gen'.σ ω t 0 (Measure.dirac 0)) ∧
      InM2 P S.filtration T (fun t ω => gen'.f ω t 0 (Measure.dirac 0)) := by
  obtain ⟨hNm, -, hNT⟩ := trimSet_spec hb0 hσ0 hf0
  exact ⟨assumptionH1_trimGen hH hAd, isAdapted_trimGen hAd _,
    measurableW2_trim (φ := gen.σ) hσ hσ0.measurable hNm hNT,
    measurableW2_trim (φ := gen.b) hb hb0.measurable hNm hNT,
    measurableW2_trim (φ := gen.f) hf hf0.measurable hNm hNT,
    inM2_trim hb0 hNm, inM2_trim hσ0 hNm, inM2_trim hf0 hNm⟩

/-- **Existence for (1.1) under (H.1) with (H.1)(3) read in `ℳ²`**, with adapted coefficients
and the joint measurability of `b`, `σ`, `f`. -/
theorem fbsde_exists_printed : PaperSpec.fbsde_exists_printed := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf hb0 hσ0 hf0
  obtain ⟨-, hN0, -⟩ := trimSet_spec hb0 hσ0 hf0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := trimGen_hypotheses hH hAd hσ hb hf hb0 hσ0 hf0
  obtain ⟨X, Y, Z, hs⟩ := fbsde_wellposed_M2.1 n m d hn hm hd T hT Ω P S ξ₀ _ G α β₁ β₂ L
    h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨X, Y, Z, (paperSolutionAE_trimGen_iff hN0).1 hs⟩

/-- **Uniqueness for (1.1) under (H.1) with (H.1)(3) read in `ℳ²`**, with adapted coefficients
and the joint measurability of `b`, `σ`, `f`. -/
theorem fbsde_unique_printed : PaperSpec.fbsde_unique_printed := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf hb0 hσ0 hf0
    X X' Y Y' Z Z' hs hs'
  obtain ⟨-, hN0, -⟩ := trimSet_spec hb0 hσ0 hf0
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := trimGen_hypotheses hH hAd hσ hb hf hb0 hσ0 hf0
  exact fbsde_wellposed_M2.2 n m d hn hm hd T hT Ω P S ξ₀ _ G α β₁ β₂ L h1 h2 h3 h4 h5 h6
    X X' Y Y' Z Z' ((paperSolutionAE_trimGen_iff hN0).2 hs)
    ((paperSolutionAE_trimGen_iff hN0).2 hs')

/-- **Well-posedness of (1.1) under (H.1) with (H.1)(3) read in `ℳ²`**, with adapted
coefficients and the joint measurability of `b`, `σ`, `f`. -/
theorem fbsde_wellposed_printed : PaperSpec.fbsde_wellposed_printed :=
  ⟨fbsde_exists_printed, fbsde_unique_printed⟩

section Witness

/-- The hypotheses of `fbsde_wellposed_printed` hold together, with a solution: on a Brownian
setting `S` in dimension one read on `[0, 1]`, `terminalGenerator S 1` satisfies
`AssumptionH1Printed`, has adapted and jointly measurable coefficients with
`b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`, and `(termX S, termY S, termZ)` solves (1.1) in
`PaperSolutionAE`. -/
theorem fbsde_wellposed_printed_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1Printed P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      (terminalGenerator S 1).DriftMeasurableW2 1 ∧
      (terminalGenerator S 1).DriverMeasurableW2 1 ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).b ω t 0 (Measure.dirac 0)) ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).σ ω t 0 (Measure.dirac 0)) ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).f ω t 0 (Measure.dirac 0)) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ := by
  obtain ⟨Ω, _, P, _, S, h1, ha, hσ, hb, hf, hb0, hsol⟩ := fbsde_unique_measurable_hypotheses
  have eσ : (fun t ω => (terminalGenerator S 1).σ ω t 0 (Measure.dirac 0))
      = fun (_ : ℝ) (_ : Ω) => Mat.identity 1 := by
    funext t ω
    simp [terminalGenerator]
  have ef : (fun t ω => (terminalGenerator S 1).f ω t 0 (Measure.dirac 0))
      = fun (_ : ℝ) (_ : Ω) => (0 : Vec 1) := rfl
  refine ⟨Ω, _, P, _, S, h1.toPrinted, ha, hσ, hb, hf, hb0, ?_, ?_, hsol⟩
  · rw [eσ]; exact Bridges.inM2_const _
  · rw [ef]; exact Bridges.inM2_const _

/-- The linear generator on `(ℕ, halvingMeasure)` with the drift `-y + spike(t, ω) e₁`, where
`spike(0, ·)` has infinite second moment and `spike(t, ·) = 0` for `t ≠ 0`. -/
def spikeLinearGen : Generator ℕ 1 1 1 :=
  shiftGen (fun k t => -(Bridges.spike t k • EuclideanSpace.single 0 1)) (fun _ _ => 0)
    (fun _ _ => 0) (linearGenerator ℕ 1)

/-- **`AssumptionH1Printed` is strictly weaker than `AssumptionH1`.** On `(ℕ, halvingMeasure)`
with the discrete filtration, `spikeLinearGen` satisfies `AssumptionH1Printed` with `G = I_1`,
`α = β₁ = β₂ = L = 1` and `ξ₀ = 0`, has adapted coefficients and `b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`,
but satisfies `AssumptionH1` for no initial value and no constants: its drift at `(0, δ₀)` is not
square integrable at `t = 0`. -/
theorem spikeLinearGen_printed_not_assumptionH1 :
    AssumptionH1Printed Bridges.halvingMeasure Bridges.discreteFiltration 1 0 spikeLinearGen
      1 1 1 1 1 ∧
    spikeLinearGen.IsAdapted Bridges.discreteFiltration 1 ∧
    InM2 Bridges.halvingMeasure Bridges.discreteFiltration 1
      (fun t ω => spikeLinearGen.b ω t 0 (Measure.dirac 0)) ∧
    InM2 Bridges.halvingMeasure Bridges.discreteFiltration 1
      (fun t ω => spikeLinearGen.σ ω t 0 (Measure.dirac 0)) ∧
    InM2 Bridges.halvingMeasure Bridges.discreteFiltration 1
      (fun t ω => spikeLinearGen.f ω t 0 (Measure.dirac 0)) ∧
    ∀ (ξ₀ : ℕ → Vec 1) (G : Matrix (Fin 1) (Fin 1) ℝ) (α β₁ β₂ L : ℝ),
      ¬ AssumptionH1 Bridges.halvingMeasure Bridges.discreteFiltration 1 ξ₀ spikeLinearGen
        G α β₁ β₂ L := by
  obtain ⟨hM2, hnot⟩ := Bridges.spikeGen_coeffIntegrabilityM2
  have eb : (fun t k => spikeLinearGen.b k t 0 (Measure.dirac 0))
      = fun t k => Bridges.spikeGen.b k t 0 (Measure.dirac 0) := by
    funext t k
    simp [spikeLinearGen, shiftGen, shiftCoeff, linearGenerator, Bridges.spikeGen]
  have eσ : (fun t k => spikeLinearGen.σ k t 0 (Measure.dirac 0))
      = fun (_ : ℝ) (_ : ℕ) => (0 : Mat 1 1) := by
    funext t k
    simp [spikeLinearGen, shiftGen, shiftCoeff, linearGenerator]
  have ef : (fun t k => spikeLinearGen.f k t 0 (Measure.dirac 0))
      = fun (_ : ℝ) (_ : ℕ) => (0 : Vec 1) := by
    funext t k
    simp [spikeLinearGen, shiftGen, shiftCoeff, linearGenerator]
  refine ⟨printed_shiftGen (linearGenerator_assumptionH1 _ _ 1 memL2At_zero).toPrinted
      (fun t _ => measurable_from_nat) (fun t _ => measurable_from_nat)
      (fun t _ => measurable_from_nat),
    isAdapted_shiftGen (linearGenerator_isAdapted _ 1) (fun t _ => measurable_from_nat)
      (fun t _ => measurable_from_nat) (fun t _ => measurable_from_nat),
    ?_, ?_, ?_, fun ξ₀ G α β₁ β₂ L h => hnot ?_⟩
  · rw [eb]; exact hM2.b
  · rw [eσ]; exact Bridges.inM2_const _
  · rw [ef]; exact Bridges.inM2_const _
  · refine ⟨fun t ht => ?_, fun t _ => memL2At_zero, fun t _ => memL2At_zero, memL2At_zero⟩
    have := h.integrable.coeff.b t ht
    rwa [show (fun k => spikeLinearGen.b k t 0 (Measure.dirac 0))
      = fun k => Bridges.spikeGen.b k t 0 (Measure.dirac 0) from congrFun eb t] at this

end Witness

end Acceptance

end MVFBSDE
