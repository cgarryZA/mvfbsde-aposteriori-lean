/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContExistence

/-!
# Versions in `ℳ²` and limits in `L²` on a finite-horizon setting

The filtration of a finite-horizon setting contains the null sets, so a jointly measurable
process that is, at almost every time, almost surely equal to an adapted random variable has a
version in `ℳ²`; and the `L²(dt ⊗ dP)` limit of processes in `ℳ²` has a version in `ℳ²`.

* `stronglyMeasurable_aug_of_ae_eq`: a measurable function almost surely equal to a function
  measurable for an augmented σ-algebra is measurable for it.
* `exists_inM2_of_memLp`: a square-integrable function on `Ω × [0, T]` whose slices are, at
  almost every time, almost surely equal to adapted random variables agrees `dt ⊗ dP`-almost
  everywhere with a process in `ℳ²`.
* `exists_inM2_of_tendsto`, `exists_memL2At_of_tendsto`: the `L²` limits of processes in `ℳ²`
  and of random variables in `L²(𝓕_T)` have versions in these spaces.
* `exists_memLp_limit`: a sequence whose successive `L²` distances are bounded by a geometric
  sequence converges in `L²`.
-/

noncomputable section

open MeasureTheory Filter Topology
open LevyStochCalc.Probability
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

section Aug

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- A measurable function almost surely equal to a function measurable for the augmentation of
`m` by the `P`-null sets is measurable for that augmentation. -/
lemma stronglyMeasurable_aug_of_ae_eq {m : MeasurableSpace Ω} {P : @Measure Ω m0} {f g : Ω → E}
    (hf : StronglyMeasurable[m0] f) (hg : StronglyMeasurable[aug m m0 P] g) (h : f =ᵐ[P] g) :
    StronglyMeasurable[aug m m0 P] f := by
  have hgm : Measurable[aug m m0 P] g := hg.measurable
  suffices hfm : Measurable[aug m m0 P] f from hfm.stronglyMeasurable
  intro B hB
  refine measurableSet_aug_of_ae_eq (hf.measurable hB) (hgm hB) ?_
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
  intro hfg
  simp only [Set.mem_symmDiff, Set.mem_preimage, hfg] at hω
  tauto

end Aug

section Slices

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}

/-- A property holding `P ⊗ dt`-almost everywhere holds, at almost every time, almost surely. -/
lemma ae_ae_slice {p : Ω × ℝ → Prop}
    (h : ∀ᵐ z ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), p z) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P, p (ω, s) := by
  have h' : ∀ᵐ z ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod P), p z.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict (Set.Icc (0 : ℝ) T))
      (ν := P)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

end Slices

section Versions

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **A version in `ℳ²`.** A square-integrable function `g` on `Ω × [0, T]` whose slice
`g(·, s)` is, at almost every time `s`, almost surely equal to an `𝓕_s`-measurable random
variable agrees `dt ⊗ dP`-almost everywhere with a process in `ℳ²`. -/
theorem exists_inM2_of_memLp (S : Bridges.BrownianSettingOn P T d) {g : Ω × ℝ → E}
    (hg : MemLp g 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (had : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      AEStronglyMeasurable[S.filtration s] (fun ω => g (ω, s)) P) :
    ∃ U : ℝ → Ω → E, InM2 P S.filtration T U ∧
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), U p.2 p.1 = g p := by
  set ν := volume.restrict (Set.Icc (0 : ℝ) T) with hν
  set g' := hg.1.mk g with hg'
  have hg'm : StronglyMeasurable g' := hg.1.stronglyMeasurable_mk
  have hgg' : g =ᵐ[P.prod ν] g' := hg.1.ae_eq_mk
  have hslice : ∀ᵐ s ∂ν, ∀ᵐ ω ∂P, g (ω, s) = g' (ω, s) := ae_ae_slice hgg'
  set B : Set ℝ := {s | ¬ StronglyMeasurable[S.filtration s] fun ω => g' (ω, s)} with hBdef
  have hB : ν B = 0 := by
    rw [← ae_iff]
    filter_upwards [had, hslice] with s h1 h2
    obtain ⟨h, hh, hgh⟩ := h1
    have hsl : StronglyMeasurable (fun ω => g' (ω, s)) :=
      hg'm.comp_measurable measurable_prodMk_right
    exact stronglyMeasurable_aug_of_ae_eq hsl hh
      ((Filter.EventuallyEq.symm h2).trans hgh)
  obtain ⟨N, hBN, hNm, hN0⟩ := exists_measurable_superset_of_null hB
  set U : ℝ → Ω → E := fun s ω => Nᶜ.indicator (fun s => g' (ω, s)) s with hU
  have hUe : ∀ p : Ω × ℝ, extendByZero T U p.2 p.1
      = (Set.univ ×ˢ (Set.Icc 0 T ∩ Nᶜ)).indicator g' p := by
    intro p
    by_cases h1 : p.2 ∈ Set.Icc 0 T <;> by_cases h2 : p.2 ∈ N <;>
      simp [extendByZero, U, h1, h2]
  have hUm : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1 := by
    simp_rw [hUe]
    exact hg'm.measurable.indicator (MeasurableSet.univ.prod (measurableSet_Icc.inter hNm.compl))
  have hNp : ∀ᵐ p ∂(P.prod ν), p.2 ∉ N := by
    have h0 : (P.prod ν) (Set.univ ×ˢ N) = 0 := by
      rw [Measure.prod_prod, hN0, mul_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
    intro h
    exact hp ⟨Set.mem_univ _, h⟩
  have hae : ∀ᵐ p ∂(P.prod ν), U p.2 p.1 = g p := by
    filter_upwards [hNp, hgg'] with p h1 h2
    simp only [U]
    rw [Set.indicator_of_mem (show p.2 ∈ Nᶜ from h1), h2]
  refine ⟨U, ⟨fun t ht => ?_, hUm, ?_⟩, hae⟩
  · by_cases htN : t ∈ N
    · have : U t = fun _ => 0 := by
        funext ω
        simp [U, htN]
      rw [this]
      exact stronglyMeasurable_const
    · have : U t = fun ω => g' (ω, t) := by
        funext ω
        simp [U, htN]
      rw [this]
      by_contra hc
      exact htN (hBN hc)
  · have hm : AEMeasurable (fun p : Ω × ℝ => ‖U p.2 p.1‖ₑ ^ 2) (P.prod ν) := by
      have : (fun p : Ω × ℝ => U p.2 p.1) = fun p => Nᶜ.indicator (fun s => g' (p.1, s)) p.2 :=
        rfl
      have hm' : Measurable fun p : Ω × ℝ => U p.2 p.1 := by
        have e : (fun p : Ω × ℝ => U p.2 p.1) = (Set.univ ×ˢ Nᶜ).indicator g' := by
          funext p
          by_cases h2 : p.2 ∈ N <;> simp [U, h2]
        rw [e]
        exact hg'm.measurable.indicator (MeasurableSet.univ.prod hNm.compl)
      exact (hm'.enorm.pow_const 2).aemeasurable
    have e1 : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ p, ‖U p.2 p.1‖ₑ ^ 2 ∂(P.prod ν) := (lintegral_prod _ hm).symm
    rw [e1, lintegral_congr_ae (hae.mono fun p hp => by rw [hp])]
    have := ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq (P.prod ν) g
    rw [this]
    exact ENNReal.pow_lt_top hg.2

/-- **The `L²` limit of processes in `ℳ²` has a version in `ℳ²`.** If processes `u_k ∈ ℳ²`
converge to `g` in `L²(dt ⊗ dP)` on `[0, T]`, then `g` agrees `dt ⊗ dP`-almost everywhere with a
process in `ℳ²`. -/
theorem exists_inM2_of_tendsto (S : Bridges.BrownianSettingOn P T d) {u : ℕ → ℝ → Ω → E}
    (hu : ∀ k, InM2 P S.filtration T (u k)) {g : Ω × ℝ → E}
    (hg : MemLp g 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hlim : Tendsto (fun k => eLpNorm ((fun p : Ω × ℝ => u k p.2 p.1) - g) 2
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))) atTop (𝓝 0)) :
    ∃ U : ℝ → Ω → E, InM2 P S.filtration T U ∧
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), U p.2 p.1 = g p := by
  have hm := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun k => (hu k).memLp_prod.1) hg.1 hlim
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  refine exists_inM2_of_memLp S hg ?_
  filter_upwards [ae_ae_slice hns, ae_restrict_mem measurableSet_Icc] with s hs hsI
  exact aestronglyMeasurable_of_tendsto_ae_sub (fun i => (hu (ns i)).adapted s hsI) hs

/-- The `L²` limit of random variables in `L²(m)` has a version in `L²(m)`. -/
theorem exists_memL2At_of_tendsto {m : MeasurableSpace Ω} (hm : m ≤ m0) {u : ℕ → Ω → E}
    (hu : ∀ k, StronglyMeasurable[m] (u k)) {g : Ω → E} (hg : MemLp g 2 P)
    (hlim : Tendsto (fun k => eLpNorm (u k - g) 2 P) atTop (𝓝 0)) :
    ∃ U : Ω → E, MemL2At P m U ∧ U =ᵐ[P] g := by
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun k => ((hu k).mono hm).aestronglyMeasurable) hg.1 hlim
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  obtain ⟨h, hh, hgh⟩ := aestronglyMeasurable_of_tendsto_ae_sub (μ := P) (fun i => hu (ns i)) hns
  exact ⟨h, ⟨hh, hg.ae_eq hgh⟩, hgh.symm⟩

end Versions

section Limit

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [CompleteSpace E]

/-- **Completeness of `L²`.** A sequence of square-integrable functions whose successive `L²`
distances are bounded by `C rᵏ` with `r < 1` converges in `L²`. -/
theorem exists_memLp_limit {f : ℕ → α → E} (hf : ∀ k, MemLp (f k) 2 μ) {C r : ℝ≥0∞}
    (hC : C ≠ ∞) (hr : r < 1) (h : ∀ k, eLpNorm (f k - f (k + 1)) 2 μ ≤ C * r ^ k) :
    ∃ g : α → E, MemLp g 2 μ ∧ Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0) := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  set F : ℕ → Lp E 2 μ := fun k => (hf k).toLp (f k) with hF
  have hcau : CauchySeq F := by
    refine cauchySeq_of_edist_le_geometric r C hr hC fun k => ?_
    rw [hF, Lp.edist_toLp_toLp]
    exact h k
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨G, Lp.memLp G, ?_⟩
  have h1 := (tendsto_iff_edist_tendsto_0.1 hG)
  refine h1.congr fun k => ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hf k).coeFn_toLp] with a ha
  simp only [Pi.sub_apply, F, ha]

end Limit

end ContStep

end Acceptance

end MVFBSDE
