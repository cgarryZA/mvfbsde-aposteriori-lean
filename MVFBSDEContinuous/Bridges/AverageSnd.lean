/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ItoIntegralOnClosed

/-!
# Integrating out an independent factor

On `Ω × Ω'` with `P ⊗ P'`, the map `F ↦ (ω ↦ ∫ F(ω, ω') dP'(ω'))` takes a random variable of the
augmented pullback `aug (fst⁻¹ m)` to one of `aug m` (`stronglyMeasurable_integral_snd_aug`),
returns `f` on `f ∘ fst` up to a null set (`ae_integral_snd_eq_of_ae_eq_comp_fst`), and takes
a step integrand on `Ω × Ω'` adapted to the augmented pullback of a filtration to a step
integrand on `Ω` adapted to its augmentation (`SimplePredictable.avgSnd`).

* `stronglyMeasurable_aug_of_ae_eq`: a measurable function almost everywhere equal to an
  `m`-measurable one is measurable for the augmentation of `m`.
* `stronglyMeasurable_comap_fst_eq`: an `fst⁻¹ m`-measurable real function is `h ∘ fst` with `h`
  measurable for `m`.
* `lintegral_prod_swap_snd`: `∫_{Ω × Ω'} ∫ F ds = ∫_Ω ∫ ∫_{Ω'} F ds` for a measurable `F ≥ 0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Probability
open scoped ENNReal NNReal symmDiff

namespace MVFBSDE

set_option linter.unusedSectionVars false

section Average

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m0 : MeasurableSpace Ω}
  {m0' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

local notation "PP" => @Measure.prod Ω Ω' m0 m0' P P'
local notation "mΠ" => @Prod.instMeasurableSpace Ω Ω' m0 m0'

/-- A measurable real function almost everywhere equal to an `m`-measurable one is measurable for
the augmentation of `m` by the null sets. -/
lemma stronglyMeasurable_aug_of_ae_eq {f g : Ω → ℝ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable[m] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[aug m m0 P] f := by
  have hmeas : Measurable[aug m m0 P] f := by
    intro U hU
    refine ⟨hf.measurable hU, g ⁻¹' U, hg.measurable hU, ?_⟩
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hfg)
    intro he
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (show g ω ∈ U by rw [← he]; exact h1)
    · exact h2 (show f ω ∈ U by rw [he]; exact h1)
  exact hmeas.stronglyMeasurable

/-- A real function measurable for the pullback `fst⁻¹ m` is `h ∘ fst` with `h` measurable for
`m`. -/
lemma stronglyMeasurable_comap_fst_eq [Nonempty Ω'] {g : Ω × Ω' → ℝ}
    (hg : StronglyMeasurable[MeasurableSpace.comap Prod.fst m] g) :
    ∃ h : Ω → ℝ, StronglyMeasurable[m] h ∧ ∀ p, g p = h p.1 := by
  obtain ⟨y₀⟩ := ‹Nonempty Ω'›
  have hconst : ∀ ω y, g (ω, y) = g (ω, y₀) := by
    intro ω y
    obtain ⟨A, -, hA⟩ := hg.measurable (measurableSet_singleton (g (ω, y₀)))
    have h₀ : (ω, y₀) ∈ Prod.fst ⁻¹' A := by rw [hA]; rfl
    have h₁ : (ω, y) ∈ Prod.fst ⁻¹' A := h₀
    rw [hA] at h₁
    exact h₁
  refine ⟨fun ω => g (ω, y₀), ?_, fun p => hconst p.1 p.2⟩
  have hi : Measurable[m, MeasurableSpace.comap Prod.fst m] fun ω : Ω => (ω, y₀) := by
    intro s ⟨A, hA, hs⟩
    rw [← hs]
    exact hA
  exact (hg.measurable.comp hi).stronglyMeasurable

/-- The integral over the second factor of a function of the first factor. -/
lemma integral_snd_comp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Ω → E)
    (ω : Ω) : ∫ _ : Ω', f ω ∂P' = f ω := by
  rw [integral_const]
  simp

/-- If `F = f ∘ fst` almost everywhere under `P ⊗ P'`, then `∫ F(ω, ·) dP' = f ω` for `P`-almost
every `ω`. -/
lemma ae_integral_snd_eq_of_ae_eq_comp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {F : Ω × Ω' → E} {f : Ω → E} (h : F =ᵐ[P.prod P'] fun p => f p.1) :
    (fun ω => ∫ ω', F (ω, ω') ∂P') =ᵐ[P] f := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  rw [integral_congr_ae hω]
  exact integral_snd_comp_fst (P' := P') f ω

/-- Integrating out the second factor preserves almost everywhere equality. -/
lemma ae_integral_snd_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : Ω × Ω' → E} (h : F =ᵐ[P.prod P'] G) :
    (fun ω => ∫ ω', F (ω, ω') ∂P') =ᵐ[P] fun ω => ∫ ω', G (ω, ω') ∂P' := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  exact integral_congr_ae hω

/-- **Integrating out the second factor keeps adaptedness.** For `m ≤ m0`, if `F` is measurable for
the augmentation of the pullback `fst⁻¹ m` under `P ⊗ P'`, then `ω ↦ ∫ F(ω, ω') dP'(ω')` is
measurable for the augmentation of `m` under `P`. -/
lemma stronglyMeasurable_integral_snd_aug {F : Ω × Ω' → ℝ}
    (hF : StronglyMeasurable[aug (MeasurableSpace.comap Prod.fst m) mΠ PP] F) :
    StronglyMeasurable[aug m m0 P] fun ω => ∫ ω', F (ω, ω') ∂P' := by
  have hF0 : StronglyMeasurable F := hF.mono aug_le
  haveI : Nonempty Ω' := nonempty_of_isProbabilityMeasure P'
  obtain ⟨g, hg, hFg⟩ := aestronglyMeasurable_of_stronglyMeasurable_aug hF
  obtain ⟨h, hh, hgh⟩ := stronglyMeasurable_comap_fst_eq hg
  refine stronglyMeasurable_aug_of_ae_eq hF0.integral_prod_right' hh ?_
  refine ae_integral_snd_eq_of_ae_eq_comp_fst ?_
  filter_upwards [hFg] with p hp
  rw [hp, hgh p]

/-- Tonelli on `(Ω × Ω') × ℝ`: `∫_{Ω × Ω'} ∫ F ds = ∫_Ω ∫ ∫_{Ω'} F ds` for `F ≥ 0` measurable. -/
lemma lintegral_prod_swap_snd {ν : Measure ℝ} [SFinite ν] {F : Ω × Ω' → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p, ∫⁻ s, F p s ∂ν ∂(P.prod P') = ∫⁻ ω, ∫⁻ s, ∫⁻ ω', F (ω, ω') s ∂P' ∂ν ∂P := by
  rw [lintegral_prod (fun p => ∫⁻ s, F p s ∂ν) hF.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun ω => ?_
  refine lintegral_lintegral_swap ?_
  have : Measurable fun q : Ω' × ℝ => F (ω, q.1) q.2 :=
    hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact this.aemeasurable

/-- If `𝔼_{P ⊗ P'} ∫ |F|² ds < ∞`, then for `P`-almost every `ω` and almost every `s`, the section
`F((ω, ·), s)` is integrable. -/
lemma ae_ae_integrable_snd {ν : Measure ℝ} [SFinite ν] {F : Ω × Ω' → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hfin : ∫⁻ p, ∫⁻ s, (‖F p s‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂(P.prod P') ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂ν, Integrable (fun ω' => F (ω, ω') s) P' := by
  have hm : Measurable (Function.uncurry fun p s => (‖F p s‖₊ : ℝ≥0∞) ^ 2) :=
    (measurable_coe_nnreal_ennreal.comp (measurable_nnnorm.comp hF)).pow_const 2
  rw [lintegral_prod_swap_snd hm] at hfin
  have hm1 : Measurable fun ω => ∫⁻ s, ∫⁻ ω', (‖F (ω, ω') s‖₊ : ℝ≥0∞) ^ 2 ∂P' ∂ν := by
    have h2 : Measurable fun q : (Ω × ℝ) × Ω' => (‖F (q.1.1, q.2) q.1.2‖₊ : ℝ≥0∞) ^ 2 :=
      hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    have h3 := h2.lintegral_prod_right' (ν := P')
    exact Measurable.lintegral_prod_right' (ν := ν) (f := fun q : Ω × ℝ =>
      ∫⁻ ω', (‖F (q.1, ω') q.2‖₊ : ℝ≥0∞) ^ 2 ∂P') h3
  filter_upwards [ae_lt_top hm1 hfin] with ω hω
  have hm2 : Measurable fun s => ∫⁻ ω', (‖F (ω, ω') s‖₊ : ℝ≥0∞) ^ 2 ∂P' := by
    have h2 : Measurable fun q : ℝ × Ω' => (‖F (ω, q.2) q.1‖₊ : ℝ≥0∞) ^ 2 :=
      hm.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    exact h2.lintegral_prod_right' (ν := P')
  filter_upwards [ae_lt_top hm2 hω.ne] with s hs
  have hsm : Measurable fun ω' => F (ω, ω') s :=
    hF.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hmem : MemLp (fun ω' => F (ω, ω') s) 2 P' := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    have := (LevyStochCalc.Brownian.Ito.eLpNorm_sq_eq_lintegral P' fun ω' => F (ω, ω') s)
    rw [← this] at hs
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h] at hs
    simp at hs
  exact hmem.integrable one_le_two

end Average



end MVFBSDE

namespace LevyStochCalc.Brownian.Ito.SimplePredictable

open MeasureTheory Filter

variable {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'}
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {T₀ : ℝ}

/-- A step integrand on `Ω × Ω'` with its coefficients integrated over the second factor. -/
def avgSnd (G : SimplePredictable (Ω × Ω') T₀) (P' : Measure Ω') [IsProbabilityMeasure P'] :
    SimplePredictable Ω T₀ where
  N := G.N
  partition := G.partition
  partition_zero := G.partition_zero
  partition_le_T := G.partition_le_T
  partition_strictMono := G.partition_strictMono
  ξ i ω := ∫ ω', G.ξ i (ω, ω') ∂P'
  ξ_bounded i := by
    obtain ⟨M, hM⟩ := G.ξ_bounded i
    refine ⟨M, fun ω => ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := P') (C := M)
      (f := fun ω' => G.ξ i (ω, ω')) (Eventually.of_forall fun ω' => hM (ω, ω'))
    simpa using h
  ξ_measurable i := (G.ξ_measurable i).stronglyMeasurable.integral_prod_right'.measurable

lemma integrable_ξ_snd (G : SimplePredictable (Ω × Ω') T₀) (i : Fin G.N) (ω : Ω) :
    Integrable (fun ω' => G.ξ i (ω, ω')) P' := by
  obtain ⟨M, hM⟩ := G.ξ_bounded i
  exact Integrable.of_bound ((G.ξ_measurable i).comp measurable_prodMk_left).aestronglyMeasurable
    M (Eventually.of_forall fun ω' => hM (ω, ω'))

lemma integrable_eval_snd (G : SimplePredictable (Ω × Ω') T₀) (s : ℝ) (ω : Ω) :
    Integrable (fun ω' => G.eval s (ω, ω')) P' := by
  unfold SimplePredictable.eval
  refine integrable_finsetSum _ fun i _ => ?_
  split_ifs
  · exact G.integrable_ξ_snd i ω
  · exact integrable_zero _ _ _

lemma avgSnd_eval (G : SimplePredictable (Ω × Ω') T₀) (s : ℝ) (ω : Ω) :
    (G.avgSnd P').eval s ω = ∫ ω', G.eval s (ω, ω') ∂P' := by
  change ∑ i : Fin G.N, (if G.partition i.castSucc < s ∧ s ≤ G.partition i.succ then
    ∫ ω', G.ξ i (ω, ω') ∂P' else 0) = ∫ ω', ∑ i : Fin G.N,
      (if G.partition i.castSucc < s ∧ s ≤ G.partition i.succ then G.ξ i (ω, ω') else 0) ∂P'
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · simp
  · split_ifs
    · exact G.integrable_ξ_snd i ω
    · exact integrable_zero _ _ _

end LevyStochCalc.Brownian.Ito.SimplePredictable
