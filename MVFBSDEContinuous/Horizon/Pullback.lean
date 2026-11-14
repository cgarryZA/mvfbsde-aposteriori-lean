/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Wasserstein
import LevyStochCalc.Probability.Augmentation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random variables of the first factor of a product space

On `Ω × Ω'` with the product `P ⊗ P'` of probability measures, a random variable `f` on `Ω`
read on the first factor, `p ↦ f p.1`, keeps its expectations, its law, its integrability and its
almost sure properties; and its conditional expectation given the augmentation of a pulled-back
σ-algebra `m` is the conditional expectation of `f` given the augmentation of `m`, read on the
first factor.

* `lintegral_comp_fst`, `ae_comp_fst_iff`, `law_comp_fst`, `memLp_comp_fst_iff`.
* `comap_fst_aug_le`: the pullback of the augmentation of `m` lies in the augmentation of the
  pullback of `m`.
* `condExp_comp_fst`: `𝔼[f ∘ fst | aug (fst⁻¹ m)] = 𝔼[f | aug m] ∘ fst` almost surely.
-/

noncomputable section

open MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open scoped ENNReal symmDiff

namespace MVFBSDE

namespace Bridges

set_option linter.unusedSectionVars false

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

local notation "PP" => @Measure.prod Ω Ω' m0 m0' P P'
local notation "mΠ" => @Prod.instMeasurableSpace Ω Ω' m0 m0'

lemma map_fst_prod_eq : (P.prod P').map Prod.fst = P := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma measurePreserving_fst' : MeasurePreserving (Prod.fst : Ω × Ω' → Ω) (P.prod P') P :=
  measurePreserving_fst

/-- The expectation of a function of the first factor. -/
lemma lintegral_comp_fst (F : Ω → ℝ≥0∞) : ∫⁻ p, F p.1 ∂(P.prod P') = ∫⁻ ω, F ω ∂P := by
  refine le_antisymm ((lintegral_prod_le _).trans_eq ?_) ?_
  · simp [lintegral_const, measure_univ]
  · calc ∫⁻ ω, F ω ∂P = ∫⁻ ω, F ω ∂(P.prod P').map Prod.fst := by rw [map_fst_prod_eq]
      _ ≤ _ := lintegral_map_le F Prod.fst

lemma preimage_fst_eq_prod (s : Set Ω) : (Prod.fst ⁻¹' s : Set (Ω × Ω')) = s ×ˢ Set.univ := by
  ext p; simp

lemma measure_preimage_fst (s : Set Ω) : (P.prod P') (Prod.fst ⁻¹' s) = P s := by
  rw [preimage_fst_eq_prod, Measure.prod_prod, measure_univ, mul_one]

/-- An almost sure property of the first factor. -/
lemma ae_comp_fst_iff {q : Ω → Prop} : (∀ᵐ p ∂(P.prod P'), q p.1) ↔ ∀ᵐ ω ∂P, q ω := by
  rw [ae_iff, ae_iff]
  have : {p : Ω × Ω' | ¬ q p.1} = Prod.fst ⁻¹' {ω | ¬ q ω} := rfl
  rw [this, measure_preimage_fst]

lemma ae_eq_comp_fst_iff {E : Type*} {f g : Ω → E} :
    ((fun p : Ω × Ω' => f p.1) =ᵐ[P.prod P'] fun p => g p.1) ↔ f =ᵐ[P] g :=
  ae_comp_fst_iff (q := fun ω => f ω = g ω)

lemma ae_eq_comp_fst {E : Type*} {f g : Ω → E} (h : f =ᵐ[P] g) :
    (fun p : Ω × Ω' => f p.1) =ᵐ[P.prod P'] fun p => g p.1 :=
  (ae_eq_comp_fst_iff (P' := P')).2 h

/-- The law of a random variable of the first factor. -/
lemma law_comp_fst {E : Type*} [MeasurableSpace E] {f : Ω → E} (hf : AEMeasurable f P) :
    law (P.prod P') (fun p : Ω × Ω' => f p.1) = law P f := by
  unfold law
  change (P.prod P').map (f ∘ Prod.fst) = _
  have hf' : AEMeasurable f ((P.prod P').map Prod.fst) := by rwa [map_fst_prod_eq]
  rw [← AEMeasurable.map_map_of_aemeasurable hf' measurable_fst.aemeasurable,
    map_fst_prod_eq]

lemma memLp_comp_fst_iff {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) {p : ℝ≥0∞} :
    MemLp (fun q : Ω × Ω' => f q.1) p (P.prod P') ↔ MemLp f p P := by
  have hf' : AEStronglyMeasurable f ((P.prod P').map Prod.fst) := by rwa [map_fst_prod_eq]
  rw [← map_fst_prod_eq (P := P) (P' := P')] at ⊢
  conv_rhs => rw [memLp_map_measure_iff hf' measurable_fst.aemeasurable]
  rw [map_fst_prod_eq]
  rfl

lemma integrable_comp_fst_iff {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) :
    Integrable (fun q : Ω × Ω' => f q.1) (P.prod P') ↔ Integrable f P := by
  simp_rw [← memLp_one_iff_integrable]
  exact memLp_comp_fst_iff hf

/-- The pullback of the augmentation of `m` lies in the augmentation of the pullback of `m`. -/
lemma comap_fst_aug_le :
    MeasurableSpace.comap Prod.fst (aug m m0 P) ≤
      aug (MeasurableSpace.comap Prod.fst m) mΠ PP := by
  rintro s ⟨A, ⟨hA, B, hB, hAB⟩, rfl⟩
  refine ⟨measurable_fst hA, Prod.fst ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
  rw [← Set.preimage_symmDiff, measure_preimage_fst, hAB]

lemma stronglyMeasurable_comp_fst {E : Type*} [TopologicalSpace E]
    {f : Ω → E} (hf : StronglyMeasurable[aug m m0 P] f) :
    StronglyMeasurable[aug (MeasurableSpace.comap Prod.fst m) mΠ PP]
      fun p : Ω × Ω' => f p.1 :=
  (hf.comp_measurable (comap_measurable Prod.fst)).mono comap_fst_aug_le

/-- A set of the augmentation of the pullback of `m` is almost everywhere the preimage of a set
of `m`. -/
lemma exists_preimage_of_measurableSet_aug {s : Set (Ω × Ω')}
    (hs : MeasurableSet[aug (MeasurableSpace.comap Prod.fst m) mΠ PP] s) :
    ∃ B, MeasurableSet[m] B ∧ s =ᵐ[P.prod P'] Prod.fst ⁻¹' B := by
  obtain ⟨-, _, ⟨B, hB, rfl⟩, h⟩ := hs
  exact ⟨B, hB, measure_symmDiff_eq_zero_iff.1 h⟩

lemma setIntegral_preimage_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set Ω} (hB : MeasurableSet B) (F : Ω → E) :
    ∫ p in Prod.fst ⁻¹' B, F p.1 ∂PP = ∫ ω in B, F ω ∂P := by
  rw [← integral_indicator (measurable_fst hB), ← integral_indicator hB]
  have : (Prod.fst ⁻¹' B).indicator (fun p : Ω × Ω' => F p.1) =
      fun p => B.indicator F p.1 := by
    funext p; by_cases h : p.1 ∈ B <;> simp [h]
  rw [this, integral_fun_fst]
  simp

/-- **Conditional expectation of a random variable of the first factor.** For `m ≤ m0` and `f`
almost everywhere strongly measurable, `𝔼[f ∘ fst | aug (fst⁻¹ m)] = 𝔼[f | aug m] ∘ fst` almost
surely under `P ⊗ P'`. -/
theorem condExp_comp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m0) {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    PP[fun p => f p.1 | aug (MeasurableSpace.comap Prod.fst m) mΠ PP]
      =ᵐ[P.prod P'] fun p => P[f | aug m m0 P] p.1 := by
  have hle : aug (MeasurableSpace.comap Prod.fst m) mΠ PP ≤
      (mΠ : MeasurableSpace (Ω × Ω')) := aug_le
  have hle0 : aug m m0 P ≤ m0 := aug_le
  by_cases hfi : Integrable f P
  · have hfi' : Integrable (fun p : Ω × Ω' => f p.1) PP :=
      (integrable_comp_fst_iff hf).2 hfi
    have hgi : Integrable (fun p : Ω × Ω' => P[f | aug m m0 P] p.1) PP :=
      (integrable_comp_fst_iff integrable_condExp.1).2 integrable_condExp
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hfi' (fun s _ _ => hgi.integrableOn)
      (fun s hs _ => ?_) (stronglyMeasurable_comp_fst
        stronglyMeasurable_condExp).aestronglyMeasurable).symm
    obtain ⟨B, hB, hsB⟩ := exists_preimage_of_measurableSet_aug hs
    rw [setIntegral_congr_set hsB, setIntegral_congr_set hsB,
      setIntegral_preimage_fst (hm _ hB), setIntegral_preimage_fst (hm _ hB),
      setIntegral_condExp hle0 hfi (le_aug hm _ hB)]
  · have hfi' : ¬ Integrable (fun p : Ω × Ω' => f p.1) PP :=
      fun h => hfi ((integrable_comp_fst_iff hf).1 h)
    rw [condExp_of_not_integrable hfi', condExp_of_not_integrable hfi]
    rfl

end Bridges

end MVFBSDE
