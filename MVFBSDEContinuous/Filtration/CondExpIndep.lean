/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.Augmentation
import LevyStochCalc.Probability.IndepJoin
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Conditioning on an independent σ-algebra, and augmentation

* `MVFBSDE.condExp_sup_eq_of_indep`: if `m₁ ≤ 𝓜` and `𝓜` is independent of `m₂`, then for an
  integrable `𝓜`-measurable `f`, `𝔼[f | m₁ ⊔ m₂] = 𝔼[f | m₁]` almost surely.
* `MVFBSDE.measurableSet_aug_of_indep`: under the same hypotheses, a set of `𝓜` that differs
  from a set of `m₁ ⊔ m₂` by a null set differs from a set of `m₁` by a null set.
-/

noncomputable section

open MeasureTheory ProbabilityTheory LevyStochCalc.Probability

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The integral of an `𝓜`-measurable function over a set of a σ-algebra independent of `𝓜`
factorises: `∫_B F = P(B) ∫ F`. -/
lemma setIntegral_eq_measureReal_mul_of_indep {𝓜 m₂ : MeasurableSpace Ω} (h𝓜 : 𝓜 ≤ m0)
    (hm₂ : m₂ ≤ m0) (hind : Indep 𝓜 m₂ P) {F : Ω → ℝ} (hF : StronglyMeasurable[𝓜] F)
    {B : Set Ω} (hB : MeasurableSet[m₂] B) :
    ∫ x in B, F x ∂P = P.real B * ∫ x, F x ∂P := by
  rw [← integral_indicator (hm₂ _ hB)]
  have hfun : B.indicator F = fun x => B.indicator (fun _ => (1 : ℝ)) x * F x := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  have hI : StronglyMeasurable[m₂] (B.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hB
  have hindF : IndepFun (B.indicator fun _ => (1 : ℝ)) F P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm
      hI.measurable.comap_le) hF.measurable.comap_le
  rw [hfun, hindF.integral_fun_mul_eq_mul_integral
    (hI.mono hm₂).aestronglyMeasurable (hF.mono h𝓜).aestronglyMeasurable,
    integral_indicator_const _ (hm₂ _ hB)]
  simp

/-- **Conditioning on an independent σ-algebra.** If `m₁ ≤ 𝓜` and `𝓜` is independent of
`m₂`, then `𝔼[f | m₁ ⊔ m₂] = 𝔼[f | m₁]` for every integrable `𝓜`-measurable `f`. -/
theorem condExp_sup_eq_of_indep {𝓜 m₁ m₂ : MeasurableSpace Ω} (h𝓜 : 𝓜 ≤ m0)
    (hm₂ : m₂ ≤ m0) (h₁ : m₁ ≤ 𝓜) (hind : Indep 𝓜 m₂ P) {f : Ω → ℝ}
    (hf : StronglyMeasurable[𝓜] f) (hfi : Integrable f P) :
    P[f | m₁ ⊔ m₂] =ᵐ[P] P[f | m₁] := by
  have hm₁ : m₁ ≤ m0 := h₁.trans h𝓜
  have hle : m₁ ⊔ m₂ ≤ m0 := sup_le hm₁ hm₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hfi
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    ((stronglyMeasurable_condExp.mono le_sup_left).aestronglyMeasurable)).symm
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => ∫ x in s, (P[f | m₁]) x ∂P = ∫ x in s, f x ∂P)
    (sup_eq_generateFrom_interSets (m₁ := m₁) (m₂ := m₂)) isPiSystem_interSets
    (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [Set.inter_comm, ← setIntegral_indicator (hm₁ _ ha),
      ← setIntegral_indicator (hm₁ _ ha),
      setIntegral_eq_measureReal_mul_of_indep h𝓜 hm₂ hind
        ((stronglyMeasurable_condExp.indicator ha).mono h₁) hb,
      setIntegral_eq_measureReal_mul_of_indep h𝓜 hm₂ hind (hf.indicator (h₁ _ ha)) hb,
      integral_indicator (hm₁ _ ha), integral_indicator (hm₁ _ ha),
      setIntegral_condExp hm₁ hfi ha]
  · intro t ht h
    have h1 := integral_add_compl (hle _ ht) (integrable_condExp (μ := P) (m := m₁) (f := f))
    have h2 := integral_add_compl (hle _ ht) hfi
    rw [integral_condExp hm₁] at h1
    change ∫ x in t, (P[f | m₁]) x ∂P = ∫ x in t, f x ∂P at h
    linarith
  · intro F hd hFm h
    rw [integral_iUnion (fun i => hle _ (hFm i)) hd integrable_condExp.integrableOn,
      integral_iUnion (fun i => hle _ (hFm i)) hd hfi.integrableOn]
    exact tsum_congr h

/-- If `m₁ ≤ 𝓜` and `𝓜` is independent of `m₂`, a set of `𝓜` in the augmentation of
`m₁ ⊔ m₂` is in the augmentation of `m₁`. -/
theorem measurableSet_aug_of_indep {𝓜 m₁ m₂ : MeasurableSpace Ω} (h𝓜 : 𝓜 ≤ m0)
    (hm₂ : m₂ ≤ m0) (h₁ : m₁ ≤ 𝓜) (hind : Indep 𝓜 m₂ P) {A : Set Ω}
    (hA𝓜 : MeasurableSet[𝓜] A) (hA : MeasurableSet[aug (m₁ ⊔ m₂) m0 P] A) :
    MeasurableSet[aug m₁ m0 P] A := by
  have hm₁ : m₁ ≤ m0 := h₁.trans h𝓜
  have hle : m₁ ⊔ m₂ ≤ m0 := sup_le hm₁ hm₂
  obtain ⟨hA0, B, hB, hAB⟩ := hA
  set f : Ω → ℝ := A.indicator fun _ => 1 with hfdef
  have hfi : Integrable f P := (integrable_const (1 : ℝ)).indicator hA0
  have hfB : f =ᵐ[P] B.indicator fun _ => (1 : ℝ) := by
    have hae : A =ᵐ[P] B := measure_symmDiff_eq_zero_iff.mp hAB
    filter_upwards [hae] with x hx
    have hx' : x ∈ A ↔ x ∈ B := iff_of_eq hx
    by_cases h : x ∈ B <;> simp [hfdef, Set.indicator, hx', h]
  -- `𝔼[f | m₁ ⊔ m₂] = f`, since `f` is a.e. equal to an `m₁ ⊔ m₂`-measurable function.
  have h1 : P[f | m₁ ⊔ m₂] =ᵐ[P] f := by
    refine (condExp_congr_ae hfB).trans ?_
    rw [condExp_of_stronglyMeasurable hle (stronglyMeasurable_const.indicator hB)
      ((integrable_const (1 : ℝ)).indicator (hle _ hB))]
    exact hfB.symm
  have h2 : f =ᵐ[P] P[f | m₁] :=
    h1.symm.trans (condExp_sup_eq_of_indep h𝓜 hm₂ h₁ hind
      (stronglyMeasurable_const.indicator hA𝓜) hfi)
  set g := P[f | m₁]
  have hg : StronglyMeasurable[m₁] g := stronglyMeasurable_condExp
  refine ⟨hA0, {x | g x = 1}, hg.measurable (measurableSet_singleton 1), ?_⟩
  refine measure_mono_null (fun x hx => ?_) (ae_iff.mp h2)
  change ¬ f x = g x
  intro hxe
  rcases Set.mem_symmDiff.1 hx with ⟨hxA, hxg⟩ | ⟨hxg, hxA⟩
  · apply hxg
    change g x = 1
    rw [← hxe, hfdef, Set.indicator_of_mem hxA]
  · apply hxA
    change g x = 1 at hxg
    by_contra hxA'
    rw [hfdef, Set.indicator_of_notMem hxA'] at hxe
    rw [hxg] at hxe
    norm_num at hxe

end MVFBSDE
