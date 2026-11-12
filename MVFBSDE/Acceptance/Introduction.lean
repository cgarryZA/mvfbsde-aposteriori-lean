/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Coupling
import MVFBSDE.PaperSpec.Introduction

/-!
# Proofs of the statements of the Introduction

Each theorem has exactly a proposition of `MVFBSDE.PaperSpec` as its type.
-/

namespace MVFBSDE.Acceptance

open MeasureTheory
open scoped ENNReal

theorem w2_coupling_bound : PaperSpec.w2_coupling_bound := by
  intro n μ₁ _ μ₂ _ Ω _ P _ X₁ X₂ h₁ h₂ hl₁ hl₂
  subst hl₁ hl₂
  exact wasserstein2_law_sq_le h₁.aemeasurable h₂.aemeasurable

/-- The hypotheses of the coupling bound hold together under the fair coin on `Bool`, with
`X₁` the indicator of `true` in `ℝ¹` and `X₂ = 0`, two different random vectors. -/
theorem w2_coupling_bound_hypotheses :
    let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    let X₁ : Bool → Vec 1 := fun b => if b then EuclideanSpace.single 0 1 else 0
    let X₂ : Bool → Vec 1 := fun _ => 0
    IsProbabilityMeasure P ∧ Measurable X₁ ∧ Measurable X₂ ∧
      law P X₁ ∈ P2 (Vec 1) ∧ law P X₂ ∈ P2 (Vec 1) ∧ X₁ ≠ X₂ := by
  intro P X₁ X₂
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hm : ∀ X : Bool → Vec 1, Measurable X := fun X => measurable_of_finite X
  have hL : ∀ X : Bool → Vec 1, MemLp X 2 P := fun X =>
    MemLp.of_bound (hm X).aestronglyMeasurable (‖X true‖ + ‖X false‖)
      (ae_of_all _ fun b => by
        cases b
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨hP, hm _, hm _, law_mem_P2 (hL _), law_mem_P2 (hL _), fun h => ?_⟩
  have := congrArg (fun v : Vec 1 => v 0) (congrFun h true)
  simp [X₁, X₂] at this

end MVFBSDE.Acceptance
