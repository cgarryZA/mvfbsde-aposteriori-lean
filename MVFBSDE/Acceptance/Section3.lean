/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section3

/-!
# Proofs of the statements of Section 3

Each theorem has exactly a proposition of `MVFBSDE.PaperSpec` as its type.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

theorem error_law_Theta_bar_bwd_imp : PaperSpec.error_law_Theta_bar_bwd_imp := by
  intro n m d _ _ _ T _ Ω m0 P _ 𝓕 ξ₀ gen G α β₁ β₂ L _ N _ W _ û hû
  set v := û.auxiliary P T N gen W with hv
  -- the auxiliary processes as sums of their increments
  have hX : ∀ i : Fin N, ∀ ω, v.X i.succ ω = û.X 0 ω + ∑ j ∈ Finset.Iic i,
      (stepSize T N • gen.b ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
        + Mat.mulVec (gen.σ ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))) (increment W j ω)) := by
    intro i ω
    have h := Fin.sum_Iic_sub i (fun k => v.X k ω)
    have h0 : v.X 0 ω = û.X 0 ω := by simp [hv, Tuple.auxiliary]
    rw [h0] at h
    rw [eq_add_of_sub_eq' h.symm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp [hv, Tuple.auxiliary]
  have hY : ∀ i : Fin N, ∀ ω, v.Y i.succ ω = û.Y 0 ω + ∑ j ∈ Finset.Iic i,
      (-(stepSize T N • gen.f ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j)))
        + Mat.mulVec (û.Z j ω) (increment W j ω) + increment û.M j ω) := by
    intro i ω
    have h := Fin.sum_Iic_sub i (fun k => v.Y k ω)
    have h0 : v.Y 0 ω = û.Y 0 ω := by simp [hv, Tuple.auxiliary]
    rw [h0] at h
    rw [eq_add_of_sub_eq' h.symm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp [hv, Tuple.auxiliary]
  have hXterm : ∀ i : Fin N, (meanSq P fun ω => û.X i.succ ω - û.X 0 ω
      - ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.b ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
            + Mat.mulVec (gen.σ ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j)))
              (increment W j ω)))
      = meanSq P fun ω => û.X i.succ ω - v.X i.succ ω := by
    intro i
    congr 1
    funext ω
    rw [hX i ω]
    abel
  have hYterm : ∀ i : Fin N, (meanSq P fun ω => û.Y i.succ ω - û.Y 0 ω
      + ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.f ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
            - Mat.mulVec (û.Z j ω) (increment W j ω))
      - û.M i.succ ω)
      = meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω := by
    intro i
    unfold meanSq
    refine lintegral_congr_ae ?_
    filter_upwards [hû.M_zero] with ω hω
    have hM : ∑ j ∈ Finset.Iic i, increment û.M j ω = û.M i.succ ω - û.M 0 ω :=
      Fin.sum_Iic_sub i (fun k => û.M k ω)
    rw [hY i ω]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hM, hω, Pi.zero_apply]
    abel_nf
  simp only [estimator, hXterm, hYterm]

theorem estimator_reduces_to_intro : PaperSpec.estimator_reduces_to_intro := by
  intro n m d _ _ _ T _ Ω m0 P _ 𝓕 ξ₀ gen N _ W _ X Y Z _
  have hΔ : ∀ j : Fin N, gridTime T N (j.succ : ℕ) - gridTime T N (j : ℕ) = stepSize T N := by
    intro j
    simp only [gridTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  simp only [introEstimator, Fin.val_castSucc, hΔ]
  simp only [estimator, Tuple.ofTriple, sub_zero]

end MVFBSDE.Acceptance
