/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57SomeGrowth

/-!
# Two cells away from a cluster of points

For the indicator basis of `K ≥ 5` functions on `[0, 2]` (Section 5.1 of arXiv v3), and any
point `c`, there are two distinct cells, on either side of one boundary `β`, each containing an
open interval and both disjoint from the ball of radius `1/4` about `c`: the two lowest cells if
`c ≥ 1`, the two highest otherwise.

* `cellSet`, `indicatorBasis_eq_cell`: the cell of each basis function.
* `exists_two_cells`: the two cells.
* `weightField_update`, `weightField_update_two`: changing one or two weights changes the field
  by the corresponding multiples of the basis functions.
-/

noncomputable section

open Set

namespace MVFBSDE.Acceptance

open PaperSpec

/-- The cell of the `k`-th function of the indicator basis on `[0, 2]`. -/
def cellSet (K : ℕ) (k : Fin K) : Set ℝ :=
  if (k : ℕ) = 0 then Iio 0
  else if (k : ℕ) = K - 1 then Ici 2
  else Ico (0 + (2 - 0) * (((k : ℕ) : ℝ) - 1) / ((K : ℝ) - 2))
    (0 + (2 - 0) * ((k : ℕ) : ℝ) / ((K : ℝ) - 2))

lemma indicatorBasis_eq_cell (K : ℕ) (k : Fin K) :
    indicatorBasis 0 2 K k = (cellSet K k).indicator 1 := by
  unfold indicatorBasis cellSet
  split_ifs <;> rfl

lemma measurableSet_cellSet (K : ℕ) (k : Fin K) : MeasurableSet (cellSet K k) := by
  unfold cellSet
  split_ifs
  · exact measurableSet_Iio
  · exact measurableSet_Ici
  · exact measurableSet_Ico

/-- Two distinct cells on either side of a boundary `β`, each containing an open interval, and
both disjoint from the ball of radius `1/4` about `c`. -/
lemma exists_two_cells {K : ℕ} (hK : 5 ≤ K) (c : ℝ) :
    ∃ k₁ k₂ : Fin K, k₁ ≠ k₂ ∧ ∃ β : ℝ, cellSet K k₁ ⊆ Iio β ∧ cellSet K k₂ ⊆ Ici β ∧
      (∃ u v, u < v ∧ Ioo u v ⊆ cellSet K k₁) ∧ (∃ u v, u < v ∧ Ioo u v ⊆ cellSet K k₂) ∧
      ∀ x, |x - c| < 1 / 4 → x ∉ cellSet K k₁ ∧ x ∉ cellSet K k₂ := by
  have hK2 : (3 : ℝ) ≤ (K : ℝ) - 2 := by
    have : (5 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hKpos : (0 : ℝ) < (K : ℝ) - 2 := by linarith
  have hw : 2 / ((K : ℝ) - 2) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK2
  have hw0 : 0 < 2 / ((K : ℝ) - 2) := by positivity
  rcases le_or_gt 1 c with hc | hc
  · -- the two lowest cells
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simpa using congrArg Fin.val h, 0, ?_⟩
    have e0 : cellSet K ⟨0, by omega⟩ = Iio 0 := by simp [cellSet]
    have e1 : cellSet K ⟨1, by omega⟩ = Ico 0 (2 / ((K : ℝ) - 2)) := by
      simp only [cellSet]
      rw [if_neg (show ¬ ((1 : ℕ) = 0) by omega), if_neg (show ¬ ((1 : ℕ) = K - 1) by omega)]
      congr 1 <;> push_cast <;> ring
    rw [e0, e1]
    refine ⟨subset_rfl, fun x hx => hx.1, ⟨-1, 0, by norm_num, Ioo_subset_Iio_self⟩,
      ⟨0, 2 / ((K : ℝ) - 2), hw0, Ioo_subset_Ico_self⟩, fun x hx => ?_⟩
    have := (abs_lt.1 hx).1
    exact ⟨fun h => by simp at h; linarith, fun h => by linarith [h.2]⟩
  · -- the two highest cells
    refine ⟨⟨K - 2, by omega⟩, ⟨K - 1, by omega⟩, fun h => by
      have := congrArg Fin.val h; simp at this; omega, 2, ?_⟩
    have e1 : cellSet K ⟨K - 1, by omega⟩ = Ici 2 := by
      simp only [cellSet]
      rw [if_neg (show ¬ (K - 1 = 0) by omega)]
      simp
    have e0 : cellSet K ⟨K - 2, by omega⟩ = Ico (2 - 2 / ((K : ℝ) - 2)) 2 := by
      simp only [cellSet]
      rw [if_neg (show ¬ (K - 2 = 0) by omega), if_neg (show ¬ (K - 2 = K - 1) by omega)]
      have hc2 : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hc2]
      congr 1
      · field_simp; ring
      · field_simp; ring
    rw [e0, e1]
    refine ⟨fun x hx => hx.2, subset_rfl, ⟨2 - 2 / ((K : ℝ) - 2), 2, by linarith,
      Ioo_subset_Ico_self⟩, ⟨2, 3, by norm_num, fun x hx => le_of_lt hx.1⟩, fun x hx => ?_⟩
    have := (abs_lt.1 hx).2
    exact ⟨fun h => by linarith [h.1], fun h => by simp at h; linarith⟩

/-- Changing the weight `k` to `M` adds `(M - v_k) γ_k` to the field. -/
lemma weightField_update {K : ℕ} (γ : Fin K → ℝ → ℝ) (v : Fin K → ℝ) (k : Fin K) (M x : ℝ) :
    weightField γ (Function.update v k M) x = weightField γ v x + (M - v k) * γ k x := by
  unfold weightField
  have : ∀ j, Function.update v k M j * γ j x
      = v j * γ j x + (if j = k then (M - v k) * γ k x else 0) := fun j => by
    by_cases hj : j = k
    · subst hj; simp only [Function.update_self, if_true]; ring
    · simp [hj]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma weightField_update_two {K : ℕ} (γ : Fin K → ℝ → ℝ) (v : Fin K → ℝ) {k₁ k₂ : Fin K}
    (hk : k₁ ≠ k₂) (M₁ M₂ x : ℝ) :
    weightField γ (Function.update (Function.update v k₁ M₁) k₂ M₂) x
      = weightField γ v x + (M₁ - v k₁) * γ k₁ x + (M₂ - v k₂) * γ k₂ x := by
  rw [weightField_update, weightField_update, Function.update_of_ne hk.symm]

end MVFBSDE.Acceptance
