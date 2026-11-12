/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.ODE.DiscreteGronwall
import MVFBSDE.PaperSpec.AppendixA

/-!
# Proofs of the statements of Appendix A

Each theorem has exactly a proposition of `MVFBSDE.PaperSpec` as its type.
-/

namespace MVFBSDE.Acceptance

open Finset

theorem lemma_gronwall : PaperSpec.lemma_gronwall := by
  intro y g c _ hg hc hy n k hk
  obtain ⟨-, hkn⟩ := mem_Icc.mp hk
  set S : ℕ → ℝ := fun m => c + ∑ j ∈ range m, g j * y j with hS
  have hstep : ∀ m ≥ 0, S (m + 1) ≤ (1 + g m) * S m + 0 := by
    intro m _
    have := mul_le_mul_of_nonneg_left (hy m) (hg m)
    simp only [hS, sum_range_succ]
    nlinarith
  have hSk : S k ≤ c * Real.exp (∑ j ∈ range k, g j) := by
    have h := discrete_gronwall (u := S) (c := g) (b := fun _ => 0) (n₀ := 0)
      (by simpa [hS] using hc) hstep (fun m _ => hg m) (fun _ _ => le_rfl) (Nat.zero_le k)
    simpa [hS, ← range_eq_Ico] using h
  have hsum : ∑ j ∈ range k, g j ≤ ∑ j ∈ range n, g j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hkn) (fun j _ _ => hg j)
  calc y k ≤ S k := hy k
    _ ≤ c * Real.exp (∑ j ∈ range k, g j) := hSk
    _ ≤ c * Real.exp (∑ j ∈ range n, g j) := by gcongr

/-- The hypotheses of Lemma A.1 hold at `y n = 2 ^ n`, `g n = 1`, `c = 1`, with equality in
the recursive bound at every `n`. -/
theorem lemma_gronwall_hypotheses :
    (∀ n, (0 : ℝ) ≤ 2 ^ n) ∧ (∀ _ : ℕ, (0 : ℝ) ≤ 1) ∧ (0 : ℝ) ≤ 1 ∧
      (∀ n, (2 : ℝ) ^ n ≤ 1 + ∑ k ∈ range n, (1 : ℝ) * 2 ^ k) := by
  refine ⟨fun n => by positivity, fun _ => zero_le_one, zero_le_one, fun n => ?_⟩
  have h : ∀ m, 1 + ∑ k ∈ range m, (1 : ℝ) * 2 ^ k = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ← add_assoc, ih, pow_succ]; ring
  exact (h n).ge

end MVFBSDE.Acceptance
