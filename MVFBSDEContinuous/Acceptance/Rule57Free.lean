/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5Rule57

/-!
# The weights of cells without samples are free

In the Picard iteration with least-squares regression of Section 5.1 (arXiv v3, lines
3400–3464) the losses of the last iteration see the decoupling fields only at the points of
its forward pass (5.4). So final weights that give the same fields at those points are again
final weights of the algorithm; for the indicator basis, the weight of a cell that holds no
point of the forward pass at time `t_i` may be replaced by any real number.

* `isPicardUpdate_of_agree`: a Picard update stays one when its new weights are replaced by
  weights with the same fields at the points of its forward pass.
* `isPicardIteration_of_agree`, `isOutput57_of_agree`: the same for the last update of a Picard
  iteration, and for the outputs `PaperSpec.IsOutput57` of the rule (5.7).
* `weightField_update_of_eq_zero`, `isOutput57_update`: the weight of a cell without points of
  the last forward pass at `t_i` can be set to any value.
-/

noncomputable section

namespace MVFBSDE.Acceptance

open PaperSpec

/-- Changing one weight of `a` does not change `a^* γ` at points where its basis function
vanishes. -/
lemma weightField_update_of_eq_zero {K : ℕ} (γ : Fin K → ℝ → ℝ) (a : Fin K → ℝ) (k : Fin K)
    (c x : ℝ) (hx : γ k x = 0) :
    weightField γ (Function.update a k c) x = weightField γ a x := by
  unfold weightField
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · subst hj; simp [hx]
  · simp [Function.update_of_ne hj]

/-- A Picard update stays one when its new weights `(α, β)` are replaced by weights `(α', β')`
whose fields agree with theirs at the points `X^λ_i`, `i < N`, of its forward pass. -/
theorem isPicardUpdate_of_agree {cα s x0 cx h cg T : ℝ} {N K Λ : ℕ} {γ : Fin K → ℝ → ℝ}
    {αprev : Fin N → Fin K → ℝ} {dW : Fin N → Fin Λ → ℝ} {αnew βnew : Fin N → Fin K → ℝ}
    (hup : IsPicardUpdate cα s x0 cx h cg T N K Λ γ αprev dW αnew βnew)
    (αnew' βnew' : Fin N → Fin K → ℝ)
    (hα : ∀ (i : Fin N) (l : Fin Λ),
      weightField γ (αnew' i)
          (picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW i.castSucc l)
        = weightField γ (αnew i)
          (picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW i.castSucc l))
    (hβ : ∀ (i : Fin N) (l : Fin Λ),
      weightField γ (βnew' i)
          (picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW i.castSucc l)
        = weightField γ (βnew i)
          (picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW i.castSucc l)) :
    IsPicardUpdate cα s x0 cx h cg T N K Λ γ αprev dW αnew' βnew' := by
  set X := picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW with hX
  have hy : ∀ (m : Fin (N + 1)) (l : Fin Λ),
      extendedField cg (fun j => weightField γ (αnew' j)) m (X m l)
        = extendedField cg (fun j => weightField γ (αnew j)) m (X m l) := by
    intro m l
    cases m using Fin.lastCases with
    | last => simp [extendedField]
    | cast j => simpa [extendedField] using hα j l
  constructor
  · intro i β
    have h1 := hup.z_argmin i β
    simp only [← hX] at h1 ⊢
    simp only [hy, hβ]
    exact h1
  · intro i a
    have h1 := hup.y_argmin i a
    simp only [← hX] at h1 ⊢
    simp only [hy, hα]
    exact h1

/-- In a Picard iteration with `P ≥ 1` steps, the final weights `(α^P, β^P)` may be replaced by
weights whose fields agree with theirs at the points of the last forward pass; the iteration
with the replaced final weights is again a Picard iteration with the same initial weights. -/
theorem isPicardIteration_of_agree {cα s x0 cx h cg T : ℝ} {N K Λ n : ℕ} {γ : Fin K → ℝ → ℝ}
    {α β : Fin (n + 1 + 1) → Fin N → Fin K → ℝ} {dW : Fin (n + 1) → Fin N → Fin Λ → ℝ}
    (hit : IsPicardIteration cα s x0 cx h cg T N K Λ (n + 1) γ α β dW)
    (a' b' : Fin N → Fin K → ℝ)
    (hα : ∀ (i : Fin N) (l : Fin Λ),
      weightField γ (a' i) (picardPaths cα s x0 T N Λ
          (fun j => weightField γ (α (Fin.last n).castSucc j)) (dW (Fin.last n)) i.castSucc l)
        = weightField γ (α (Fin.last (n + 1)) i) (picardPaths cα s x0 T N Λ
          (fun j => weightField γ (α (Fin.last n).castSucc j)) (dW (Fin.last n)) i.castSucc l))
    (hβ : ∀ (i : Fin N) (l : Fin Λ),
      weightField γ (b' i) (picardPaths cα s x0 T N Λ
          (fun j => weightField γ (α (Fin.last n).castSucc j)) (dW (Fin.last n)) i.castSucc l)
        = weightField γ (β (Fin.last (n + 1)) i) (picardPaths cα s x0 T N Λ
          (fun j => weightField γ (α (Fin.last n).castSucc j)) (dW (Fin.last n)) i.castSucc l)) :
    IsPicardIteration cα s x0 cx h cg T N K Λ (n + 1) γ
      (Function.update α (Fin.last (n + 1)) a') (Function.update β (Fin.last (n + 1)) b') dW ∧
      Function.update α (Fin.last (n + 1)) a' 0 = α 0 := by
  have hne : ∀ p : Fin (n + 1), p.castSucc ≠ Fin.last (n + 1) := fun p =>
    (Fin.castSucc_lt_last p).ne
  refine ⟨fun p => ?_, Function.update_of_ne (Fin.last_pos.ne) _ _⟩
  rw [Function.update_of_ne (hne p)]
  by_cases hp : p = Fin.last n
  · subst hp
    rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n, Function.update_self,
      Function.update_self]
    have h1 := hit (Fin.last n)
    rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n] at h1
    exact isPicardUpdate_of_agree h1 a' b' hα hβ
  · have hs : p.succ ≠ Fin.last (n + 1) := by
      intro h
      apply hp
      rw [← Fin.succ_last] at h
      exact Fin.succ_injective _ h
    rw [Function.update_of_ne hs, Function.update_of_ne hs]
    exact hit p

/-- An output of the algorithm under the rule (5.7) (`PaperSpec.IsOutput57`) with witnesses
`α`, `β` stays an output when its final weights are replaced by weights `(a', b')` whose
fields agree with those of `(α^P, β^P)` at the points of the last forward pass. -/
theorem isOutput57_of_agree {x0 T cα s cx h cg : ℝ} {l n j : ℕ}
    {dW : Fin (n + 1) → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ}
    {α β : Fin (n + 1 + 1) → Fin (rule57N j) → Fin (rule57K j) → ℝ}
    (hit : IsPicardIteration cα s x0 cx h cg T (rule57N j) (rule57K j) (rule57Λ l j) (n + 1)
      (indicatorBasis 0 2 (rule57K j)) α β dW)
    (h0 : α 0 = fun _ _ => 1 / (rule57K j : ℝ)) (a' b' : Fin (rule57N j) → Fin (rule57K j) → ℝ)
    (hα : ∀ (i : Fin (rule57N j)) (q : Fin (rule57Λ l j)),
      weightField (indicatorBasis 0 2 (rule57K j)) (a' i) (picardPaths cα s x0 T (rule57N j)
          (rule57Λ l j) (fun k => weightField (indicatorBasis 0 2 (rule57K j))
            (α (Fin.last n).castSucc k)) (dW (Fin.last n)) i.castSucc q)
        = weightField (indicatorBasis 0 2 (rule57K j)) (α (Fin.last (n + 1)) i)
          (picardPaths cα s x0 T (rule57N j) (rule57Λ l j)
            (fun k => weightField (indicatorBasis 0 2 (rule57K j))
              (α (Fin.last n).castSucc k)) (dW (Fin.last n)) i.castSucc q))
    (hβ : ∀ (i : Fin (rule57N j)) (q : Fin (rule57Λ l j)),
      weightField (indicatorBasis 0 2 (rule57K j)) (b' i) (picardPaths cα s x0 T (rule57N j)
          (rule57Λ l j) (fun k => weightField (indicatorBasis 0 2 (rule57K j))
            (α (Fin.last n).castSucc k)) (dW (Fin.last n)) i.castSucc q)
        = weightField (indicatorBasis 0 2 (rule57K j)) (β (Fin.last (n + 1)) i)
          (picardPaths cα s x0 T (rule57N j) (rule57Λ l j)
            (fun k => weightField (indicatorBasis 0 2 (rule57K j))
              (α (Fin.last n).castSucc k)) (dW (Fin.last n)) i.castSucc q)) :
    IsOutput57 x0 T cα s cx h cg l (n + 1) j dW a' b' := by
  obtain ⟨hit', h0'⟩ := isPicardIteration_of_agree hit a' b' hα hβ
  exact ⟨_, _, hit', h0'.trans h0, Function.update_self .., Function.update_self ..⟩

/-- In an output of the algorithm under the rule (5.7), the final weight `α^P_{i₀}` of a cell
`k` that holds no point of the last forward pass at `t_{i₀}` can be set to any real `c`. -/
theorem isOutput57_update {x0 T cα s cx h cg : ℝ} {l n j : ℕ}
    {dW : Fin (n + 1) → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ}
    {α β : Fin (n + 1 + 1) → Fin (rule57N j) → Fin (rule57K j) → ℝ}
    (hit : IsPicardIteration cα s x0 cx h cg T (rule57N j) (rule57K j) (rule57Λ l j) (n + 1)
      (indicatorBasis 0 2 (rule57K j)) α β dW)
    (h0 : α 0 = fun _ _ => 1 / (rule57K j : ℝ)) (i₀ : Fin (rule57N j)) (k : Fin (rule57K j))
    (c : ℝ)
    (hfree : ∀ q : Fin (rule57Λ l j), indicatorBasis 0 2 (rule57K j) k
      (picardPaths cα s x0 T (rule57N j) (rule57Λ l j)
        (fun k => weightField (indicatorBasis 0 2 (rule57K j)) (α (Fin.last n).castSucc k))
        (dW (Fin.last n)) i₀.castSucc q) = 0) :
    IsOutput57 x0 T cα s cx h cg l (n + 1) j dW
      (Function.update (α (Fin.last (n + 1))) i₀
        (Function.update (α (Fin.last (n + 1)) i₀) k c)) (β (Fin.last (n + 1))) := by
  refine isOutput57_of_agree hit h0 _ _ (fun i q => ?_) (fun _ _ => rfl)
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self]
    exact weightField_update_of_eq_zero _ _ _ _ _ (hfree q)
  · rw [Function.update_of_ne hi]

end MVFBSDE.Acceptance
