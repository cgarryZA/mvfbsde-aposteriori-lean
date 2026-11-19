/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5Rule57

/-!
# The hybrid algorithm has an output for every realisation of the samples

The Picard iteration with least-squares regression of Section 5.1 (arXiv v3, lines 3400–3464)
asks, at every time step of every Picard update, for a minimiser of a least-squares loss. A
least-squares loss `a ↦ ∑_λ |t_λ - a^* γ(x_λ)|²` attains its minimum, at the orthogonal
projection of the targets onto the range of `a ↦ (a^* γ(x_λ))_λ`; the minimisers of one update
are taken backwards in time, each target depending on the field of the next time.

* `exists_lsq_min`: a least-squares loss on any basis has a minimiser.
* `exists_isPicardUpdate`, `exists_isPicardIteration`: every Picard update and every Picard
  iteration has weights, for every basis, initial weights and sample increments.
* `exists_isOutput57`: every realisation of the samples of every level of the rule (5.7) has an
  output `PaperSpec.IsOutput57`.
-/

noncomputable section

namespace MVFBSDE.Acceptance

open PaperSpec

/-- A least-squares loss `a ↦ ∑_λ |t_λ - a^* γ(x_λ)|²` over the weights of `K` functions `γ_k`
has a minimiser. -/
theorem exists_lsq_min {K Λ : ℕ} (γ : Fin K → ℝ → ℝ) (t xs : Fin Λ → ℝ) :
    ∃ α : Fin K → ℝ, ∀ a : Fin K → ℝ, ∑ l, (t l - weightField γ α (xs l)) ^ 2
      ≤ ∑ l, (t l - weightField γ a (xs l)) ^ 2 := by
  let L : (Fin K → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Λ) :=
    { toFun := fun a => WithLp.toLp 2 fun l => weightField γ a (xs l)
      map_add' := fun a b => by
        ext l; simp [weightField, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext l; simp [weightField, Finset.mul_sum, mul_assoc] }
  let U := LinearMap.range L
  let y : EuclideanSpace ℝ (Fin Λ) := WithLp.toLp 2 t
  haveI : FiniteDimensional ℝ U := inferInstance
  haveI : U.HasOrthogonalProjection := inferInstance
  obtain ⟨α, hα⟩ := LinearMap.mem_range.1 (U.starProjection_apply_mem y)
  have key : ∀ a, ‖y - L α‖ ≤ ‖y - L a‖ := fun a => by
    rw [hα, Submodule.starProjection_minimal]
    have hb : BddBelow (Set.range fun x : U => ‖y - (x : EuclideanSpace ℝ (Fin Λ))‖) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hb (⟨L a, LinearMap.mem_range_self L a⟩ : U)
  have hn : ∀ a, ‖y - L a‖ ^ 2 = ∑ l, (t l - weightField γ a (xs l)) ^ 2 := fun a => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    simp [y, L, Real.norm_eq_abs, sq_abs]
  refine ⟨α, fun a => ?_⟩
  rw [← hn, ← hn]
  exact pow_le_pow_left₀ (norm_nonneg _) (key a) 2

/-- Every Picard update with least-squares regression (lines 3426–3464) has new weights: the
minimisers are chosen backwards in time from `ŷ_N(x) = c_g x`. -/
theorem exists_isPicardUpdate (cα s x0 cx h cg T : ℝ) (N K Λ : ℕ) (γ : Fin K → ℝ → ℝ)
    (αprev : Fin N → Fin K → ℝ) (dW : Fin N → Fin Λ → ℝ) :
    ∃ αnew βnew : Fin N → Fin K → ℝ,
      IsPicardUpdate cα s x0 cx h cg T N K Λ γ αprev dW αnew βnew := by
  set X := picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW with hX
  let tgt : Fin N → (ℝ → ℝ) → Fin Λ → ℝ := fun i y l =>
    y (X i.succ l) + stepSize T N * (cx * X i.castSucc l
      + h / cα * ((Λ : ℝ)⁻¹ * ∑ l', y (X i.succ l')))
  let pick : Fin N → (ℝ → ℝ) → Fin K → ℝ := fun i y =>
    Classical.choose (exists_lsq_min γ (tgt i y) (fun l => X i.castSucc l))
  let F : Fin (N + 1) → ℝ → ℝ := fun i =>
    Fin.reverseInduction (motive := fun _ => ℝ → ℝ) (fun x => cg * x)
      (fun i y => weightField γ (pick i y)) i
  let αnew : Fin N → Fin K → ℝ := fun i => pick i (F i.succ)
  let βnew : Fin N → Fin K → ℝ := fun i => Classical.choose (exists_lsq_min γ
    (fun l => dW i l / stepSize T N * F i.succ (X i.succ l)) (fun l => X i.castSucc l))
  have hF : ∀ m : Fin (N + 1),
      extendedField cg (fun j => weightField γ (αnew j)) m = F m := by
    intro m
    cases m using Fin.lastCases with
    | last => simp [extendedField, F]
    | cast j => simp [extendedField, F, αnew]
  refine ⟨αnew, βnew, ⟨fun i β => ?_, fun i a => ?_⟩⟩
  · simp only [← hX, hF]
    exact Classical.choose_spec (exists_lsq_min γ
      (fun l => dW i l / stepSize T N * F i.succ (X i.succ l)) (fun l => X i.castSucc l)) β
  · simp only [← hX, hF]
    exact Classical.choose_spec (exists_lsq_min γ (tgt i (F i.succ))
      (fun l => X i.castSucc l)) a

/-- Every Picard iteration with least-squares regression (lines 3400–3464) has weights, from any
initial weights `α^0` and any sample increments. -/
theorem exists_isPicardIteration (cα s x0 cx h cg T : ℝ) (N K Λ Pc : ℕ) (γ : Fin K → ℝ → ℝ)
    (α0 : Fin N → Fin K → ℝ) (dW : Fin Pc → Fin N → Fin Λ → ℝ) :
    ∃ α β : Fin (Pc + 1) → Fin N → Fin K → ℝ,
      IsPicardIteration cα s x0 cx h cg T N K Λ Pc γ α β dW ∧ α 0 = α0 := by
  let upd : (Fin N → Fin K → ℝ) → (Fin N → Fin Λ → ℝ) →
      (Fin N → Fin K → ℝ) × (Fin N → Fin K → ℝ) := fun a v =>
    (Classical.choose (exists_isPicardUpdate cα s x0 cx h cg T N K Λ γ a v),
      Classical.choose (Classical.choose_spec
        (exists_isPicardUpdate cα s x0 cx h cg T N K Λ γ a v)))
  have hupd : ∀ a v, IsPicardUpdate cα s x0 cx h cg T N K Λ γ a v (upd a v).1 (upd a v).2 :=
    fun a v => Classical.choose_spec (Classical.choose_spec
      (exists_isPicardUpdate cα s x0 cx h cg T N K Λ γ a v))
  let seq : ℕ → (Fin N → Fin K → ℝ) × (Fin N → Fin K → ℝ) := fun n =>
    Nat.rec (α0, fun _ _ => 0)
      (fun p q => if hp : p < Pc then upd q.1 (dW ⟨p, hp⟩) else q) n
  refine ⟨fun p => (seq p).1, fun p => (seq p).2, fun p => ?_, rfl⟩
  have e : seq ((p : ℕ) + 1) = upd (seq p).1 (dW p) := by
    change (if hp : (p : ℕ) < Pc then upd (seq p).1 (dW ⟨p, hp⟩) else seq p) = _
    rw [dif_pos p.2]
  change IsPicardUpdate cα s x0 cx h cg T N K Λ γ (seq p).1 (dW p) (seq ((p : ℕ) + 1)).1
    (seq ((p : ℕ) + 1)).2
  rw [e]
  exact hupd _ _

/-- Every realisation of the samples of a level `j` of the rule (5.7) has an output of the
hybrid algorithm (`PaperSpec.IsOutput57`). -/
theorem exists_isOutput57 (x0 T cα s cx h cg : ℝ) (l Pc j : ℕ)
    (dW : Fin Pc → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ) :
    ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j dW a b := by
  obtain ⟨α, β, hit, h0⟩ := exists_isPicardIteration cα s x0 cx h cg T (rule57N j) (rule57K j)
    (rule57Λ l j) Pc (indicatorBasis 0 2 (rule57K j)) (fun _ _ => 1 / (rule57K j : ℝ)) dW
  exact ⟨_, _, α, β, hit, h0, rfl, rfl⟩

end MVFBSDE.Acceptance
