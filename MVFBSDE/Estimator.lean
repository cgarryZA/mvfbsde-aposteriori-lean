/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Scheme
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin

/-!
# The a posteriori error estimator and the error

The estimator `ℰ_π` of (3.1) (arXiv v3, lines 1533–1575), the squared error between two
4-tuples that forms the left side of Proposition 2.1 and of Theorems 3.1 and 3.2, and the
auxiliary processes `(X̄, Ȳ, Z̄, M̄)` of Section 3 (lines 2048–2070). The expectations of squares
are in `[0, ∞]` (`meanSq`), the maxima over `i ∈ {0, …, N - 1}` and `i ∈ {0, …, N}` are suprema
there, and the sum `∑_{j=0}^{i}` is the sum over `j ∈ Finset.Iic i`.

* `estimator` is `ℰ_π(X̂, Ŷ, Ẑ, M̂)`.
* `errorSq u v` is
  `max_i (𝔼|X_i - X'_i|² + 𝔼|Y_i - Y'_i|²) + ∑_{i<N} 𝔼|Z_i - Z'_i|² τ_N + 𝔼|M_N - M'_N|²`.
* `Tuple.auxiliary` is `(X̄, Ȳ, Z̄, M̄)`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The a posteriori error estimator (3.1) of a 4-tuple `u = (X̂, Ŷ, Ẑ, M̂)` on `π_N`, for the
initial value `ξ₀`, the generator `gen` and the driving martingale `W`: the sum of
`𝔼|X̂_0 - ξ₀|²`, `𝔼|Ŷ_N - g(X̂_N, ℙ_{X̂_N})|²`,
`max_{i<N} 𝔼|X̂_{i+1} - X̂_0 - ∑_{j=0}^{i} (b(t_j, Θ̂_j, ℙ_{Θ̂_j}) τ_N
+ σ(t_j, Θ̂_j, ℙ_{Θ̂_j}) ΔW_j)|²` and
`max_{i<N} 𝔼|Ŷ_{i+1} - Ŷ_0 + ∑_{j=0}^{i} (f(t_j, Θ̂_j, ℙ_{Θ̂_j}) τ_N - Ẑ_j ΔW_j) - M̂_{i+1}|²`. -/
def estimator (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : ℝ≥0∞ :=
  meanSq P (fun ω => u.X 0 ω - ξ₀ ω)
    + meanSq P (fun ω => u.Y (Fin.last N) ω
        - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))))
    + (⨆ i : Fin N, meanSq P fun ω => u.X i.succ ω - u.X 0 ω
        - ∑ j ∈ Finset.Iic i,
            (stepSize T N • gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
              + Mat.mulVec (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)))
                (increment W j ω)))
    + (⨆ i : Fin N, meanSq P fun ω => u.Y i.succ ω - u.Y 0 ω
        + ∑ j ∈ Finset.Iic i,
            (stepSize T N • gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
              - Mat.mulVec (u.Z j ω) (increment W j ω))
        - u.M i.succ ω)

/-- The squared error between two 4-tuples `u = (X, Y, Z, M)` and `v = (X', Y', Z', M')` on
`π_N`: `max_{i ≤ N} (𝔼|X_i - X'_i|² + 𝔼|Y_i - Y'_i|²) + ∑_{i<N} 𝔼|Z_i - Z'_i|² τ_N
+ 𝔼|M_N - M'_N|²`, the left side of Proposition 2.1 and of Theorems 3.1 and 3.2. -/
def errorSq (P : Measure Ω) (T : ℝ) (N : ℕ) (u v : Tuple Ω n m d N) : ℝ≥0∞ :=
  (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
      + meanSq P (fun ω => u.Y i ω - v.Y i ω))
    + ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (stepSize T N)
    + meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω)

/-- The auxiliary processes of Section 3 built from a 4-tuple `u = (X̂, Ŷ, Ẑ, M̂)`:
`Z̄ = Ẑ`, `M̄ = M̂`, `X̄_0 = X̂_0`, `Ȳ_0 = Ŷ_0`, and for `i < N`
`ΔX̄_i = b(t_i, Θ̂_i, ℙ_{Θ̂_i}) τ_N + σ(t_i, Θ̂_i, ℙ_{Θ̂_i}) ΔW_i`,
`ΔȲ_i = -f(t_i, Θ̂_i, ℙ_{Θ̂_i}) τ_N + Ẑ_i ΔW_i + ΔM̂_i`, the coefficients taken at `Θ̂`. -/
def Tuple.auxiliary (P : Measure Ω) (T : ℝ) (N : ℕ) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Tuple Ω n m d N where
  X := Fin.induction (u.X 0) fun i Xi ω => Xi ω
    + (stepSize T N • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
      + Mat.mulVec (gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) (increment W i ω))
  Y := Fin.induction (u.Y 0) fun i Yi ω => Yi ω
    + (-(stepSize T N • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω)
  Z := u.Z
  M := u.M

/-- The error of a 4-tuple against itself is zero. -/
@[simp] lemma errorSq_self (P : Measure Ω) (T : ℝ) (N : ℕ) (u : Tuple Ω n m d N) :
    errorSq P T N u u = 0 := by
  simp [errorSq, meanSq]

/-- The estimator vanishes at a 4-tuple with `M_0 = 0` that satisfies (2.1) with the same initial
value. -/
lemma estimator_eq_zero_of_solvesScheme {P : Measure Ω} {T : ℝ} {N : ℕ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N}
    (hM0 : u.M 0 =ᵐ[P] 0) (h : SolvesScheme P T N ξ₀ gen W u) : estimator P T N ξ₀ gen W u = 0 := by
  have hz : ∀ {E : Type} [NormedAddCommGroup E] {U : Ω → E}, U =ᵐ[P] 0 → meanSq P U = 0 := by
    intro E _ U hU
    unfold meanSq
    rw [lintegral_congr_ae (g := fun _ => 0) (hU.mono fun ω hω => by simp [hω])]
    simp
  have hf := ae_all_iff.2 h.forward
  have hb := ae_all_iff.2 h.backward
  have h1 : meanSq P (fun ω => u.X 0 ω - ξ₀ ω) = 0 :=
    hz (h.initial.mono fun ω hω => by simp [hω])
  have h2 : meanSq P (fun ω => u.Y (Fin.last N) ω
      - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))) = 0 :=
    hz (h.terminal.mono fun ω hω => by simp [hω])
  simp only [estimator, h1, h2, zero_add, add_eq_zero, ENNReal.iSup_eq_zero]
  refine ⟨fun i => hz ?_, fun i => hz ?_⟩
  · filter_upwards [hf] with ω hω
    rw [Pi.zero_apply, sub_sub, sub_eq_zero, ← sub_eq_iff_eq_add',
      ← Fin.sum_Iic_sub i (fun k => u.X k ω)]
    exact Finset.sum_congr rfl fun j _ => hω j
  · filter_upwards [hb, hM0] with ω hω hω0
    have hM : u.M i.succ ω - u.M 0 ω = ∑ j ∈ Finset.Iic i, increment u.M j ω :=
      (Fin.sum_Iic_sub i (fun k => u.M k ω)).symm
    have hY : u.Y i.succ ω - u.Y 0 ω = ∑ j ∈ Finset.Iic i, increment u.Y j ω :=
      (Fin.sum_Iic_sub i (fun k => u.Y k ω)).symm
    rw [Pi.zero_apply, hY, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun j _ => (show increment u.Y j ω + (stepSize T N • gen.f ω
        (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)) - Mat.mulVec (u.Z j ω) (increment W j ω))
        = increment u.M j ω by rw [hω j]; abel), ← hM, hω0]
    simp

end MVFBSDE
