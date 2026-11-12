/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Setting

/-!
# The solution space `𝒮_N`

Definition 2.1 of the paper (arXiv v3, lines 1091–1136): the space `𝒮_N` of 4-tuples
`(X, Y, Z, M)` on the grid `π_N`, adapted and square integrable, with `M_0 = 0` and `M` a
martingale strongly orthogonal to `W`, and its subspace `𝒮_N^0` where `M = 0`.

A tuple stores the grid values: `X, Y, M` at `t_0, …, t_N` and `Z` at `t_0, …, t_{N-1}` (the
value of `Z` at `t_N` enters no equation and no norm of the paper). Martingales are martingales for
the grid σ-algebras (`IsGridMartingale`).

* `Tuple Ω n m d N` is a 4-tuple of grid processes, and `Tuple.Θ u i = (X_i, Y_i, Z_i)`.
* `StronglyOrthogonal` is the footnote of Definition 2.1: `(M_i W_i^*)_i` is a martingale.
* `InSN`, `InSN0` are membership in `𝒮_N`, `𝒮_N^0`.
* `Tuple.AEEq` is the equality of tuples: almost surely at every index.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

/-- A 4-tuple `(X, Y, Z, M)` of processes on the grid `π_N`, with values in `ℝ^n`, `ℝ^m`,
`ℝ^{m×d}`, `ℝ^m`: `X, Y, M` indexed by `{0, …, N}` and `Z` by `{0, …, N - 1}`. -/
structure Tuple (Ω : Type*) (n m d N : ℕ) where
  /-- The forward component `X`. -/
  X : Fin (N + 1) → Ω → Vec n
  /-- The backward component `Y`. -/
  Y : Fin (N + 1) → Ω → Vec m
  /-- The control component `Z`. -/
  Z : Fin N → Ω → Mat m d
  /-- The orthogonal martingale component `M`. -/
  M : Fin (N + 1) → Ω → Vec m

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

namespace Tuple

/-- The triple `Θ_i = (X_i, Y_i, Z_i)` at a grid index `i < N`. -/
def Θ (u : Tuple Ω n m d N) (i : Fin N) : Ω → Triple n m d :=
  fun ω => Triple.mk (u.X i.castSucc ω) (u.Y i.castSucc ω) (u.Z i ω)

/-- The 4-tuple `(X, Y, Z, 0)` of a triple `(X, Y, Z)`. -/
def ofTriple (X : Fin (N + 1) → Ω → Vec n) (Y : Fin (N + 1) → Ω → Vec m)
    (Z : Fin N → Ω → Mat m d) : Tuple Ω n m d N :=
  ⟨X, Y, Z, fun _ _ => 0⟩

/-- The zero tuple. -/
instance : Zero (Tuple Ω n m d N) := ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩

/-- Equality of tuples: the components agree `P`-almost surely at every grid index. -/
def AEEq (P : Measure Ω) (u v : Tuple Ω n m d N) : Prop :=
  (∀ i, u.X i =ᵐ[P] v.X i) ∧ (∀ i, u.Y i =ᵐ[P] v.Y i) ∧ (∀ i, u.Z i =ᵐ[P] v.Z i) ∧
    ∀ i, u.M i =ᵐ[P] v.M i

end Tuple

/-- Strong orthogonality of `M` to `W` (footnote of Definition 2.1): the `ℝ^{m×d}`-valued
process `(M_i W_i^*)_i` is a martingale for the grid σ-algebras. -/
def StronglyOrthogonal (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (M : Fin (N + 1) → Ω → Vec m) (W : Fin (N + 1) → Ω → Vec d) : Prop :=
  IsGridMartingale P 𝓕 T N fun i ω => Mat.outer (M i ω) (W i ω)

/-- Membership in `𝒮_N` (Definition 2.1): the four components are adapted to the grid
σ-algebras and square integrable, `M_0 = 0` almost surely, and `M` is a martingale strongly
orthogonal to `W`. -/
structure InSN (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  X : GridAdaptedL2 P 𝓕 T N u.X
  Y : GridAdaptedL2 P 𝓕 T N u.Y
  Z : GridAdaptedL2 P 𝓕 T N u.Z
  M : GridAdaptedL2 P 𝓕 T N u.M
  M_zero : u.M 0 =ᵐ[P] 0
  martingale : IsGridMartingale P 𝓕 T N u.M
  orthogonal : StronglyOrthogonal P 𝓕 T N u.M W

/-- Membership in `𝒮_N^0` (Definition 2.1): membership in `𝒮_N` with `M = 0`. -/
def InSN0 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop :=
  InSN P 𝓕 T N W u ∧ ∀ i, u.M i =ᵐ[P] 0

/-- The zero tuple lies in `𝒮_N`. -/
lemma zero_inSN (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (W : Fin (N + 1) → Ω → Vec d) : InSN P 𝓕 T N W (0 : Tuple Ω n m d N) := by
  have hL2 : ∀ {E : Type} [NormedAddCommGroup E] {k : ℕ},
      GridAdaptedL2 P 𝓕 T N (fun (_ : Fin k) (_ : Ω) => (0 : E)) :=
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩
  have hmart : IsGridMartingale P 𝓕 T N fun (_ : Fin (N + 1)) (_ : Ω) => (0 : Vec m) :=
    ⟨fun _ => stronglyMeasurable_const, fun _ => integrable_zero _ _ _,
      fun _ => by simp⟩
  refine ⟨hL2, hL2, hL2, hL2, ae_of_all _ fun _ => rfl, hmart, ?_⟩
  have h0 : (fun (i : Fin (N + 1)) ω => Mat.outer ((0 : Tuple Ω n m d N).M i ω) (W i ω)) =
      fun _ _ => (0 : Mat m d) := by
    funext i ω; exact Mat.outer_zero_left _
  unfold StronglyOrthogonal
  rw [h0]
  exact ⟨fun _ => stronglyMeasurable_const, fun _ => integrable_zero _ _ _,
    fun _ => by simp⟩

end MVFBSDE
