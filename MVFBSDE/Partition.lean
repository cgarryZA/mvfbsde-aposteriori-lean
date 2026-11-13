/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Estimator

/-!
# The discrete setting on a non-uniform partition

The paper works on the uniform grid `π_N` and remarks in a footnote (arXiv v3, lines 776–778)
that similar results hold for non-uniform time steps. This module gives the objects of Sections
2 and 3 on an arbitrary partition `0 = t_0 < t_1 < ⋯ < t_N = T` of `[0, T]` with steps
`Δ_i = t_{i+1} - t_i`: each is the uniform object with `t_i` in place of `i τ_N` and `Δ_i` in
place of `τ_N`. On the uniform partition each reduces to the uniform object (the lemmas
`*_uniform`).

* `Partition T N` is a partition of `[0, T]` into `N` steps, `Partition.step` its steps and
  `Partition.uniform` the uniform partition `π_N`.
* `GridAdaptedL2On`, `GridAdaptedL2On'` (for processes indexed by `Fin N`), `IsGridMartingaleOn`,
  `IsDrivingMartingaleOn`, `StronglyOrthogonalOn`, `InSNOn` are the conditions of Section 2 on
  the partition; the driving martingale has `𝔼_i[ΔW_i ΔW_i^*] = Δ_i I_d`.
* `SolvesSchemeOn` is the scheme (2.1) with the steps `Δ_i`, `IsSolutionOn` a solution in the
  space of the partition.
* `estimatorOn` is the estimator (3.1) and `errorSqOn` the squared error of Theorems 3.1 and 3.2,
  with `Δ_i` in place of `τ_N`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

/-- A partition `0 = t_0 < t_1 < ⋯ < t_N = T` of `[0, T]` into `N` steps. -/
structure Partition (T : ℝ) (N : ℕ) where
  /-- The partition points `t_0, …, t_N`. -/
  t : Fin (N + 1) → ℝ
  t_zero : t 0 = 0
  t_last : t (Fin.last N) = T
  strictMono : StrictMono t

namespace Partition

variable {T : ℝ} {N : ℕ}

/-- The step `Δ_i = t_{i+1} - t_i` of a partition, for `i < N`. -/
def step (π : Partition T N) (i : Fin N) : ℝ := π.t i.succ - π.t i.castSucc

/-- The uniform partition `π_N` of `[0, T]`, with `t_k = k τ_N`. -/
def uniform (hT : 0 < T) (hN : 1 ≤ N) : Partition T N where
  t k := gridTime T N k
  t_zero := by simp [gridTime]
  t_last := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [Fin.val_last, gridTime, stepSize]
    field_simp
  strictMono := by
    intro j k h
    have hτ : 0 < stepSize T N := div_pos hT (by exact_mod_cast hN)
    simp only [gridTime]
    gcongr
    exact_mod_cast h

@[simp] lemma uniform_t (hT : 0 < T) (hN : 1 ≤ N) (k : Fin (N + 1)) :
    (uniform hT hN).t k = gridTime T N k := rfl

/-- The steps of the uniform partition are `τ_N`. -/
@[simp] lemma uniform_step (hT : 0 < T) (hN : 1 ≤ N) (i : Fin N) :
    (uniform hT hN).step i = stepSize T N := by
  simp only [step, uniform_t, gridTime, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

lemma step_pos (π : Partition T N) (i : Fin N) : 0 < π.step i :=
  sub_pos.2 (π.strictMono Fin.castSucc_lt_succ)

lemma t_mono (π : Partition T N) : Monotone π.t := π.strictMono.monotone

lemma t_mem_Icc (π : Partition T N) (k : Fin (N + 1)) : π.t k ∈ Set.Icc 0 T := by
  refine ⟨?_, ?_⟩
  · rw [← π.t_zero]; exact π.t_mono (Fin.zero_le k)
  · have := π.t_mono (Fin.le_last k); rwa [π.t_last] at this

/-- The telescoping sum `∑_{i < N} (f_{i+1} - f_i) = f_N - f_0`. -/
lemma sum_succ_sub_castSucc {M : Type*} [AddCommGroup M] :
    ∀ (N : ℕ) (f : Fin (N + 1) → M), ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have h := sum_succ_sub_castSucc N (fun j => f j.castSucc)
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h, Fin.succ_last]
    simp only [Fin.castSucc_zero]
    abel

/-- The steps add up to `T`. -/
lemma sum_step (π : Partition T N) : ∑ i : Fin N, π.step i = T := by
  rw [show ∑ i : Fin N, π.step i = π.t (Fin.last N) - π.t 0 from sum_succ_sub_castSucc N π.t,
    π.t_last, π.t_zero, sub_zero]

end Partition

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]
  {T : ℝ} {N : ℕ}

/-- A process on the partition lies in `L²(𝓕_{t_i})` at every index `i ≤ N`. -/
def GridAdaptedL2On (P : Measure Ω) (𝓕 : Filtration ℝ m0) (π : Partition T N)
    (U : Fin (N + 1) → Ω → E) : Prop :=
  ∀ i : Fin (N + 1), MemL2At P (𝓕 (π.t i)) (U i)

/-- A process indexed by `i < N` lies in `L²(𝓕_{t_i})` at every index. -/
def GridAdaptedL2On' (P : Measure Ω) (𝓕 : Filtration ℝ m0) (π : Partition T N)
    (U : Fin N → Ω → E) : Prop :=
  ∀ i : Fin N, MemL2At P (𝓕 (π.t i.castSucc)) (U i)

/-- A martingale for the σ-algebras `(𝓕_{t_i})_{i ≤ N}` of the partition: adapted, integrable,
and `𝔼_i[U_{i+1}] = U_i` almost surely for every `i < N`. -/
structure IsGridMartingaleOn [NormedSpace ℝ E] [CompleteSpace E] (P : Measure Ω)
    (𝓕 : Filtration ℝ m0) (π : Partition T N) (U : Fin (N + 1) → Ω → E) : Prop where
  adapted : ∀ i : Fin (N + 1), StronglyMeasurable[𝓕 (π.t i)] (U i)
  integrable : ∀ i : Fin (N + 1), Integrable (U i) P
  condExp_succ : ∀ i : Fin N, P[U i.succ | 𝓕 (π.t i.castSucc)] =ᵐ[P] U i.castSucc

/-- The driving martingale on the partition: an `ℝ^d`-valued process `W_0, …, W_N`, square
integrable and adapted to `(𝓕_{t_i})_i`, a martingale for it, with the conditional covariance
`𝔼_i[ΔW_i ΔW_i^*] = Δ_i I_d` almost surely for every `i < N`. -/
structure IsDrivingMartingaleOn (P : Measure Ω) (𝓕 : Filtration ℝ m0) (π : Partition T N)
    {d : ℕ} (W : Fin (N + 1) → Ω → Vec d) : Prop where
  adaptedL2 : GridAdaptedL2On P 𝓕 π W
  martingale : IsGridMartingaleOn P 𝓕 π W
  condCov : ∀ i : Fin N,
    P[fun ω => Mat.outer (increment W i ω) (increment W i ω) | 𝓕 (π.t i.castSucc)]
      =ᵐ[P] fun _ => π.step i • Mat.identity d

variable {n m d : ℕ}

/-- Strong orthogonality of `M` to `W` on the partition: `(M_i W_i^*)_i` is a martingale for
`(𝓕_{t_i})_i`. -/
def StronglyOrthogonalOn (P : Measure Ω) (𝓕 : Filtration ℝ m0) (π : Partition T N)
    (M : Fin (N + 1) → Ω → Vec m) (W : Fin (N + 1) → Ω → Vec d) : Prop :=
  IsGridMartingaleOn P 𝓕 π fun i ω => Mat.outer (M i ω) (W i ω)

/-- Membership in the solution space of the partition: the four components are adapted to
`(𝓕_{t_i})_i` and square integrable, `M_0 = 0` almost surely, and `M` is a martingale strongly
orthogonal to `W`. -/
structure InSNOn (P : Measure Ω) (𝓕 : Filtration ℝ m0) (π : Partition T N)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  X : GridAdaptedL2On P 𝓕 π u.X
  Y : GridAdaptedL2On P 𝓕 π u.Y
  Z : GridAdaptedL2On' P 𝓕 π u.Z
  M : GridAdaptedL2On P 𝓕 π u.M
  M_zero : u.M 0 =ᵐ[P] 0
  martingale : IsGridMartingaleOn P 𝓕 π u.M
  orthogonal : StronglyOrthogonalOn P 𝓕 π u.M W

/-- The scheme (2.1) on the partition: almost surely, for every `i < N`,
`ΔX_i = b(t_i, Θ_i, ℙ_{Θ_i}) Δ_i + σ(t_i, Θ_i, ℙ_{Θ_i}) ΔW_i` and
`ΔY_i = -f(t_i, Θ_i, ℙ_{Θ_i}) Δ_i + Z_i ΔW_i + ΔM_i`, with `X_0 = ξ₀` and
`Y_N = g(X_N, ℙ_{X_N})`. -/
structure SolvesSchemeOn (P : Measure Ω) (π : Partition T N) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  forward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.X i ω =
    π.step i • gen.b ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))
      + Mat.mulVec (gen.σ ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))) (increment W i ω)
  backward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.Y i ω =
    -(π.step i • gen.f ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω
  initial : u.X 0 =ᵐ[P] ξ₀
  terminal : ∀ᵐ ω ∂P,
    u.Y (Fin.last N) ω = gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))

/-- A solution of the scheme (2.1) on the partition: a 4-tuple in its solution space that
satisfies the scheme. -/
def IsSolutionOn (P : Measure Ω) (𝓕 : Filtration ℝ m0) (π : Partition T N) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop :=
  InSNOn P 𝓕 π W u ∧ SolvesSchemeOn P π ξ₀ gen W u

/-- The estimator (3.1) on the partition, with `Δ_j` in place of `τ_N`: the sum of
`𝔼|X̂_0 - ξ₀|²`, `𝔼|Ŷ_N - g(X̂_N, ℙ_{X̂_N})|²`,
`max_{i<N} 𝔼|X̂_{i+1} - X̂_0 - ∑_{j=0}^{i} (b(t_j, Θ̂_j, ℙ_{Θ̂_j}) Δ_j
+ σ(t_j, Θ̂_j, ℙ_{Θ̂_j}) ΔW_j)|²` and
`max_{i<N} 𝔼|Ŷ_{i+1} - Ŷ_0 + ∑_{j=0}^{i} (f(t_j, Θ̂_j, ℙ_{Θ̂_j}) Δ_j - Ẑ_j ΔW_j) - M̂_{i+1}|²`. -/
def estimatorOn (P : Measure Ω) (π : Partition T N) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : ℝ≥0∞ :=
  meanSq P (fun ω => u.X 0 ω - ξ₀ ω)
    + meanSq P (fun ω => u.Y (Fin.last N) ω
        - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))))
    + (⨆ i : Fin N, meanSq P fun ω => u.X i.succ ω - u.X 0 ω
        - ∑ j ∈ Finset.Iic i,
            (π.step j • gen.b ω (π.t j.castSucc) (u.Θ j ω) (law P (u.Θ j))
              + Mat.mulVec (gen.σ ω (π.t j.castSucc) (u.Θ j ω) (law P (u.Θ j)))
                (increment W j ω)))
    + (⨆ i : Fin N, meanSq P fun ω => u.Y i.succ ω - u.Y 0 ω
        + ∑ j ∈ Finset.Iic i,
            (π.step j • gen.f ω (π.t j.castSucc) (u.Θ j ω) (law P (u.Θ j))
              - Mat.mulVec (u.Z j ω) (increment W j ω))
        - u.M i.succ ω)

/-- The squared error between two 4-tuples on the partition:
`max_{i ≤ N} (𝔼|X_i - X'_i|² + 𝔼|Y_i - Y'_i|²) + ∑_{i<N} 𝔼|Z_i - Z'_i|² Δ_i
+ 𝔼|M_N - M'_N|²`. -/
def errorSqOn (P : Measure Ω) (π : Partition T N) (u v : Tuple Ω n m d N) : ℝ≥0∞ :=
  (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
      + meanSq P (fun ω => u.Y i ω - v.Y i ω))
    + ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (π.step i)
    + meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω)

/-! ### The uniform partition -/

section Uniform

variable {P : Measure Ω} {𝓕 : Filtration ℝ m0} (hT : 0 < T) (hN : 1 ≤ N)
include hT hN

lemma gridAdaptedL2On_uniform (U : Fin (N + 1) → Ω → E) :
    GridAdaptedL2On P 𝓕 (Partition.uniform hT hN) U ↔ GridAdaptedL2 P 𝓕 T N U := Iff.rfl

lemma gridAdaptedL2On'_uniform (U : Fin N → Ω → E) :
    GridAdaptedL2On' P 𝓕 (Partition.uniform hT hN) U ↔ GridAdaptedL2 P 𝓕 T N U := Iff.rfl

lemma isGridMartingaleOn_uniform [NormedSpace ℝ E] [CompleteSpace E]
    (U : Fin (N + 1) → Ω → E) :
    IsGridMartingaleOn P 𝓕 (Partition.uniform hT hN) U ↔ IsGridMartingale P 𝓕 T N U :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

lemma isDrivingMartingaleOn_uniform (W : Fin (N + 1) → Ω → Vec d) :
    IsDrivingMartingaleOn P 𝓕 (Partition.uniform hT hN) W ↔ IsDrivingMartingale P 𝓕 T N W := by
  constructor
  · intro h
    exact ⟨h.1, (isGridMartingaleOn_uniform hT hN W).1 h.2, fun i => by
      simpa using h.3 i⟩
  · intro h
    exact ⟨h.1, (isGridMartingaleOn_uniform hT hN W).2 h.2, fun i => by
      simpa using h.3 i⟩

lemma inSNOn_uniform (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) :
    InSNOn P 𝓕 (Partition.uniform hT hN) W u ↔ InSN P 𝓕 T N W u :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, (isGridMartingaleOn_uniform hT hN _).1 h.6,
      (isGridMartingaleOn_uniform hT hN _).1 h.7⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, (isGridMartingaleOn_uniform hT hN _).2 h.6,
      (isGridMartingaleOn_uniform hT hN _).2 h.7⟩⟩

lemma solvesSchemeOn_uniform (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) :
    SolvesSchemeOn P (Partition.uniform hT hN) ξ₀ gen W u ↔ SolvesScheme P T N ξ₀ gen W u := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h.1 i, fun i => by simpa using h.2 i, h.3, h.4⟩
  · intro h
    exact ⟨fun i => by simpa using h.1 i, fun i => by simpa using h.2 i, h.3, h.4⟩

lemma isSolutionOn_uniform (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) :
    IsSolutionOn P 𝓕 (Partition.uniform hT hN) ξ₀ gen W u ↔ IsSolution P 𝓕 T N ξ₀ gen W u :=
  and_congr (inSNOn_uniform hT hN W u) (solvesSchemeOn_uniform hT hN ξ₀ gen W u)

lemma estimatorOn_uniform (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) :
    estimatorOn P (Partition.uniform hT hN) ξ₀ gen W u = estimator P T N ξ₀ gen W u := by
  simp [estimatorOn, estimator]

lemma errorSqOn_uniform (u v : Tuple Ω n m d N) :
    errorSqOn P (Partition.uniform hT hN) u v = errorSq P T N u v := by
  simp [errorSqOn, errorSq]

end Uniform

end MVFBSDE
