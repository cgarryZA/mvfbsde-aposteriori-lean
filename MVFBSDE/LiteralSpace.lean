/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.SolutionSpace

/-!
# Processes on `[0, T]`: the literal solution space and the driving martingale

Definition 2.1 of the paper (arXiv v3, lines 1091–1136) and the sentence introducing the driving
martingale of (2.1) (lines 844–873) speak of processes on the whole interval `[0, T]`: the
elements of `𝒮_N` are constant on every cell `[t_i, t_{i+1})`, `M` and `M W^*` are martingales,
and `W ∈ ℳ²(0, T; ℝ^d)` is a martingale with `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d`. The Lean `𝒮_N`
(`InSN`) and the Lean driver (`IsDrivingMartingale`) keep the grid values only. This file
defines the literal objects, which the statements read literally use.

* `IsMartingaleOn P 𝓕 T M`: `M` is a martingale for `𝓕` on `[0, T]`.
* `IsStepProcess T N U`: `U` is constant on every cell `[t_i, t_{i+1})`, and `gridValues T N U`
  is its values at `t_0, …, t_N`.
* `LiteralInSN`: membership in `𝒮_N` read literally, and `literalTuple` the grid tuple of four
  processes.
* `IsContinuousDriver P 𝓕 T N W`: `W` is a driving martingale on `[0, T]` for the grid `π_N`.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

namespace Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

section Processes

variable {F : Type*}

/-- A process on `[0, T]` constant on every cell `[t_i, t_{i+1})`, `i < N`. -/
def IsStepProcess (T : ℝ) (N : ℕ) (U : ℝ → Ω → F) : Prop :=
  ∀ i : Fin N, ∀ t ∈ Set.Ico (gridTime T N i) (gridTime T N ((i : ℕ) + 1)),
    U t = U (gridTime T N i)

/-- The values `U_{t_0}, …, U_{t_N}` of a process at the grid times. -/
def gridValues (T : ℝ) (N : ℕ) (U : ℝ → Ω → F) : Fin (N + 1) → Ω → F :=
  fun i => U (gridTime T N i)

end Processes

/-- A martingale for the filtration `𝓕` on `[0, T]`: adapted and integrable at every
`t ∈ [0, T]`, with `𝔼[M_t | 𝓕_s] = M_s` almost surely for `0 ≤ s ≤ t ≤ T`. -/
structure IsMartingaleOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (M : ℝ → Ω → E) : Prop where
  adapted : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (M t)
  integrable : ∀ t ∈ Set.Icc 0 T, Integrable (M t) P
  condExp : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → P[M t | 𝓕 s] =ᵐ[P] M s

variable {n m d : ℕ}

/-- Membership in `𝒮_N` (Definition 2.1) read literally: `X, Y, Z, M` are processes on
`[0, T]`, constant on every cell `[t_i, t_{i+1})`, with every value `U_t ∈ L²(𝓕_t)`,
`M_0 = 0` almost surely, and `M` and `M W^*` martingales for `𝓕` on `[0, T]`. -/
structure LiteralInSN (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (W : ℝ → Ω → Vec d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (M : ℝ → Ω → Vec m) : Prop where
  step_X : IsStepProcess T N X
  step_Y : IsStepProcess T N Y
  step_Z : IsStepProcess T N Z
  step_M : IsStepProcess T N M
  X_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (X t)
  Y_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (Y t)
  Z_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (Z t)
  M_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (M t)
  M_zero : M 0 =ᵐ[P] 0
  martingale : IsMartingaleOn P 𝓕 T M
  orthogonal : IsMartingaleOn P 𝓕 T fun t ω => Mat.outer (M t ω) (W t ω)

/-- The grid tuple of four processes on `[0, T]`: their values at the grid times, `Z` at
`t_0, …, t_{N-1}`. -/
def literalTuple (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m) : Tuple Ω n m d N :=
  ⟨gridValues T N X, gridValues T N Y, fun i => Z (gridTime T N i), gridValues T N M⟩

/-- The driving martingale of (2.1) read literally, for the grid `π_N`: an `ℝ^d`-valued process
`W` on `[0, T]` with every `W_t ∈ L²(𝓕_t)`, measurable jointly in `(ω, t)`, a martingale for
`𝓕` on `[0, T]`, whose grid increments satisfy `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d` almost surely for
every `i < N`. -/
structure IsContinuousDriver (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (W : ℝ → Ω → Vec d) : Prop where
  adaptedL2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (W t)
  measurable : Measurable fun p : Ω × ℝ => W p.2 p.1
  martingale : IsMartingaleOn P 𝓕 T W
  condCov : ∀ i : Fin N,
    P[fun ω => Mat.outer (increment (gridValues T N W) i ω) (increment (gridValues T N W) i ω)
      | 𝓕 (gridTime T N i)] =ᵐ[P] fun _ => stepSize T N • Mat.identity d

end Bridges

end MVFBSDE
