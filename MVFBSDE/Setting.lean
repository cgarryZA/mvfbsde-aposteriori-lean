/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Process.Filtration

/-!
# The probability space, the grid and the driving martingale

The setting of Sections 2 and 3 of the paper (arXiv v3, lines 729–774 and 865–873): a terminal
time `T > 0`, a probability space `(Ω, 𝓕, ℙ)` with a filtration `(𝓕_t)_{t ∈ [0,T]}`, the uniform
grid `π_N = {t_i = i τ_N}` with `τ_N = T/N`, the conditional expectations `𝔼_i = 𝔼[· | 𝓕_{t_i}]`,
the difference operator `ΔU_i = U_{i+1} - U_i`, and a driving martingale `W` with
`𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d`.

The probability space is `(Ω, m0, P)` with `P` a measure (statements add
`IsProbabilityMeasure P`), the filtration is `𝓕 : Filtration ℝ m0`, and only its values at grid
times enter. A process on the grid is a family indexed by `Fin (N + 1)` (the times
`t_0, …, t_N`) or by `Fin N` (the times `t_0, …, t_{N-1}`); its value at index `i` is a random
variable `Ω → E`. Statements take `1 ≤ N`; at `N = 0` the step `T / N` is `0`.

* `stepSize T N` is `τ_N`, and `gridTime T N k` is `t_k = k τ_N`.
* `increment U i` is `ΔU_i`.
* `meanSq P U` is `𝔼|U|²`, valued in `[0, ∞]`.
* `MemL2At P m X` says `X ∈ L²(m; E)`, and `GridAdaptedL2` says this of every value of a grid
  process at its grid σ-algebra.
* `IsGridMartingale` is the martingale property for the grid σ-algebras `(𝓕_{t_i})_i`.
* `IsDrivingMartingale` collects the conditions on `W`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]

/-- The step size `τ_N = T / N` of the uniform grid `π_N` of `[0, T]`. -/
def stepSize (T : ℝ) (N : ℕ) : ℝ := T / N

/-- The grid time `t_k = k τ_N` of the uniform grid `π_N` of `[0, T]`. -/
def gridTime (T : ℝ) (N : ℕ) (k : ℕ) : ℝ := k * stepSize T N

/-- The difference `ΔU_i = U_{i+1} - U_i` of a process `U` on the grid `t_0, …, t_N`,
for `i ∈ {0, …, N - 1}`. -/
def increment {N : ℕ} (U : Fin (N + 1) → Ω → E) (i : Fin N) : Ω → E :=
  fun ω => U i.succ ω - U i.castSucc ω

@[simp] lemma increment_apply {N : ℕ} (U : Fin (N + 1) → Ω → E) (i : Fin N) (ω : Ω) :
    increment U i ω = U i.succ ω - U i.castSucc ω := rfl

/-- The second moment `𝔼|U|²` of a random variable, as an element of `[0, ∞]`. -/
def meanSq (P : Measure Ω) (U : Ω → E) : ℝ≥0∞ := ∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P

/-- `X ∈ L²(m; E)`: `X` is strongly measurable for the σ-algebra `m` and square integrable. -/
def MemL2At (P : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → E) : Prop :=
  StronglyMeasurable[m] X ∧ MemLp X 2 P

/-- A process on the grid lies in `L²(𝓕_{t_i})` at every grid index `i`: it is adapted to the grid
σ-algebras and square integrable. The index type `Fin k` is `Fin (N + 1)` or `Fin N`. -/
def GridAdaptedL2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) {k : ℕ}
    (U : Fin k → Ω → E) : Prop :=
  ∀ i : Fin k, MemL2At P (𝓕 (gridTime T N i)) (U i)

/-- A martingale for the grid σ-algebras `(𝓕_{t_i})_{i ≤ N}`: adapted, integrable, and
`𝔼_i[U_{i+1}] = U_i` almost surely for every `i < N`. -/
structure IsGridMartingale [NormedSpace ℝ E] [CompleteSpace E] (P : Measure Ω)
    (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (U : Fin (N + 1) → Ω → E) : Prop where
  adapted : ∀ i : Fin (N + 1), StronglyMeasurable[𝓕 (gridTime T N i)] (U i)
  integrable : ∀ i : Fin (N + 1), Integrable (U i) P
  condExp_succ : ∀ i : Fin N, P[U i.succ | 𝓕 (gridTime T N i)] =ᵐ[P] U i.castSucc

/-- The driving martingale on the grid `π_N`: an `ℝ^d`-valued process `W_0, …, W_N`, square
integrable and adapted to the grid σ-algebras, a martingale for them, with the conditional
covariance `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d` almost surely for every `i < N`. -/
structure IsDrivingMartingale (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) {d : ℕ}
    (W : Fin (N + 1) → Ω → Vec d) : Prop where
  adaptedL2 : GridAdaptedL2 P 𝓕 T N W
  martingale : IsGridMartingale P 𝓕 T N W
  condCov : ∀ i : Fin N,
    P[fun ω => Mat.outer (increment W i ω) (increment W i ω) | 𝓕 (gridTime T N i)]
      =ᵐ[P] fun _ => stepSize T N • Mat.identity d

/-- In dimension one the conditional covariance condition says `𝔼[w² | m] = c`: the
`1 × 1` matrix `𝔼[w w^* | m]` equals `c I_1` exactly when its entry does. -/
lemma condExp_outer_eq_smul_identity_iff_one {m : MeasurableSpace Ω} {P : Measure Ω}
    (w : Ω → Vec 1) (hw : Integrable (fun ω => w ω 0 ^ 2) P) (c : ℝ) :
    (P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity 1) ↔
      (P[fun ω => w ω 0 ^ 2 | m] =ᵐ[P] fun _ => c) := by
  -- the entry map `Mat 1 1 → ℝ` and its inverse `ℝ → Mat 1 1`
  let e : Mat 1 1 →L[ℝ] ℝ := EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1))
  let s : ℝ →L[ℝ] Mat 1 1 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Mat.identity 1)
  have hout : (fun ω => Mat.outer (w ω) (w ω)) = s ∘ fun ω => w ω 0 ^ 2 := by
    funext ω; ext ⟨i, j⟩
    fin_cases i; fin_cases j
    simp [s, Mat.identity, sq]
  have hse : ∀ r : ℝ, e (s r) = r := by intro r; simp [e, s, Mat.identity]
  constructor
  · intro h
    rw [hout] at h
    have h1 := e.comp_condExp_comm (m := m) (s.integrable_comp hw)
    simp only [Function.comp_def, hse] at h1
    filter_upwards [h, h1] with ω hω h1ω
    simp only [Function.comp_def] at hω
    rw [← h1ω, hω]
    simp [e, Mat.identity]
  · intro h
    rw [hout]
    filter_upwards [h, s.comp_condExp_comm (m := m) hw] with ω hω h1ω
    rw [← h1ω]
    simp [hω, s]

end MVFBSDE
