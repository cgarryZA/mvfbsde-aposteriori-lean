/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Setting
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The errors `ERR`, `ERR_π` and the path regularity `R_π`

The quantities of Section 4 of the paper (arXiv v3, lines 2400–2590) that compare a continuous
process `(X, Y, Z)` on `[0, T]` with a triple `(X̂, Ŷ, Ẑ)` on the grid `π_N`. Expectations of
squares are in `[0, ∞]` (`meanSq`, `∫⁻`), maxima over times in `[t_i, t_{i+1}]` are suprema, and
`X_i` for the continuous process is `X_{t_i}`.

* `zBar 𝓕 T N Z i` is `Z̄_i = τ_N⁻¹ 𝔼_i[∫_{t_i}^{t_{i+1}} Z_s ds]`.
* `errCont` is `ERR(X̂, Ŷ, Ẑ)`: over `i < N` and `t ∈ [t_i, t_{i+1}]`, against `X̂_i, Ŷ_i`; the
  values `X̂_N, Ŷ_N` do not enter.
* `errGrid` is `ERR_π(X̂, Ŷ, Ẑ)`: over the grid points `i = 0, …, N`, with `Z̄_i` for `Z`.
* `pathRegularity` is `R_π(X, Y, Z)`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The `𝓕_{t_i}`-conditional time average `Z̄_i = τ_N⁻¹ 𝔼_i[∫_{t_i}^{t_{i+1}} Z_s ds]` of a
process `Z` over the `i`-th step of `π_N`, for `i < N`. -/
def zBar (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (Z : ℝ → Ω → Mat m d)
    (i : Fin N) (ω : Ω) : Mat m d :=
  (stepSize T N)⁻¹ • P[fun ω' => ∫ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), Z s ω'
    | 𝓕 (gridTime T N i)] ω

/-- The squared error `ERR(X̂, Ŷ, Ẑ)` (Section 4, lines 2480–2512) of a triple on `π_N` against
processes `(X, Y, Z)` on `[0, T]`:
`max_{i<N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t - X̂_i|² + 𝔼|Y_t - Ŷ_i|²)
+ ∑_{i<N} 𝔼 ∫_{t_i}^{t_{i+1}} |Z_t - Ẑ_i|² dt`. -/
def errCont (P : Measure Ω) (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
    (Zh : Fin N → Ω → Mat m d) : ℝ≥0∞ :=
  (⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
      meanSq P (fun ω => X t ω - Xh i.castSucc ω) + meanSq P (fun ω => Y t ω - Yh i.castSucc ω))
    + ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
        ‖Z t ω - Zh i ω‖ₑ ^ 2 ∂volume ∂P

/-- The squared error `ERR_π(X̂, Ŷ, Ẑ)` on the grid (Section 4, lines 2513–2543) of a triple on
`π_N` against processes `(X, Y, Z)` on `[0, T]`:
`max_{i ≤ N} (𝔼|X_{t_i} - X̂_i|² + 𝔼|Y_{t_i} - Ŷ_i|²) + ∑_{i<N} 𝔼|Z̄_i - Ẑ_i|² τ_N`, with
`Z̄_i = zBar P 𝓕 T N Z i`. -/
def errGrid (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n)
    (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (Xh : Fin (N + 1) → Ω → Vec n)
    (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) : ℝ≥0∞ :=
  (⨆ i : Fin (N + 1), meanSq P (fun ω => X (gridTime T N i) ω - Xh i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω - Yh i ω))
    + ∑ i : Fin N, meanSq P (fun ω => zBar P 𝓕 T N Z i ω - Zh i ω) *
        ENNReal.ofReal (stepSize T N)

/-- The path regularity `R_π(X, Y, Z)` (Section 4, lines 2553–2590) of processes on `[0, T]`:
`max_{i<N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t - X_{t_i}|² + 𝔼|Y_t - Y_{t_i}|²)
+ ∑_{i<N} 𝔼 ∫_{t_i}^{t_{i+1}} |Z_t - Z̄_i|² dt`. -/
def pathRegularity (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n)
    (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) : ℝ≥0∞ :=
  (⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
      meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
        + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω))
    + ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
        ‖Z t ω - zBar P 𝓕 T N Z i ω‖ₑ ^ 2 ∂volume ∂P

/-- The grid error of the grid values of `(X, Y)` with `Ẑ = Z̄` is zero. -/
@[simp] lemma errGrid_self (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    errGrid P 𝓕 T N X Y Z (fun i => X (gridTime T N i)) (fun i => Y (gridTime T N i))
      (zBar P 𝓕 T N Z) = 0 := by
  simp [errGrid, meanSq]

/-- A process constant in time has zero path regularity in `X` and `Y`, and `R_π` reduces to the
`Z` term. -/
lemma pathRegularity_const_XY (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (x : Ω → Vec n) (y : Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    pathRegularity P 𝓕 T N (fun _ => x) (fun _ => y) Z =
      ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
        ‖Z t ω - zBar P 𝓕 T N Z i ω‖ₑ ^ 2 ∂volume ∂P := by
  simp [pathRegularity, meanSq]

/-- `ERR` against the grid values of constant processes with `Z = Ẑ` on each step is zero:
the values `X̂_N, Ŷ_N` never enter `ERR`. -/
lemma errCont_const (P : Measure Ω) (T : ℝ) (N : ℕ) (x : Ω → Vec n) (y : Ω → Vec m)
    (XhN : Ω → Vec n) (YhN : Ω → Vec m) (z : Ω → Mat m d) :
    errCont P T N (fun _ => x) (fun _ => y) (fun _ => z)
      (Fin.lastCases XhN fun _ => x) (Fin.lastCases YhN fun _ => y) (fun _ => z) = 0 := by
  simp [errCont, meanSq]

end MVFBSDE
