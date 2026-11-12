/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Error

/-!
# The grid error with given grid values of the control

The squared error of a numerical solution on the grid `π_N` in which the control enters through
given values `Z_i` at the grid times rather than through the conditional step averages `Z̄_i`
of `errGrid`: the left side of (5.5) of the paper (arXiv v3, lines 3478–3492).

* `errGridAt P T N X Y Zg X̂ Ŷ Ẑ` is
  `max_{i ≤ N}(𝔼|X_{t_i} - X̂_i|² + 𝔼|Y_{t_i} - Ŷ_i|²) + ∑_{i<N} 𝔼|Zg_i - Ẑ_i|² τ_N`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

/-- The squared grid error of `(X̂, Ŷ, Ẑ)` on `π_N` against processes `X, Y` on `[0, T]` and
grid values `Zg_i` of the control:
`max_{i ≤ N}(𝔼|X_{t_i} - X̂_i|² + 𝔼|Y_{t_i} - Ŷ_i|²) + ∑_{i<N} 𝔼|Zg_i - Ẑ_i|² τ_N`. -/
def errGridAt (P : Measure Ω) (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Zg : Fin N → Ω → Mat m d) (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
    (Zh : Fin N → Ω → Mat m d) : ℝ≥0∞ :=
  (⨆ i : Fin (N + 1), meanSq P (fun ω => X (gridTime T N i) ω - Xh i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω - Yh i ω))
    + ∑ i : Fin N, meanSq P (fun ω => Zg i ω - Zh i ω) * ENNReal.ofReal (stepSize T N)

end MVFBSDE
