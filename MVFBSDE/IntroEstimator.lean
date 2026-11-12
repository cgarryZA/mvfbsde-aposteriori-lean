/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Estimator

/-!
# The estimator of the Introduction

The a posteriori error estimator (1.2) of the Introduction (arXiv v3, lines 487–533) of an
approximation `(X̂, Ŷ, Ẑ)` given at the points of a time grid `t_0 < … < t_N`, with the steps
`Δ_i = t_{i+1} - t_i` and the increments `ΔW_i = W_{t_{i+1}} - W_{t_i}` of the driving process.
It has no orthogonal martingale term; Section 3 notes that the estimator (3.1) reduces to it on
the uniform grid when `M̂ = 0`.

The grid is a family `t : Fin (N + 1) → ℝ` of real numbers, the driving process is given by its
values at the grid points, and the coefficients are those of a `Generator`, whose randomness
in `ω` the Introduction's coefficients need not use.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The estimator (1.2) of an approximation `(X̂, Ŷ, Ẑ)` on the grid `t_0, …, t_N` for the
initial value `ξ₀`, the generator `gen` and the driving process `W` at the grid points: the sum
of `𝔼|X̂_0 - ξ₀|²`, `𝔼|Ŷ_N - g(X̂_N, ℙ_{X̂_N})|²`,
`max_{i<N} 𝔼|X̂_{i+1} - X̂_0 - ∑_{j=0}^{i} (b(t_j, Θ̂_j, ℙ_{Θ̂_j}) Δ_j
+ σ(t_j, Θ̂_j, ℙ_{Θ̂_j}) ΔW_j)|²` and
`max_{i<N} 𝔼|Ŷ_{i+1} - Ŷ_0 + ∑_{j=0}^{i} (f(t_j, Θ̂_j, ℙ_{Θ̂_j}) Δ_j
- Ẑ_j ΔW_j)|²`,
where `Θ̂_j = (X̂_j, Ŷ_j, Ẑ_j)` (`Tuple.Θ` of `(X̂, Ŷ, Ẑ, 0)`) and
`Δ_j = t_{j+1} - t_j`. -/
def introEstimator (P : Measure Ω) (t : Fin (N + 1) → ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (X : Fin (N + 1) → Ω → Vec n)
    (Y : Fin (N + 1) → Ω → Vec m) (Z : Fin N → Ω → Mat m d) : ℝ≥0∞ :=
  meanSq P (fun ω => X 0 ω - ξ₀ ω)
    + meanSq P (fun ω => Y (Fin.last N) ω
        - gen.g ω (X (Fin.last N) ω) (law P (X (Fin.last N))))
    + (⨆ i : Fin N, meanSq P fun ω => X i.succ ω - X 0 ω
        - ∑ j ∈ Finset.Iic i,
            ((t j.succ - t j.castSucc) • gen.b ω (t j.castSucc)
                ((Tuple.ofTriple X Y Z).Θ j ω) (law P ((Tuple.ofTriple X Y Z).Θ j))
              + Mat.mulVec (gen.σ ω (t j.castSucc)
                ((Tuple.ofTriple X Y Z).Θ j ω) (law P ((Tuple.ofTriple X Y Z).Θ j)))
                (increment W j ω)))
    + (⨆ i : Fin N, meanSq P fun ω => Y i.succ ω - Y 0 ω
        + ∑ j ∈ Finset.Iic i,
            ((t j.succ - t j.castSucc) • gen.f ω (t j.castSucc)
                ((Tuple.ofTriple X Y Z).Θ j ω) (law P ((Tuple.ofTriple X Y Z).Θ j))
              - Mat.mulVec (Z j ω) (increment W j ω)))

end MVFBSDE
