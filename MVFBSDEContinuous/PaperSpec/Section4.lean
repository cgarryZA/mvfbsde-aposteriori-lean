/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Equation
import MVFBSDEContinuous.Error
import MVFBSDEContinuous.DeepBSDE
import MVFBSDE.Estimator
import MVFBSDE.Scheme
import MVFBSDE.SpectralNorm

/-!
# Statements of Section 4

The claims of Section 4 of the paper (arXiv v3), each a closed proposition written from the
printed statement: the time discretisation error (Proposition 4.1), the a posteriori estimates
for the continuous MV-FBSDE (Theorem 4.2, its four inequalities together and one by one), the
bound for the Deep BSDE Solver (Corollary 4.3), and the formal claims of Remarks 4.1 and 4.3.

Every statement is posed in a Brownian setting `S` (the motion `W`, the initial σ-algebra `𝓕₀`
and the filtration `S.filtration`), under (H.1) for that filtration and (H.2), and, where the
paper speaks of the solution of (1.1), for every triple `(X, Y, Z)` that solves it
(`SolvesMVFBSDE`). The discrete equation (2.1) is driven by the grid values `S.gridW T N` of
`W`. The constants come where the paper puts them: after the data and the solution, before the
threshold on `N`.

A claim whose proof needs adapted coefficients, which (H.1) does not state, has a proposition as
printed and one with `Generator.IsAdapted` added (suffix `_adapted`). The bound of the estimator
by `ERR` in Theorem 4.2 is stated as printed and corrected with `ERR_π`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Proposition 4.1 (Proposition 4.2 of the journal version), as printed: under (H.1) and (H.2)
with modulus `ω̄`, for a solution `(X, Y, Z)` of (1.1) there is `C > 0` such that for all large
`N` every solution `(X^π, Y^π, Z^π, M^π)` of (2.1) on `π_N` satisfies
`max_{i ≤ N} (𝔼|X_{t_i} - X^π_i|² + 𝔼|Y_{t_i} - Y^π_i|²) + ∑_{i<N} 𝔼|Z̄_i - Z^π_i|² τ_N
+ 𝔼|M^π_N|² ≤ C (ω̄(τ_N)² + R_π(X, Y, Z))`. -/
def time_error : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients: the
statement of `time_error` for generators that are also adapted (`Generator.IsAdapted`). -/
def time_error_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)

/-- Theorem 4.2 (Theorem 4.3 of the journal version), as printed: under (H.1) and (H.2), for a
solution `(X, Y, Z)` of (1.1) there is `C > 0` such that for all large `N` and every triple
`(X̂, Ŷ, Ẑ) ∈ 𝒮_N^0`, with `R = ω̄(τ_N)² + R_π(X, Y, Z)`, `ERR ≤ C (R + ℰ_π)`,
`ℰ_π ≤ C (R + ERR)`, `ERR_π ≤ C (R + ℰ_π)` and `ℰ_π ≤ C (R + ERR_π)`. -/
def a_posterior_conts : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errCont P T N X Y Z Xh Yh Zh) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- Theorem 4.2 (Theorem 4.3 of the journal version), corrected: with adapted coefficients
(`Generator.IsAdapted`), the three inequalities `ERR ≤ C (R + ℰ_π)`, `ERR_π ≤ C (R + ℰ_π)` and
`ℰ_π ≤ C (R + ERR_π)` of `a_posterior_conts`, without the bound of `ℰ_π` by `ERR`. -/
def a_posterior_conts_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version), as
printed: under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) there is `C > 0` such that
for all large `N` and every triple `(X̂, Ŷ, Ẑ) ∈ 𝒮_N^0`,
`ERR(X̂, Ŷ, Ẑ) ≤ C (ω̄(τ_N)² + R_π(X, Y, Z) + ℰ_π(X̂, Ŷ, Ẑ))`. -/
def efficient_T : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh))

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients: the statement of `efficient_T` for generators that are also adapted
(`Generator.IsAdapted`). -/
def efficient_T_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh))

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), as printed:
under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) there is `C > 0` such that for all
large `N` and every triple `(X̂, Ŷ, Ẑ) ∈ 𝒮_N^0`,
`ℰ_π(X̂, Ŷ, Ẑ) ≤ C (ω̄(τ_N)² + R_π(X, Y, Z) + ERR(X̂, Ŷ, Ẑ))`. -/
def reliable_T : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errCont P T N X Y Z Xh Yh Zh)

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), corrected:
with adapted coefficients (`Generator.IsAdapted`) and the grid error `ERR_π` in place of `ERR`,
`ℰ_π(X̂, Ŷ, Ẑ) ≤ C (ω̄(τ_N)² + R_π(X, Y, Z) + ERR_π(X̂, Ŷ, Ẑ))`. -/
def reliable_T_errGrid_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version), as printed: the two
displays hold with `ERR_π` in place of `ERR`, that is, under (H.1) and (H.2) there is `C > 0`
such that for all large `N` and every triple `(X̂, Ŷ, Ẑ) ∈ 𝒮_N^0`,
`ERR_π ≤ C (ω̄(τ_N)² + R_π + ℰ_π)` and `ℰ_π ≤ C (ω̄(τ_N)² + R_π + ERR_π)`. -/
def a_posterior_conts_errGrid : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients: the statement of `a_posterior_conts_errGrid` for generators that are also adapted
(`Generator.IsAdapted`). -/
def a_posterior_conts_errGrid_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- Corollary 4.3 (Corollary 4.5 of the journal version), as printed: under (H.1) and (H.2), for
trial families `𝒞_N = 𝒴_N × ∏_{i<N} 𝒵_{N,i}` of measurable functions of linear growth and a
solution `(X, Y, Z)` of (1.1), there is `C > 0` such that for all large `N` and every
`(y₀, z) ∈ 𝒞_N` the output of the Deep BSDE scheme satisfies
`ERR(X̂^{y,z}, Ŷ^{y,z}, Ẑ^{y,z}) ≤ C (ω̄(τ_N)² + R_π(X, Y, Z)
+ 𝔼|Ŷ^{y,z}_N - g(X̂^{y,z}_N, ℙ_{X̂^{y,z}_N})|²)`. -/
def deep_bsde : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW T N) c)
            (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW T N) c)

/-- Corollary 4.3 (Corollary 4.5 of the journal version) with adapted coefficients: the
statement of `deep_bsde` for generators that are also adapted (`Generator.IsAdapted`). -/
def deep_bsde_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW T N) c)
            (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW T N) c)

/-- Remark 4.1, the vanishing of the path regularity, as printed: under (H.1) and (H.2), for a
solution `(X, Y, Z)` of (1.1), `R_π(X, Y, Z) → 0` as `τ_N → 0`, that is, as `N → ∞`. -/
def rmkR_vanishing : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      Tendsto (fun N : ℕ => pathRegularity P S.filtration T N X Y Z) atTop (𝓝 0)

/-- Remark 4.1, the rate under decoupling fields, as printed: under (H.1) and (H.2), if a
solution `(X, Y, Z)` of (1.1) has decoupling fields `𝒰, 𝒱` (`Y_t = 𝒰(t, X_t, ℙ_{X_t})` and
`Z_t = 𝒱(t, X_t, ℙ_{X_t})` for `t ∈ [0, T]`) that are `1/2`-Hölder in time and Lipschitz in the
state and the law, then `R_π(X, Y, Z) = O(τ_N)`. -/
def rmkR_rate_decoupling : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
    ∀ (U : ℝ → Vec n → Measure (Vec n) → Vec m) (V : ℝ → Vec n → Measure (Vec n) → Mat m d),
      (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => U t (X t ω) (law P (X t))) →
      (∀ t ∈ Set.Icc 0 T, Z t =ᵐ[P] fun ω => V t (X t ω) (law P (X t))) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
        ‖U t x μ - U s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ) ∧
          ‖V t x μ - V s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ)) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
        ‖U t x μ - U t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal) ∧
          ‖V t x μ - V t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N)

/-- Remark 4.3 (Remark 4.6 of the journal version), the stability of the Euler scheme, as
printed: under (H.1) and (H.2), for trial families as in Corollary 4.3, there is `C > 0` such
that for all large `N`, every `(y₀, z) ∈ 𝒞_N` and every solution `(X^π, Y^π, Z^π, M^π)` of (2.1)
on `π_N`, `max_{i ≤ N} (𝔼|X̂^{y,z}_i - X^π_i|² + 𝔼|Ŷ^{y,z}_i - Y^π_i|²)
≤ C (𝔼|Ŷ^{y,z}_0 - Y^π_0|² + ∑_{i<N} 𝔼|Ẑ^{y,z}_i - Z^π_i|² τ_N + 𝔼|M^π_N|²)`. -/
def rmk43_euler : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        (⨆ i : Fin (N + 1),
            meanSq P (fun ω => deepX P T N ξ₀ gen (S.gridW T N) c i ω - u.X i ω)
              + meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c i ω - u.Y i ω))
          ≤ ENNReal.ofReal C * (meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c 0 ω
                - u.Y 0 ω)
            + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW T N) c i ω - u.Z i ω)
                * ENNReal.ofReal (stepSize T N)
            + meanSq P (u.M (Fin.last N)))

/-- Remark 4.3 (Remark 4.6 of the journal version), the stability of the Euler scheme, with
adapted coefficients: the statement of `rmk43_euler` for generators that are also adapted
(`Generator.IsAdapted`). -/
def rmk43_euler_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        (⨆ i : Fin (N + 1),
            meanSq P (fun ω => deepX P T N ξ₀ gen (S.gridW T N) c i ω - u.X i ω)
              + meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c i ω - u.Y i ω))
          ≤ ENNReal.ofReal C * (meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c 0 ω
                - u.Y 0 ω)
            + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW T N) c i ω - u.Z i ω)
                * ENNReal.ofReal (stepSize T N)
            + meanSq P (u.M (Fin.last N)))

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, as printed:
under the hypotheses of Corollary 4.3 there is `C > 0` such that for all large `N`, the infimum
over `𝒞_N` of the terminal loss equals that of `ℰ_π(X̂^{y,z}, Ŷ^{y,z}, Ẑ^{y,z})`, and the latter
is at most `C (ω̄(τ_N)² + R_π(X, Y, Z)
+ inf_{𝒞_N} (𝔼|Ŷ^{y,z}_0 - Y_0|² + ∑_{i<N} 𝔼|Ẑ^{y,z}_i - Z̄_i|² τ_N))`. -/
def rmk43_loss : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), terminalLoss P T N ξ₀ gen (S.gridW T N) c) =
          (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW T N) (deepTuple P T N ξ₀ gen (S.gridW T N) c)) ∧
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW T N) (deepTuple P T N ξ₀ gen (S.gridW T N) c))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
                (meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c 0 ω - Y 0 ω)
                  + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW T N) c i ω
                      - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N)))

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, with adapted
coefficients: the statement of `rmk43_loss` for generators that are also adapted
(`Generator.IsAdapted`). -/
def rmk43_loss_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), terminalLoss P T N ξ₀ gen (S.gridW T N) c) =
          (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW T N) (deepTuple P T N ξ₀ gen (S.gridW T N) c)) ∧
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW T N) (deepTuple P T N ξ₀ gen (S.gridW T N) c))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
                (meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c 0 ω - Y 0 ω)
                  + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW T N) c i ω
                      - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N)))

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 (Proposition 4.2 of the
journal version), as printed: the constant `C` of `time_error` depends only on
`T, α, β₁, β₂, L` and the spectral norms of `G`, of `(G^*G)^{-1}G^*` when `m ≥ n` and of
`(GG^*)^{-1}G` when `n ≥ m`; it is chosen before the dimensions, the space, the generator, the
modulus `ω̄` of (H.2) and the solution. The threshold `N₀` comes after the solution. -/
def time_error_constant_dependence : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 (Proposition 4.2 of the
journal version) with adapted coefficients: the statement of `time_error_constant_dependence` for
generators that are also adapted (`Generator.IsAdapted`). -/
def time_error_constant_dependence_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 (Theorem 4.3 of the journal
version), as printed: the four inequalities of `a_posterior_conts` hold with one constant `C`
that depends only on `T, α, β₁, β₂, L` and the three spectral norms of Remark 3.1, chosen before
the dimensions, the space, the generator, the modulus `ω̄` and the solution. -/
def a_posterior_conts_constant_dependence : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errCont P T N X Y Z Xh Yh Zh) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 (Theorem 4.3 of the journal
version), corrected: with adapted coefficients (`Generator.IsAdapted`), the three inequalities of
`a_posterior_conts_adapted` (`ERR ≤ C (R + ℰ_π)`, `ERR_π ≤ C (R + ℰ_π)`, `ℰ_π ≤ C (R + ERR_π)`)
with a constant chosen as in `a_posterior_conts_constant_dependence`. -/
def a_posterior_conts_constant_dependence_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 (Corollary 4.5 of the
journal version), as printed: the constant `C` of `deep_bsde` depends only on `T, α, β₁, β₂, L`
and the three spectral norms of Remark 3.1, chosen before the dimensions, the space, the
generator, the modulus `ω̄`, the trial families and the solution. -/
def deep_bsde_constant_dependence : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW T N) c)
            (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW T N) c)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 (Corollary 4.5 of the
journal version) with adapted coefficients: the statement of `deep_bsde_constant_dependence` for
generators that are also adapted (`Generator.IsAdapted`). -/
def deep_bsde_constant_dependence_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW T N) c)
            (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW T N) c)

end MVFBSDE.PaperSpec
