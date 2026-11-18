/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.AppendixA3Literal

/-!
# Lemma A.3 with the constant fixed after the dimension

Lemma A.3 of the paper (arXiv v3; the same number in the journal version) under (H.1), which
fixes the dimensions `n`, `m`, `d` before the constants of the lemma. The statements here are
those of `a_prior_time_error` and `a_prior_time_error_literal` with the quantifier over `d`
moved before the constant `C`, and, in the `_setting` forms, also the probability space with its
filtration and Brownian motion, which the paper fixes before (H.1). The generator, the initial
value, the modulus of (H.2), the grid and the solutions stay after `C`, which the paper lets
depend only on `ε₁`, `ε₂` and the constants of (H.1).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Lemma A.3 as printed, with the constant allowed to depend on the dimension `d`: the
statement of `a_prior_time_error` with the quantifier over `d` placed, as in (H.1), with `n` and
`m` before the constant `C`. -/
def a_prior_time_error_dim : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDE S T ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u

/-- Lemma A.3 as printed, with the constant allowed to depend on the dimension `d` and on the
Brownian setting: the statement of `a_prior_time_error_dim` with the probability space, its
filtration and its Brownian motion fixed before the constant `C`. -/
def a_prior_time_error_setting : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDE S T ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u

/-- Lemma A.3 as printed, read literally, with the constant allowed to depend on the dimension
`d`: the statement of `a_prior_time_error_literal` with the quantifier over `d` placed, as in
(H.1), with `n` and `m` before the constant `C`. -/
def a_prior_time_error_literal_dim : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDE S T ξ₀ gen X Y Z →
  ∀ (Xπ : ℝ → Ω → Vec n) (Yπ : ℝ → Ω → Vec m) (Zπ : ℝ → Ω → Mat m d) (Mπ : ℝ → Ω → Vec m),
    Bridges.LiteralInSN P S.filtration T N S.W Xπ Yπ Zπ Mπ →
    SolvesScheme P T N ξ₀ gen (S.gridW T N) (Bridges.literalTuple T N Xπ Yπ Zπ Mπ) →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z
      (Bridges.literalTuple T N Xπ Yπ Zπ Mπ)

/-- Lemma A.3 as printed, read literally, with the constant allowed to depend on the dimension
`d` and on the Brownian setting: the statement of `a_prior_time_error_literal_dim` with the
probability space, its filtration and its Brownian motion fixed before the constant `C`. -/
def a_prior_time_error_literal_setting : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDE S T ξ₀ gen X Y Z →
  ∀ (Xπ : ℝ → Ω → Vec n) (Yπ : ℝ → Ω → Vec m) (Zπ : ℝ → Ω → Mat m d) (Mπ : ℝ → Ω → Vec m),
    Bridges.LiteralInSN P S.filtration T N S.W Xπ Yπ Zπ Mπ →
    SolvesScheme P T N ξ₀ gen (S.gridW T N) (Bridges.literalTuple T N Xπ Yπ Zπ Mπ) →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z
      (Bridges.literalTuple T N Xπ Yπ Zπ Mπ)

end MVFBSDE.PaperSpec
