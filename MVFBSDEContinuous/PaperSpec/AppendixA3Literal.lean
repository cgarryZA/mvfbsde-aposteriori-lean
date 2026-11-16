/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.AppendixA3
import MVFBSDE.LiteralSpace

/-!
# Lemma A.3 read literally

Lemma A.3 of the paper (arXiv v3; the same number in the journal version) with the solution
space of Definition 2.1 read literally on `[0, T]`: the solution of the scheme (2.1) is the grid
tuple of four step processes on `[0, T]` whose `M` and `M W^*` are martingales for the whole
filtration (`Bridges.LiteralInSN`), with the Brownian motion `S.W` of the setting as the driving
martingale. Everything else is as in `a_prior_time_error`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Lemma A.3 as printed, read literally: the statement of `a_prior_time_error` for every
solution of (2.1) on `π_N` that is the grid tuple of a member `(X^π, Y^π, Z^π, M^π)` of the
solution space of Definition 2.1 on `[0, T]` for the Brownian motion of the setting. -/
def a_prior_time_error_literal : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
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

/-- Lemma A.3 read literally with adapted coefficients: the statement of
`a_prior_time_error_literal` for generators that are also adapted (`Generator.IsAdapted`),
which (H.1) does not state. -/
def a_prior_time_error_literal_adapted : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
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
