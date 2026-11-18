/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Justified
import MVFBSDE.LiteralSpace

/-!
# Proposition 2.4 on `[0, T]` for one grid and one driver, adapted coefficients

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) fixes one `N ≥ N₀`, with
`N₀` the number of Proposition 2.1, and one system (2.3): its hypothesis and its conclusion are
unique solvability of (2.3) for all sources in the solution space `𝒮_N` of Definition 2.1. Here
`𝒮_N` is read on the whole interval `[0, T]` (`Bridges.LiteralInSN`), the driver is one
martingale `W` on `[0, T]` for that `N` (`Bridges.IsContinuousDriver`), and the coefficients are
adapted (`Generator.IsAdapted`), the standing assumption of the paper. The constants `C` of
Proposition 2.1 and `c₀` are chosen from `T, G, α, β₁, β₂, L` as in
`moc_bwd_imp_dependence_inherited_adapted`.

* `LiteralUniquelySolvable`: (2.3) at `λ` on the grid values of `W` has, for all admissible
  sources, a solution in the literal `𝒮_N`, and two such solutions have the same grid tuple
  almost surely.
* `moc_bwd_imp_original_adapted`: Proposition 2.4 on `[0, T]` with adapted coefficients, for one
  `N` and one driver.
* `moc_bwd_imp_original_adapted_family`: the same with a family `N ↦ W^N` of drivers on `[0, T]`
  given before `N₀`.
-/

namespace MVFBSDE.PaperSpec

open MeasureTheory

/-- The system (2.3) at `λ` on the grid values of a driver `W` on `[0, T]` is uniquely solvable
in the solution space of Definition 2.1 on `[0, T]` for all sources: for all admissible sources
there are processes `X, Y, Z, M` on `[0, T]` in the literal `𝒮_N` whose grid tuple solves (2.3),
and the grid tuples of two such members agree almost surely at every grid time. -/
def LiteralUniquelySolvable {n m d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ)
    (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (W : ℝ → Ω → Vec d) : Prop :=
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N W X Y Z M ∧
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
        (Bridges.literalTuple T N X Y Z M)) ∧
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
      (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
        (Bridges.literalTuple T N X Y Z M) →
      Bridges.LiteralInSN P 𝓕 T N W X' Y' Z' M' →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
        (Bridges.literalTuple T N X' Y' Z' M') →
      (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) with the solution space
of Definition 2.1 on `[0, T]` and adapted coefficients: there are a constant `C > 0` of
Proposition 2.1 and `c₀ ∈ (0, 1)`, both chosen from `T, G, α, β₁, β₂, L`, such that the estimate
of Proposition 2.1 holds with `C` from some threshold for every adapted generator satisfying its
hypotheses, and for every space, adapted generator satisfying (H.1), threshold `N₀ ≥ 1` from
which that estimate holds with `C`, `N ≥ N₀`, driver `W` on `[0, T]` for `N` and `λ₀ ∈ [0, 1)`,
unique solvability of (2.3) at `λ₀` in the literal `𝒮_N` for all sources gives it at every
`λ ∈ [λ₀, λ₀ + c₀] ∩ [0, 1]`. -/
def moc_bwd_imp_original_adapted : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ C : ℝ, 0 < C ∧ ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  UniformStabilityAdapted n m T G α β₁ β₂ L C ∧
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
  ∀ N₀ : ℕ, 1 ≤ N₀ → StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C →
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : ℝ → Ω → Vec d, Bridges.IsContinuousDriver P 𝓕 T N W →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    LiteralUniquelySolvable P 𝓕 T N G β₁ β₂ lam₀ ξ₀ gen W →
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
    LiteralUniquelySolvable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) with the solution space
of Definition 2.1 on `[0, T]`, adapted coefficients and a family `N ↦ W^N` of drivers on
`[0, T]`: the statement of `moc_bwd_imp_original_adapted` with the driver of the grid `π_N`
taken from the family. -/
def moc_bwd_imp_original_adapted_family : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ C : ℝ, 0 < C ∧ ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  UniformStabilityAdapted n m T G α β₁ β₂ L C ∧
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∀ N₀ : ℕ, 1 ≤ N₀ → StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C →
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    LiteralUniquelySolvable P 𝓕 T N G β₁ β₂ lam₀ ξ₀ gen (W N) →
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
    LiteralUniquelySolvable P 𝓕 T N G β₁ β₂ lam ξ₀ gen (W N)

end MVFBSDE.PaperSpec
