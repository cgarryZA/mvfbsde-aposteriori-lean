/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2

/-!
# Corollary 2.2 read literally with one driver

The uniqueness claim of Corollary 2.2 of the paper (arXiv v3; Corollary 2.5 of the journal
version) read literally on `[0, T]` with a single driving martingale `W` on `[0, T]` that serves
every grid `π_N`: the statement `uniqueness_bwd_imp_literal` with the family `N ↦ W^N` replaced
by one process `W` that is a driver for every `N ≥ 1`, given with the space, the filtration and
the generator, before `N₀`.
-/

namespace MVFBSDE.PaperSpec

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) as printed, read literally
with one driver: the statement of `uniqueness_bwd_imp_literal` for a single driving martingale
`W` on `[0, T]` that serves every grid `π_N`, given with the space, the filtration and the
generator, before `N₀`; two solutions agree almost surely at every grid time. -/
def uniqueness_bwd_imp_single : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
  ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m),
    Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X Y Z M) →
    Bridges.LiteralInSN P 𝓕 T N W X' Y' Z' M' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X' Y' Z' M') →
    (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')

/-- The statement of `uniqueness_bwd_imp_single` for generators that are also adapted
(`Generator.IsAdapted`): the correction of the reading with one driver. -/
def uniqueness_bwd_imp_single_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen → gen.IsAdapted 𝓕 T →
  ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
  ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m),
    Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X Y Z M) →
    Bridges.LiteralInSN P 𝓕 T N W X' Y' Z' M' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X' Y' Z' M') →
    (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')

end MVFBSDE.PaperSpec
