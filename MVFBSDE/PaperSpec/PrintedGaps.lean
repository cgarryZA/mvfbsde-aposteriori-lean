/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Partition
import MVFBSDE.LiteralSpace

/-!
# Statements as printed: the footnote on non-uniform steps and Proposition 2.4 read literally

* The footnote of the notation paragraph (arXiv v3, lines 776–778) says that similar results
  hold for non-uniform time steps. `MVFBSDE.PaperSpec.NonUniform` reads "similar results" as
  Theorems 3.1 and 3.2 on an arbitrary partition of `[0, T]` and states them with adapted
  coefficients. The propositions here are the same statements with the hypotheses that (H.1)
  prints, without `Generator.IsAdapted`: `nonuniform_error_efficient` and
  `nonuniform_error_reliable`.
* Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) read literally:
  `moc_bwd_imp_literal` is the statement of `moc_bwd_imp` for the solution space of
  Definition 2.1 on `[0, T]` (`Bridges.LiteralInSN`) and a family `N ↦ W^N` of driving
  martingales on `[0, T]` (`Bridges.IsContinuousDriver`), given with the space, the filtration
  and the generator, before `N₀`, as in the other statements with the suffix `_literal`
  (`MVFBSDE.PaperSpec.Section2`). Unique solvability at a value of `λ` means: for all admissible
  sources (grid processes, as only their grid values enter (2.3)) there is a literal member
  solving (2.3) on the grid values of `W^N`, and two such members agree almost surely at every
  grid time.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Theorem 3.1 (efficiency of the estimator) on a non-uniform partition, as printed: under
(H.1)(2) with constant `L` there is `C > 0` depending only on `T` and `L` such that for every
partition `π` of `[0, T]`, every tuple `û` of the solution space of `π` and every solution `u`
of (2.1) on `π`, `ℰ_π(û) / C` is at most the squared error of `û` against `u`. -/
def nonuniform_error_efficient : Prop :=
  ∀ T : ℝ, 0 < T → ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N,
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingaleOn P 𝓕 π W →
      ∀ û : Tuple Ω n m d N, InSNOn P 𝓕 π W û →
      ∀ u : Tuple Ω n m d N, IsSolutionOn P 𝓕 π ξ₀ gen W u →
        estimatorOn P π ξ₀ gen W û / ENNReal.ofReal C ≤ errorSqOn P π û u

/-- Theorem 3.2 (reliability of the estimator) on a non-uniform partition, as printed: under
(H.1) there are `C > 0` and `δ > 0` such that for every partition `π` of `[0, T]` whose steps
are all at most `δ`, every tuple `û` of the solution space of `π` and every solution `u` of
(2.1) on `π`, the squared error of `û` against `u` is at most `C ℰ_π(û)`. -/
def nonuniform_error_reliable : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N,
      (∀ i : Fin N, π.step i ≤ δ) →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingaleOn P 𝓕 π W →
      ∀ û : Tuple Ω n m d N, InSNOn P 𝓕 π W û →
      ∀ u : Tuple Ω n m d N, IsSolutionOn P 𝓕 π ξ₀ gen W u →
        errorSqOn P π û u ≤ ENNReal.ofReal C * estimatorOn P π ξ₀ gen W û

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version), the continuation
step, as printed, read literally: under (H.1), with a family `N ↦ W^N` of driving martingales on
`[0, T]` given before `N₀`, for large `N`, if (2.3) on the grid values of `W^N` is uniquely
solvable in the solution space of Definition 2.1 on `[0, T]` at some `λ₀ ∈ [0, 1)` for all
sources, then there is `c₀ ∈ (0, 1)` such that it is uniquely solvable there for all sources at
every `λ ∈ [λ₀, λ₀ + c₀] ∩ [0, 1]`; two solutions agree almost surely at every grid time. -/
def moc_bwd_imp_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M)) ∧
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
        (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d)
        (M' : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X' Y' Z' M') →
        (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')) →
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M)) ∧
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
      (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d)
      (M' : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M) →
      Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X' Y' Z' M') →
      (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')

end MVFBSDE.PaperSpec
