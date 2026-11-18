/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section3
import MVFBSDE.PaperSpec.PrintedGaps

/-!
# Theorem 3.1 with the setting fixed before the constant

Theorem 3.1 of the paper (arXiv v3; the same number in the journal version) as printed, without
adaptedness, with the probability space, its filtration and the driving martingale fixed before
the constant `C`, as the Notation of Section 2 fixes them before every statement. The statements
are those of `error_efficient_discrete_exp` with the binders moved: the dimensions, `T`, the space
and the filtration, then the driver (a family `N ↦ W^N` of grid drivers; read literally, a family
of drivers on `[0, T]` with the solution space of Definition 2.1 on `[0, T]` (`_literal`), or one
driver on `[0, T]` for every grid (`_single`)), then `L` and `C`, then the initial value and the
generator with (H.1)(2), `N`, the approximation and the solution. The `_fixed` forms give the
initial value and the generator before `C`. The `nonuniform_` forms are those of the footnote's
statement on partitions, `nonuniform_error_efficient`, with a family of drivers on the partitions.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Theorem 3.1 (efficiency of the estimator) as printed, with the setting fixed first: the
statement of `error_efficient_discrete_exp` with the dimensions, `T`, the probability space, the
filtration and a family `N ↦ W^N` of grid driving martingales given before `L` and `C`, and the
initial value, the generator, `N`, `û` and the solution after `C`. -/
def error_efficient_discrete_exp_setting : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : (N : ℕ) → Fin (N + 1) → Ω → Vec d,
        (∀ N : ℕ, 1 ≤ N → IsDrivingMartingale P 𝓕 T N (W N)) →
      ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N (W N) û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen (W N) u →
        estimator P T N ξ₀ gen (W N) û / ENNReal.ofReal C ≤ errorSq P T N û u

/-- Theorem 3.1 as printed, read literally, with the setting fixed first: the statement of
`error_efficient_discrete_exp_setting` for the solution space of Definition 2.1 on `[0, T]` and a
family `N ↦ W^N` of driving martingales on `[0, T]`. -/
def error_efficient_discrete_exp_setting_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M)

/-- Theorem 3.1 as printed, read literally with one driver, with the setting fixed first: the
statement of `error_efficient_discrete_exp_setting_literal` for a single driving martingale `W`
on `[0, T]` that serves every grid `π_N`. -/
def error_efficient_discrete_exp_setting_single : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M)

/-- Theorem 3.1 as printed, with the setting, the initial value and the generator fixed first:
the statement of `error_efficient_discrete_exp_setting` with the initial value and the generator
satisfying (H.1)(2) given before `C`, as the sentence assumes (H.1)(2) before the constant. -/
def error_efficient_discrete_exp_setting_fixed : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : (N : ℕ) → Fin (N + 1) → Ω → Vec d,
        (∀ N : ℕ, 1 ≤ N → IsDrivingMartingale P 𝓕 T N (W N)) →
      ∀ L : ℝ, ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N (W N) û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen (W N) u →
        estimator P T N ξ₀ gen (W N) û / ENNReal.ofReal C ≤ errorSq P T N û u

/-- Theorem 3.1 as printed, read literally, with the setting, the initial value and the
generator fixed first: the statement of `error_efficient_discrete_exp_setting_literal` with the
initial value and the generator satisfying (H.1)(2) given before `C`. -/
def error_efficient_discrete_exp_setting_literal_fixed : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∀ L : ℝ, ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M)

/-- Theorem 3.1 as printed, read literally with one driver, with the setting, the initial value
and the generator fixed first: the statement of `error_efficient_discrete_exp_setting_single`
with the initial value and the generator satisfying (H.1)(2) given before `C`. -/
def error_efficient_discrete_exp_setting_single_fixed : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∀ L : ℝ, ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M)

/-- Theorem 3.1 on a non-uniform partition (the footnote to Theorem 3.1), as printed, with the
setting fixed first: the statement of `nonuniform_error_efficient` with the dimensions, `T`, the
probability space, the filtration and a family `(N, π) ↦ W^{N, π}` of driving martingales on the
partitions given before `L` and `C`, and the initial value, the generator, `N`, `π`, `û` and the
solution after `C`. -/
def nonuniform_error_efficient_setting : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : (N : ℕ) → Partition T N → Fin (N + 1) → Ω → Vec d,
        (∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N, IsDrivingMartingaleOn P 𝓕 π (W N π)) →
      ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N,
      ∀ û : Tuple Ω n m d N, InSNOn P 𝓕 π (W N π) û →
      ∀ u : Tuple Ω n m d N, IsSolutionOn P 𝓕 π ξ₀ gen (W N π) u →
        estimatorOn P π ξ₀ gen (W N π) û / ENNReal.ofReal C ≤ errorSqOn P π û u

/-- Theorem 3.1 on a non-uniform partition, as printed, with the setting, the initial value and
the generator fixed first: the statement of `nonuniform_error_efficient_setting` with the initial
value and the generator satisfying (H.1)(2) given before `C`. -/
def nonuniform_error_efficient_setting_fixed : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0),
      ∀ W : (N : ℕ) → Partition T N → Fin (N + 1) → Ω → Vec d,
        (∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N, IsDrivingMartingaleOn P 𝓕 π (W N π)) →
      ∀ L : ℝ, ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N,
      ∀ û : Tuple Ω n m d N, InSNOn P 𝓕 π (W N π) û →
      ∀ u : Tuple Ω n m d N, IsSolutionOn P 𝓕 π ξ₀ gen (W N π) u →
        estimatorOn P π ξ₀ gen (W N π) û / ENNReal.ofReal C ≤ errorSqOn P π û u

end MVFBSDE.PaperSpec
