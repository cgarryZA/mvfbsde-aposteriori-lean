/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.IntroEstimator
import MVFBSDE.SpectralNorm
import MVFBSDE.LiteralSpace

/-!
# Statements of Section 3

The claims of Section 3 of the paper (arXiv v3), each a closed proposition written from the
printed statement: the efficiency and the reliability of the estimator (3.1) (Theorems 3.1 and
3.2), the dependence of the reliability constant (Remark 3.1), the equivalence of the estimator
and the error, the auxiliary processes and the estimator written with them, and the reduction of
(3.1) to the estimator (1.2) of the Introduction.

A proposition with the suffix `_literal` is a printed claim read literally on `[0, T]`: the
solution space of Definition 2.1 consists of step processes on `[0, T]` whose `M` and `M W^*` are
martingales for the whole filtration (`Bridges.LiteralInSN`), and each grid `π_N` has its own
driving martingale `W^N` on `[0, T]` (`Bridges.IsContinuousDriver`), the family `N ↦ W^N` being
given with the space, the filtration and the generator, before the constants.

A claim that needs adapted coefficients, which (H.1) does not state, has a proposition as printed
and one with `Generator.IsAdapted` added (suffix `_adapted`). The dimensions `n, m, d` and `N`
are positive (the paper's `ℕ` starts at `1`), `T > 0`, and `P` is a probability measure.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Theorem 3.1 (efficiency of the estimator), as printed: under (H.1)(2) with constant `L`
there is `C > 0` depending only on `T` and `L` such that for every `N`, every tuple `û ∈ 𝒮_N`
and every solution `u` of (2.1) on `π_N`, `ℰ_π(û) / C` is at most the squared error of `û`
against `u`. -/
def error_efficient_discrete_exp : Prop :=
  ∀ T : ℝ, 0 < T → ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        estimator P T N ξ₀ gen W û / ENNReal.ofReal C ≤ errorSq P T N û u

/-- Theorem 3.1 (efficiency of the estimator) with adapted coefficients: the statement of
`error_efficient_discrete_exp` for generators that are also adapted (`Generator.IsAdapted`). -/
def error_efficient_discrete_exp_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → gen.IsAdapted 𝓕 T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        estimator P T N ξ₀ gen W û / ENNReal.ofReal C ≤ errorSq P T N û u

/-- Theorem 3.2 (reliability of the estimator), as printed: under (H.1) there are `C > 0` and
`N₀` such that for every `N ≥ N₀`, every tuple `û ∈ 𝒮_N` and every solution `u` of (2.1) on
`π_N`, the squared error of `û` against `u` is at most `C ℰ_π(û)`. -/
def error_reliable_discrete_exp : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C * estimator P T N ξ₀ gen W û

/-- Theorem 3.2 (reliability of the estimator) with adapted coefficients: the statement of
`error_reliable_discrete_exp` for generators that are also adapted (`Generator.IsAdapted`). -/
def error_reliable_discrete_exp_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C * estimator P T N ξ₀ gen W û

/-- Remark 3.1 (Remark 3.3 of the journal version), as printed: the constant `C` of Theorem 3.2
depends only on `T, α, β₁, β₂, L`, the spectral norm of `G`, that of `(G^*G)^{-1}G^*` when
`m ≥ n` and that of `(GG^*)^{-1}G` when `n ≥ m`, and not on the dimensions. The remark says
nothing of the threshold `N₀`, which is chosen after the generator. -/
def constant_dependence : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C * estimator P T N ξ₀ gen W û

/-- Remark 3.1 (Remark 3.3 of the journal version) with adapted coefficients: the statement of
`constant_dependence` for generators that are also adapted (`Generator.IsAdapted`). -/
def constant_dependence_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C * estimator P T N ξ₀ gen W û

/-- The equivalence of the estimator and the error stated before Theorem 3.1, as printed and
read as the conjunction of Theorems 3.1 and 3.2: under (H.1) there are `C > 0` and `N₀` such
that for every `N ≥ N₀`, every tuple `û ∈ 𝒮_N` and every solution `u` of (2.1) on `π_N`,
`ℰ_π(û) / C` is at most the squared error, which is at most `C ℰ_π(û)`. -/
def estimator_equivalent_to_error : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        estimator P T N ξ₀ gen W û / ENNReal.ofReal C ≤ errorSq P T N û u ∧
          errorSq P T N û u ≤ ENNReal.ofReal C * estimator P T N ξ₀ gen W û

/-- The equivalence of the estimator and the error with adapted coefficients: the statement of
`estimator_equivalent_to_error` for generators that are also adapted (`Generator.IsAdapted`). -/
def estimator_equivalent_to_error_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        estimator P T N ξ₀ gen W û / ENNReal.ofReal C ≤ errorSq P T N û u ∧
          errorSq P T N û u ≤ ENNReal.ofReal C * estimator P T N ξ₀ gen W û

/-- The auxiliary processes of Section 3 lie in the solution space, as printed: under (H.1), for
every `N` and every tuple `û ∈ 𝒮_N`, the tuple `(X̄, Ȳ, Z̄, M̄)` built from `û` lies in `𝒮_N`. -/
def auxiliary_inSN : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ N : ℕ, 1 ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
        InSN P 𝓕 T N W (û.auxiliary P T N gen W)

/-- The auxiliary processes of Section 3 lie in the solution space, with adapted coefficients:
the statement of `auxiliary_inSN` for generators that are also adapted
(`Generator.IsAdapted`). -/
def auxiliary_inSN_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∀ N : ℕ, 1 ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
        InSN P 𝓕 T N W (û.auxiliary P T N gen W)

/-- The estimator (3.1) written with the auxiliary processes of Section 3: under (H.1), for
every tuple `û ∈ 𝒮_N`, `ℰ_π(û)` is the sum of `𝔼|X̂_0 - ξ₀|²`, `𝔼|Ŷ_N - g(X̂_N, ℙ_{X̂_N})|²`,
`max_{i<N} 𝔼|X̂_{i+1} - X̄_{i+1}|²` and `max_{i<N} 𝔼|Ŷ_{i+1} - Ȳ_{i+1}|²`. -/
def error_law_Theta_bar_bwd_imp : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ N : ℕ, 1 ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
        estimator P T N ξ₀ gen W û =
          meanSq P (fun ω => û.X 0 ω - ξ₀ ω)
            + meanSq P (fun ω => û.Y (Fin.last N) ω
                - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N))))
            + (⨆ i : Fin N, meanSq P fun ω =>
                û.X i.succ ω - (û.auxiliary P T N gen W).X i.succ ω)
            + (⨆ i : Fin N, meanSq P fun ω =>
                û.Y i.succ ω - (û.auxiliary P T N gen W).Y i.succ ω)

/-- The estimator (3.1) reduces to the estimator (1.2) of the Introduction (the remark after
(3.1)): for every triple `(X̂, Ŷ, Ẑ) ∈ 𝒮_N^0`, the estimator of `(X̂, Ŷ, Ẑ, 0)` equals the
estimator (1.2) of `(X̂, Ŷ, Ẑ)` on the uniform grid `π_N`. -/
def estimator_reduces_to_intro : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      ∀ N : ℕ, 1 ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ (X : Fin (N + 1) → Ω → Vec n) (Y : Fin (N + 1) → Ω → Vec m) (Z : Fin N → Ω → Mat m d),
        InSN0 P 𝓕 T N W (Tuple.ofTriple X Y Z) →
        estimator P T N ξ₀ gen W (Tuple.ofTriple X Y Z) =
          introEstimator P (fun k => gridTime T N k) ξ₀ gen W X Y Z

/-- Theorem 3.2 (reliability of the estimator) as printed, read literally: the statement of
`error_reliable_discrete_exp` for the solution space of Definition 2.1 on `[0, T]` and a family
`N ↦ W^N` of driving martingales on `[0, T]`, one for each grid, given before `C` and `N₀`. -/
def error_reliable_discrete_exp_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- Remark 3.1 (Remark 3.3 of the journal version) as printed, read literally: the statement of
`constant_dependence` for the solution space of Definition 2.1 on `[0, T]` and a family
`N ↦ W^N` of driving martingales on `[0, T]`, given with the space and the generator, before
`N₀`. -/
def constant_dependence_literal : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The equivalence of the estimator and the error stated before Theorem 3.1, as printed, read
literally: the statement of `estimator_equivalent_to_error` for the solution space of
Definition 2.1 on `[0, T]` and a family `N ↦ W^N` of driving martingales on `[0, T]`, given
before `C` and `N₀`. -/
def estimator_equivalent_to_error_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ∧
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The statement of `error_reliable_discrete_exp_literal` for generators that are also adapted
(`Generator.IsAdapted`): the correction of the literal reading. -/
def error_reliable_discrete_exp_literal_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The statement of `constant_dependence_literal` for generators that are also adapted
(`Generator.IsAdapted`): the correction of the literal reading. -/
def constant_dependence_literal_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The statement of `estimator_equivalent_to_error_literal` for generators that are also adapted
(`Generator.IsAdapted`): the correction of the literal reading. -/
def estimator_equivalent_to_error_literal_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ∧
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- Theorem 3.2 (reliability of the estimator) as printed, read literally with one driver: the
statement of `error_reliable_discrete_exp_literal` for a single driving martingale `W` on
`[0, T]` that serves every grid `π_N`, given before `C` and `N₀`. -/
def error_reliable_discrete_exp_single : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- Remark 3.1 (Remark 3.3 of the journal version) as printed, read literally with one driver:
the statement of `constant_dependence_literal` for a single driving martingale `W` on `[0, T]`
that serves every grid `π_N`, given with the space and the generator, before `N₀`. -/
def constant_dependence_single : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The equivalence of the estimator and the error stated before Theorem 3.1, as printed, read
literally with one driver: the statement of `estimator_equivalent_to_error_literal` for a single
driving martingale `W` on `[0, T]` that serves every grid `π_N`, given before `C` and `N₀`. -/
def estimator_equivalent_to_error_single : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ∧
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The statement of `error_reliable_discrete_exp_single` for generators that are also adapted
(`Generator.IsAdapted`): the correction of the literal reading with one driver. -/
def error_reliable_discrete_exp_single_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The statement of `constant_dependence_single` for generators that are also adapted
(`Generator.IsAdapted`): the correction of the literal reading with one driver. -/
def constant_dependence_single_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma)

/-- The statement of `estimator_equivalent_to_error_single` for generators that are also
adapted (`Generator.IsAdapted`): the correction of the literal reading with one driver. -/
def estimator_equivalent_to_error_single_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xa : ℝ → Ω → Vec n) (Ya : ℝ → Ω → Vec m) (Za : ℝ → Ω → Mat m d) (Ma : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W Xa Ya Za Ma →
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M →
        SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) →
        estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma) / ENNReal.ofReal C ≤
          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ∧
        errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) (Bridges.literalTuple T N X Y Z M) ≤
          ENNReal.ofReal C * estimator P T N ξ₀ gen (Bridges.gridValues T N W)
            (Bridges.literalTuple T N Xa Ya Za Ma)

end MVFBSDE.PaperSpec
