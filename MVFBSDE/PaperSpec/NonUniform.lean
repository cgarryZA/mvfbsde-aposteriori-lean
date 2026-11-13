/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Partition

/-!
# Statements of the footnote on non-uniform time steps

The footnote of the notation paragraph (arXiv v3, lines 776–778) says that the paper works with
the uniform partition only to simplify the notation, and that similar results hold for
non-uniform time steps. The paper states no such result. The propositions here read "similar
results" as the two a posteriori estimates of Section 3, Theorems 3.1 and 3.2, on an arbitrary
partition `0 = t_0 < ⋯ < t_N = T` of `[0, T]`, with the steps `Δ_i` in place of `τ_N` in the
scheme (2.1), the driver's conditional covariance, the estimator (3.1) and the error, and with
constants that do not depend on the partition:

* Theorem 3.1 on a partition: `C` depends only on `T` and `L`, for every partition (the paper
  says, before Theorem 3.1, that it holds on any time grid).
* Theorem 3.2 on a partition: `C` and a mesh bound `δ` are chosen after the generator, as `C`
  and `N₀` are in Theorem 3.2, and the bound holds on every partition with all steps at most
  `δ`; the condition `N ≥ N₀` of the uniform statement is `τ_N ≤ T / N₀`.

Both are stated with adapted coefficients (`Generator.IsAdapted`), the hypothesis without which
the uniform statements are false (the clauses "as printed" of Theorems 3.1 and 3.2 are refuted,
and the uniform partition is a partition).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Theorem 3.1 (efficiency of the estimator) on a non-uniform partition, with adapted
coefficients: under (H.1)(2) with constant `L` there is `C > 0` depending only on `T` and `L`
such that for every partition `π` of `[0, T]`, every tuple `û` of the solution space of `π` and
every solution `u` of (2.1) on `π`, `ℰ_π(û) / C` is at most the squared error of `û`
against `u`. -/
def nonuniform_error_efficient_adapted : Prop :=
  ∀ T : ℝ, 0 < T → ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      gen.IsMeasurable (m0 := m0) T → gen.IsAdapted 𝓕 T → LipschitzH1 P T gen L →
      ∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N,
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingaleOn P 𝓕 π W →
      ∀ û : Tuple Ω n m d N, InSNOn P 𝓕 π W û →
      ∀ u : Tuple Ω n m d N, IsSolutionOn P 𝓕 π ξ₀ gen W u →
        estimatorOn P π ξ₀ gen W û / ENNReal.ofReal C ≤ errorSqOn P π û u

/-- Theorem 3.2 (reliability of the estimator) on a non-uniform partition, with adapted
coefficients: under (H.1) there are `C > 0` and `δ > 0` such that for every partition `π` of
`[0, T]` whose steps are all at most `δ`, every tuple `û` of the solution space of `π` and every
solution `u` of (2.1) on `π`, the squared error of `û` against `u` is at most `C ℰ_π(û)`. -/
def nonuniform_error_reliable_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
      ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N,
      (∀ i : Fin N, π.step i ≤ δ) →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingaleOn P 𝓕 π W →
      ∀ û : Tuple Ω n m d N, InSNOn P 𝓕 π W û →
      ∀ u : Tuple Ω n m d N, IsSolutionOn P 𝓕 π ξ₀ gen W u →
        errorSqOn P π û u ≤ ENNReal.ofReal C * estimatorOn P π ξ₀ gen W û

end MVFBSDE.PaperSpec
