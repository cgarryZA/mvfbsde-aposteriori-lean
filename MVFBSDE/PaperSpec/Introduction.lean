/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Setting
import MVFBSDE.Wasserstein
import MVFBSDE.Scheme

/-!
# Statements of the Introduction and its notation

The claims of Section 1 of the paper, each a closed proposition written from the printed
statement.
-/

namespace MVFBSDE.PaperSpec

open MeasureTheory

/-- The coupling bound of the notation paragraph of Section 1: for `μ₁, μ₂ ∈ 𝒫₂(ℝⁿ)` and random
vectors `X₁, X₂` on one probability space with laws `μ₁, μ₂`, `𝒲₂(μ₁, μ₂)² ≤ 𝔼|X₁ - X₂|²`,
in `[0, ∞]`. -/
def w2_coupling_bound : Prop :=
  ∀ (n : ℕ), ∀ μ₁ ∈ P2 (Vec n), ∀ μ₂ ∈ P2 (Vec n),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₁ X₂ : Ω → Vec n), Measurable X₁ → Measurable X₂ → law P X₁ = μ₁ → law P X₂ = μ₂ →
      wasserstein2 μ₁ μ₂ ^ 2 ≤ meanSq P (fun ω => X₁ ω - X₂ ω)

/-- The Introduction (arXiv v3, l. 700–703): since a discrete-time driving martingale need not
have the predictable representation property, the scheme need not be solvable by a triple
`(X, Y, Z)`. There are a complete probability space, a right-continuous filtration containing
the null sets, a driving martingale without the representation property, and an initial value
and a generator satisfying (H.1), adapted and jointly measurable, for which (2.1) has no
solution triple in `𝒮_N^0`. -/
def intro_no_triple_solution : Prop :=
  ∃ (n m d : ℕ), 0 < n ∧ 0 < m ∧ 0 < d ∧ ∃ T : ℝ, 0 < T ∧ ∃ N : ℕ, 1 ≤ N ∧
  ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    P.IsComplete ∧
  ∃ 𝓕 : Filtration ℝ m0, 𝓕.IsRightContinuous ∧
    (∀ (t : ℝ) (A : Set Ω), P A = 0 → MeasurableSet[𝓕 t] A) ∧
  ∃ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W ∧
    (∃ U : Fin (N + 1) → Ω → Vec m, GridAdaptedL2 P 𝓕 T N U ∧ IsGridMartingale P 𝓕 T N U ∧
      ¬ ∃ Z : Fin N → Ω → Mat m d, GridAdaptedL2 P 𝓕 T N Z ∧
        ∀ i : Fin N, increment U i =ᵐ[P] fun ω => Mat.mulVec (Z i ω) (increment W i ω)) ∧
  ∃ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ)
    (α β₁ β₂ L : ℝ), AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L ∧ gen.IsAdapted 𝓕 T ∧
    (Measurable fun p : Ω × ℝ × Triple n m d × Measure (Triple n m d) =>
      gen.b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (Measurable fun p : Ω × ℝ × Triple n m d × Measure (Triple n m d) =>
      gen.σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (Measurable fun p : Ω × ℝ × Triple n m d × Measure (Triple n m d) =>
      gen.f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (Measurable fun p : Ω × Vec n × Measure (Vec n) => gen.g p.1 p.2.1 p.2.2) ∧
    ¬ ∃ (X : Fin (N + 1) → Ω → Vec n) (Y : Fin (N + 1) → Ω → Vec m) (Z : Fin N → Ω → Mat m d),
      IsSolutionTriple P 𝓕 T N ξ₀ gen W X Y Z

end MVFBSDE.PaperSpec
