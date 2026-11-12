/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Setting
import MVFBSDE.Wasserstein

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

end MVFBSDE.PaperSpec
