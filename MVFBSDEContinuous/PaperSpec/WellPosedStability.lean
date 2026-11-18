/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.WellPosed

/-!
# Uniqueness for the MV-FBSDE (1.1) with the measurability of (H.1)'s preamble

The uniqueness half of the well-posedness asserted at the start of Section 4 (`fbsde_unique`),
with two conditions that the paper prints and that `fbsde_unique` does not ask:

* the measurability of the coefficients in all their arguments jointly, which (H.1)'s preamble
  prints: `fbsde_unique` asks it of the diffusion (`Generator.SigmaMeasurableW2`), this statement
  also of the drift (`Generator.DriftMeasurableW2`) and of the driver
  (`Generator.DriverMeasurableW2`), `𝒫₂` carrying the Borel σ-algebra of `𝒲₂`;
* `b(·, ·, 0, δ₀) ∈ ℳ²`, the reading in `ℳ²` of the part of (H.1)(3) on the drift, where the
  Lean statements of (H.1) read the item pointwise in time (`CoeffIntegrability`).

Both narrow the class of generators, so `fbsde_unique_measurable` is narrower than
`fbsde_unique`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {n m d : ℕ}

/-- The measurability of the drift that (H.1)'s preamble prints: the map
`(ω, s, θ, μ) ↦ 1_{[0, T]}(s) b(ω, s, θ, μ)` is measurable on `Ω × ℝ × Triple × 𝒫₂`, where `𝒫₂`
carries the Borel σ-algebra of the 2-Wasserstein distance (`p2W2Borel`). -/
def Generator.DriftMeasurableW2 {Ω : Type*} [MeasurableSpace Ω] (T : ℝ)
    (gen : Generator Ω n m d) : Prop :=
  Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
    fun q : (Ω × ℝ) × (Triple n m d × {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
      (Set.Icc 0 T).indicator (fun s => gen.b q.1.1 s q.2.1 q.2.2.1) q.1.2

/-- The measurability of the driver that (H.1)'s preamble prints: the map
`(ω, s, θ, μ) ↦ 1_{[0, T]}(s) f(ω, s, θ, μ)` is measurable on `Ω × ℝ × Triple × 𝒫₂`, where `𝒫₂`
carries the Borel σ-algebra of the 2-Wasserstein distance (`p2W2Borel`). -/
def Generator.DriverMeasurableW2 {Ω : Type*} [MeasurableSpace Ω] (T : ℝ)
    (gen : Generator Ω n m d) : Prop :=
  Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
    fun q : (Ω × ℝ) × (Triple n m d × {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
      (Set.Icc 0 T).indicator (fun s => gen.f q.1.1 s q.2.1 q.2.2.1) q.1.2

namespace PaperSpec

/-- The uniqueness half of the well-posedness asserted at the start of Section 4 (arXiv v3; the
same assertion in the journal version), with adapted coefficients, the joint measurability of
the drift and the driver that (H.1)'s preamble prints, and `b(·, ·, 0, δ₀) ∈ ℳ²` (the `ℳ²`
reading of (H.1)(3) for the drift): under (H.1), any two solutions of (1.1) in `ℳ²`
(`PaperSolutionAE`) from the same initial value agree, `X` and `Y` almost surely at every
`t ∈ [0, T]` and `Z` `dt ⊗ dP`-almost everywhere on `[0, T]`. Narrower than `fbsde_unique`. -/
def fbsde_unique_measurable : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T → gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
    ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z → PaperSolutionAE S ξ₀ gen X' Y' Z' →
      (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t) ∧ (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Y' t) ∧
        ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t ω = Z' t ω

end PaperSpec

end MVFBSDE
