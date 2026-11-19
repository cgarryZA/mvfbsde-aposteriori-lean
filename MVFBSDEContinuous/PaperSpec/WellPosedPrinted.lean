/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.ContExistence

/-!
# Well-posedness for (1.1) with (H.1)(3) read in `ℳ²` only

`AssumptionH1` reads the part of (H.1)(3) on `b`, `σ`, `f` at every time
(`CoeffIntegrability.b`, `.σ`, `.f`: `b(·, t, 0, δ₀) ∈ L²(𝓕_t)` for every `t ∈ [0, T]`, and
likewise for `σ`, `f`). The paper prints this item as `b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`, which does
not imply the reading at every time. `AssumptionH1Printed` is `AssumptionH1` without those three
conditions at every time: its fields are those of `AssumptionH1`, with `IntegrabilityH1`
replaced by its initial value and the terminal function's part of `CoeffIntegrability`.

* `fbsde_exists_printed`, `fbsde_unique_printed`, `fbsde_wellposed_printed`: the well-posedness
  of `fbsde_wellposed_M2` under `AssumptionH1Printed` and `b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

/-- Assumption (H.1) with the constants `G, α, β₁, β₂` of (H.1)(1) and `L` of (H.1)(2), with
item (3) on the coefficients `b`, `σ`, `f` left to an `ℳ²` hypothesis: the measurability of
the preamble, items (1) and (2), `ξ₀ ∈ L²(𝓕_0)` and `g(·, 0, δ₀) ∈ L²(𝓕_T)`. -/
structure AssumptionH1Printed (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ) : Prop where
  measurable : gen.IsMeasurable (m0 := m0) T
  monotone : MonotonicityH1 P T gen G α β₁ β₂
  lipschitz : LipschitzH1 P T gen L
  init : MemL2At P (𝓕 0) ξ₀
  terminal : MemL2At P (𝓕 T) fun ω => gen.g ω 0 (Measure.dirac 0)

namespace PaperSpec

/-- The existence half of the well-posedness asserted at the start of Section 4 (arXiv v3; the
same assertion in the journal version), with adapted coefficients, the joint measurability of
`b`, `σ`, `f` that (H.1)'s preamble prints, and (H.1)(3) for the coefficients read in `ℳ²`
only (`b(·, ·, 0, δ₀), σ(·, ·, 0, δ₀), f(·, ·, 0, δ₀) ∈ ℳ²`, without square integrability at
every time): (1.1) has a solution in `ℳ²` (`PaperSolutionAE`). -/
def fbsde_exists_printed : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1Printed P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T → gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) →
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z

/-- The uniqueness half of the well-posedness asserted at the start of Section 4 (arXiv v3; the
same assertion in the journal version), with adapted coefficients, the joint measurability of
`b`, `σ`, `f`, and (H.1)(3) for the coefficients read in `ℳ²` only: any two solutions of (1.1)
in `ℳ²` (`PaperSolutionAE`) from the same initial value agree, `X` and `Y` almost surely at
every `t ∈ [0, T]` and `Z` `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
def fbsde_unique_printed : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1Printed P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T → gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) →
    ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z → PaperSolutionAE S ξ₀ gen X' Y' Z' →
      (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t) ∧ (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Y' t) ∧
        ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t ω = Z' t ω

/-- The well-posedness asserted at the start of Section 4 (arXiv v3; the same assertion in the
journal version), with adapted and jointly measurable coefficients and (H.1)(3) for the
coefficients read in `ℳ²` only: (1.1) has a solution in `ℳ²`, and any two solutions agree. -/
def fbsde_wellposed_printed : Prop := fbsde_exists_printed ∧ fbsde_unique_printed

end PaperSpec

end MVFBSDE
