/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.WellPosedPrinted

/-!
# Uniqueness for (1.1) without the joint measurability of the drift and the driver

`fbsde_unique_measurable` and `fbsde_unique_printed` ask the drift `b` and the driver `f` to be
measurable in `(ω, t, θ, μ)` jointly (`Generator.DriftMeasurableW2`,
`Generator.DriverMeasurableW2`). The statements here leave these two conditions out.

* `fbsde_unique_alongSol`, `fbsde_unique_printed_alongSol`: `fbsde_unique_measurable` and
  `fbsde_unique_printed` without the two conditions. Under the continuum hypothesis both are
  false: a drift built on a Sierpiński set agrees, at each time, almost surely with `-y` and,
  along each path, at almost every time with `y`.
* `fbsde_unique_aeMeasurable`: `fbsde_unique_alongSol` for the pairs of solutions along which the
  differences of the drifts and of the drivers are almost everywhere strongly measurable for
  `P ⊗ dt` on `Ω × [0, T]`; `fbsde_unique_printed_aeMeasurable`, the same for
  `fbsde_unique_printed_alongSol`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

namespace PaperSpec

/-- The uniqueness half of the well-posedness asserted at the start of Section 4 (arXiv v3; the
same assertion in the journal version), with adapted coefficients, the joint measurability of
the diffusion and `b(·, ·, 0, δ₀) ∈ ℳ²`, without the joint measurability of the drift and the
driver: under (H.1), any two solutions of (1.1) in `ℳ²` (`PaperSolutionAE`) from the same
initial value agree, `X` and `Y` almost surely at every `t ∈ [0, T]` and `Z`
`dt ⊗ dP`-almost everywhere on `[0, T]`. -/
def fbsde_unique_alongSol : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
    ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z → PaperSolutionAE S ξ₀ gen X' Y' Z' →
      (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t) ∧ (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Y' t) ∧
        ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t ω = Z' t ω

/-- The uniqueness half of the well-posedness asserted at the start of Section 4 (arXiv v3; the
same assertion in the journal version), with adapted coefficients, the joint measurability of
the diffusion and (H.1)(3) for the coefficients read in `ℳ²` only, without the joint
measurability of the drift and the driver: any two solutions of (1.1) in `ℳ²`
(`PaperSolutionAE`) from the same initial value agree. -/
def fbsde_unique_printed_alongSol : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1Printed P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) →
    ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z → PaperSolutionAE S ξ₀ gen X' Y' Z' →
      (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t) ∧ (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Y' t) ∧
        ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t ω = Z' t ω

/-- Uniqueness for (1.1) as in `fbsde_unique_alongSol`, for two solutions along which the
differences `b(·, Θ, ℙ_Θ) - b(·, Θ', ℙ_{Θ'})` and `f(·, Θ, ℙ_Θ) - f(·, Θ', ℙ_{Θ'})` are almost
everywhere strongly measurable for `P ⊗ dt` on `Ω × [0, T]`: the two solutions agree, `X` and
`Y` almost surely at every `t ∈ [0, T]` and `Z` `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
def fbsde_unique_aeMeasurable : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
    ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z → PaperSolutionAE S ξ₀ gen X' Y' Z' →
      AEStronglyMeasurable (fun p : Ω × ℝ =>
        gen.b p.1 p.2 (tripleProcess X Y Z p.2 p.1) (law P (tripleProcess X Y Z p.2))
          - gen.b p.1 p.2 (tripleProcess X' Y' Z' p.2 p.1) (law P (tripleProcess X' Y' Z' p.2)))
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) →
      AEStronglyMeasurable (fun p : Ω × ℝ =>
        gen.f p.1 p.2 (tripleProcess X Y Z p.2 p.1) (law P (tripleProcess X Y Z p.2))
          - gen.f p.1 p.2 (tripleProcess X' Y' Z' p.2 p.1) (law P (tripleProcess X' Y' Z' p.2)))
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) →
      (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t) ∧ (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Y' t) ∧
        ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t ω = Z' t ω

/-- Uniqueness for (1.1) as in `fbsde_unique_printed_alongSol`, for two solutions along which the
differences of the drifts and of the drivers are almost everywhere strongly measurable for
`P ⊗ dt` on `Ω × [0, T]`: the two solutions agree, `X` and `Y` almost surely at every
`t ∈ [0, T]` and `Z` `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
def fbsde_unique_printed_aeMeasurable : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1Printed P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) →
    ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z → PaperSolutionAE S ξ₀ gen X' Y' Z' →
      AEStronglyMeasurable (fun p : Ω × ℝ =>
        gen.b p.1 p.2 (tripleProcess X Y Z p.2 p.1) (law P (tripleProcess X Y Z p.2))
          - gen.b p.1 p.2 (tripleProcess X' Y' Z' p.2 p.1) (law P (tripleProcess X' Y' Z' p.2)))
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) →
      AEStronglyMeasurable (fun p : Ω × ℝ =>
        gen.f p.1 p.2 (tripleProcess X Y Z p.2 p.1) (law P (tripleProcess X Y Z p.2))
          - gen.f p.1 p.2 (tripleProcess X' Y' Z' p.2 p.1) (law P (tripleProcess X' Y' Z' p.2)))
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) →
      (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t) ∧ (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Y' t) ∧
        ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t ω = Z' t ω

end PaperSpec

end MVFBSDE
