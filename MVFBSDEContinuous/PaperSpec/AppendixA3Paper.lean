/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.AppendixA3Horizon
import MVFBSDEContinuous.Horizon.SolutionM2

/-!
# Statement of Lemma A.3 in the paper's setting

The statement `a_prior_time_error_adapted_on` of `MVFBSDEContinuous.PaperSpec.AppendixA3Horizon`
with the solutions of (1.1) on `[0, T]` taken in the paper's class (`PaperSolution` in place of
`SolvesMVFBSDEOn`) and the hypothesis that `σ` is jointly measurable
(`Generator.SigmaMeasurableW2`) added after adaptedness of the coefficients, as in
`MVFBSDEContinuous.PaperSpec.Section4Paper`. Nothing else changes.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Lemma A.3 (the same number in the journal version) with adapted coefficients, in the paper's
setting: a Brownian motion on `[0, T]`, its augmented filtration with an independent initial
σ-algebra, a solution in `ℳ²` (`PaperSolution`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `a_prior_time_error_adapted_on` with
`SolvesMVFBSDEOn` replaced by `PaperSolution` and `Generator.SigmaMeasurableW2` added. -/
def a_prior_time_error_adapted_paper : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    gen.SigmaMeasurableW2 T →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    PaperSolution S ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u

end MVFBSDE.PaperSpec
