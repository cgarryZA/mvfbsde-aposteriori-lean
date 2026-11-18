/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Horizon.SolutionLambda
import MVFBSDEContinuous.PaperSpec.WellPosedStability

/-!
# The stability estimate of the interpolated family in continuous time

The well-posedness of (1.1) asserted at the start of Section 4 rests on the continuation method,
whose step needs a stability estimate for the interpolated family (`PaperSolutionLambda`), the
continuous-time analogue of Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version)
for the λ-family (2.3).

* `cont_stability`: for two solutions of the interpolated system at one `λ ∈ [0, 1]`, with
  initial values `ξ₀, ξ₀'` and sources `(φ, ψ, γ, η)`, `(φ', ψ', γ', η')`,
  `𝔼|δX_t|² + 𝔼|δY_t|² + 𝔼 ∫_0^T |δZ|² ≤ C (𝔼|δξ₀|² + 𝔼 ∫_0^T (|δφ|² + |δψ|² + |δγ|²) + 𝔼|δη|²)`
  for every `t ∈ [0, T]`, with `C` depending only on `T` and the constants `G, α, β₁, β₂, L` of
  (H.1), not on `λ`.

The hypotheses on the generator are those of `fbsde_unique_measurable`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- **The stability estimate of the interpolated family in continuous time** (the analogue for
(1.1) of Proposition 2.1 of arXiv v3, Proposition 2.4 of the journal version). Under (H.1),
adapted coefficients, the joint measurability of `b`, `σ`, `f` and `b(·, ·, 0, δ₀) ∈ ℳ²`, there
is a constant `C`, depending only on `T` and the constants of (H.1), such that for every
`λ ∈ [0, 1]` and any two solutions in `ℳ²` of the interpolated system at `λ` with initial values
`ξ₀, ξ₀' ∈ L²(𝓕_0)` and admissible sources `src, src'`, for every `t ∈ [0, T]`,
`𝔼|X_t - X'_t|² + 𝔼|Y_t - Y'_t|² + 𝔼 ∫_0^T |Z - Z'|² ≤ C (𝔼|ξ₀ - ξ₀'|²
  + 𝔼 ∫_0^T (|φ - φ'|² + |ψ - ψ'|² + |γ - γ'|²) + 𝔼|η - η'|²)`. -/
def cont_stability : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ ξ₀' : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → MemL2At P (S.filtration 0) ξ₀' →
      gen.IsAdapted S.filtration T → gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T →
      gen.DriverMeasurableW2 T → InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ (src src' : ContSources Ω n m d),
      src.Admissible P S.filtration T → src'.Admissible P S.filtration T →
    ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z →
      PaperSolutionLambda S G β₁ β₂ lam ξ₀' gen src' X' Y' Z' →
    ∀ t ∈ Set.Icc 0 T,
      ∫ ω, ‖X t ω - X' t ω‖ ^ 2 ∂P + ∫ ω, ‖Y t ω - Y' t ω‖ ^ 2 ∂P
        + ∫ ω, ∫ s in Set.Icc 0 T, ‖Z s ω - Z' s ω‖ ^ 2 ∂volume ∂P
      ≤ C * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
        + ∫ ω, ∫ s in Set.Icc 0 T, (‖src.φ s ω - src'.φ s ω‖ ^ 2 + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2
          + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂volume ∂P
        + ∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P)

end MVFBSDE.PaperSpec
