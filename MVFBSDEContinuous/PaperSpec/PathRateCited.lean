/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4

/-!
# The first-order rate of Remark 4.1 for coefficients free of `Z`

Remark 4.1 (the same number in the journal version) states that, when `b` and `σ` are
independent of `Z` and of its law, the path regularity satisfies `R_π(X, Y, Z) = O(τ_N)` under
(H.1) and (H.2), and attributes this to the literature.

* `DriftDiffusionFreeOfZ T gen`: the drift and the diffusion of `gen` read neither `z` nor the
  law of `Z`; they read the law of the triple only through its `(x, y)`-marginal.
* `rmkR_rate_cited`: the assertion, with adapted coefficients (the standing assumption of the
  paper).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

variable {Ω : Type} {n m d : ℕ}

/-- The drift `b` and the diffusion `σ` of `gen` are independent of `z` and of the law of `Z`:
for every `ω`, every `t ∈ [0, T]`, all states `θ, θ'` with the same components `x` and `y`, and
all laws `μ, μ' ∈ 𝒫₂` with the same `(x, y)`-marginal, `b(ω, t, θ, μ) = b(ω, t, θ', μ')` and
`σ(ω, t, θ, μ) = σ(ω, t, θ', μ')`. -/
def DriftDiffusionFreeOfZ (T : ℝ) (gen : Generator Ω n m d) : Prop :=
  ∀ (ω : Ω), ∀ t ∈ Set.Icc 0 T, ∀ θ θ' : Triple n m d, θ.x = θ'.x → θ.y = θ'.y →
    ∀ μ ∈ P2 (Triple n m d), ∀ μ' ∈ P2 (Triple n m d),
      μ.map (fun η : Triple n m d => (η.x, η.y)) =
        μ'.map (fun η : Triple n m d => (η.x, η.y)) →
      gen.b ω t θ μ = gen.b ω t θ' μ' ∧ gen.σ ω t θ μ = gen.σ ω t θ' μ'

/-- Remark 4.1, the first-order rate attributed to the literature, as printed: under (H.1) and
(H.2), with adapted coefficients, if `b` and `σ` are independent of `Z` and of its law, then
every solution `(X, Y, Z)` of (1.1) has `R_π(X, Y, Z) = O(τ_N)`: there are `C > 0` and `N₀`
with `R_π(X, Y, Z) ≤ C τ_N` for all `N ≥ N₀`. -/
def rmkR_rate_cited : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
      DriftDiffusionFreeOfZ T gen →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N)

end MVFBSDE.PaperSpec
