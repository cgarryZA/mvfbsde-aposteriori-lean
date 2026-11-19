/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.PathRateCited

/-!
# The first-order rate of Remark 4.1 for deterministic coefficients

Remark 4.1 (the same number in the journal version) states that, when `b` and `σ` are
independent of `Z` and of its law, `R_π(X, Y, Z) = O(τ_N)` under (H.1) and (H.2), and attributes
this to the literature, whose coefficients are deterministic functions. This file states the
remark restricted to such coefficients.

* `CoeffDeterministic gen`: the coefficients `b`, `σ`, `f`, `g` of `gen` do not depend on `ω`.
* `rmkR_rate_cited_deterministic`: `rmkR_rate_cited` for generators with deterministic
  coefficients.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

variable {Ω : Type} {n m d : ℕ}

/-- The coefficients of `gen` are deterministic: `b(ω, t, θ, μ)`, `σ(ω, t, θ, μ)`,
`f(ω, t, θ, μ)` and `g(ω, x, ν)` are the same for all `ω, ω'`. -/
def CoeffDeterministic (gen : Generator Ω n m d) : Prop :=
  (∀ (ω ω' : Ω) (t : ℝ) (θ : Triple n m d) (μ : Measure (Triple n m d)),
      gen.b ω t θ μ = gen.b ω' t θ μ ∧ gen.σ ω t θ μ = gen.σ ω' t θ μ ∧
        gen.f ω t θ μ = gen.f ω' t θ μ) ∧
    ∀ (ω ω' : Ω) (x : Vec n) (ν : Measure (Vec n)), gen.g ω x ν = gen.g ω' x ν

/-- Remark 4.1, the first-order rate attributed to the literature, for deterministic
coefficients: under (H.1) and (H.2), with adapted coefficients that do not depend on `ω`, if `b`
and `σ` are independent of `Z` and of its law, then every solution `(X, Y, Z)` of (1.1) has
`R_π(X, Y, Z) = O(τ_N)`: there are `C > 0` and `N₀` with `R_π(X, Y, Z) ≤ C τ_N` for all
`N ≥ N₀`. -/
def rmkR_rate_cited_deterministic : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      CoeffDeterministic gen →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
      DriftDiffusionFreeOfZ T gen →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N)

end MVFBSDE.PaperSpec
