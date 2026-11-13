/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4

/-!
# Statements of Appendix A.3

Lemma A.3 of the paper (arXiv v3; the same number in the journal version), the a priori
monotonicity estimate between the grid values of the solution of (1.1) and a solution of the
scheme (2.1) on `π_N`. The inequality is `AprioriTimeErrorBound`; the statements are posed, as in
Section 4, in a Brownian setting `S`, under (H.1) for `S.filtration` and (H.2), for every triple
that solves (1.1) and every solution of (2.1) driven by the grid values of the motion.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- The inequality of Lemma A.3 for a solution `(X, Y, Z)` of (1.1) and a 4-tuple
`u = (X^π, Y^π, Z^π, M^π)` on `π_N`, with `δX_i = X_{t_i} - X^π_i`, `δY_i = Y_{t_i} - Y^π_i`,
`δZ_i = Z̄_i - Z^π_i`: `α 𝔼|GδX_N|² + ∑_{i<N} 𝔼[β₂|GδX_i|² + β₁(|G^*δY_i|² + |G^*δZ_i|²)] τ_N` is
at most `∑_{i<N} 𝔼[ε₁(|δY_i|² + |δZ_i|²) + ε₂|δX_i|²] τ_N + C(ω̄(τ_N)² + R_π(X, Y, Z))
+ C τ_N^{1/2} (∑_{i<N} 𝔼[|δX_i|² + |δY_i|² + |δZ_i|²] τ_N + 𝔼|M^π_N|²)`. -/
def AprioriTimeErrorBound {Ω : Type} [MeasurableSpace Ω] {n m d : ℕ} (P : Measure Ω)
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (α β₁ β₂ ε₁ ε₂ C : ℝ) (ρ : ℝ≥0∞ → ℝ≥0∞) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) (u : Tuple Ω n m d N) : Prop :=
  let τ := stepSize T N
  -- `x ↦ G x`, `y ↦ G^* y` and `z ↦ G^* z`
  let Gx : Vec n → Vec m := Matrix.toEuclideanLin G
  let Gty : Vec m → Vec n := Matrix.toEuclideanLin G.transpose
  let Gtz : Mat m d → Mat n d := Mat.leftMul G.transpose
  let δX : Fin (N + 1) → Ω → Vec n := fun i ω => X (gridTime T N i) ω - u.X i ω
  let δY : Fin (N + 1) → Ω → Vec m := fun i ω => Y (gridTime T N i) ω - u.Y i ω
  let δZ : Fin N → Ω → Mat m d := fun i ω => zBar P 𝓕 T N Z i ω - u.Z i ω
  ENNReal.ofReal α * meanSq P (fun ω => Gx (δX (Fin.last N) ω))
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Gx (δX i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Gty (δY i.castSucc ω)‖ₑ ^ 2 + ‖Gtz (δZ i ω)‖ₑ ^ 2) ∂P)
        * ENNReal.ofReal τ
    ≤ ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal ε₁ * (‖δY i.castSucc ω‖ₑ ^ 2 + ‖δZ i ω‖ₑ ^ 2)
          + ENNReal.ofReal ε₂ * ‖δX i.castSucc ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal τ
      + ENNReal.ofReal C * (ρ (ENNReal.ofReal τ) ^ 2 + pathRegularity P 𝓕 T N X Y Z)
      + ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt τ)
        * (∑ i : Fin N, (∫⁻ ω, ‖δX i.castSucc ω‖ₑ ^ 2 + ‖δY i.castSucc ω‖ₑ ^ 2
              + ‖δZ i ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal τ
          + meanSq P (u.M (Fin.last N)))

/-- Lemma A.3, as printed: given the dimensions, `T` and the constants `G, α, β₁, β₂, L` of
(H.1), for all `ε₁, ε₂ > 0` there is `C > 0` such that `AprioriTimeErrorBound` holds with `C`
for every Brownian setting, generator with (H.1) for these constants, modulus `ω̄` of (H.2),
`N ≥ 1`, solution `(X, Y, Z)` of (1.1) and solution `(X^π, Y^π, Z^π, M^π) ∈ 𝒮_N` of (2.1). -/
def a_prior_time_error : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDE S T ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u

/-- Lemma A.3 with adapted coefficients: the statement of `a_prior_time_error` for generators
that are also adapted (`Generator.IsAdapted`), which (H.1) does not state. -/
def a_prior_time_error_adapted : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDE S T ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u

end MVFBSDE.PaperSpec
