/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Horizon.SolutionM2Weak

/-!
# The interpolated family of the continuation method in continuous time

The continuous-time analogue of the λ-family (2.3) of the discrete system: for `λ ∈ [0, 1]` the
coefficients are `λ (b, σ, f, g)` plus `(1 - λ)` times the linear monotone reference system built
from the matrix `G` and the constants `β₁, β₂` of (H.1)(1), plus additive sources `(φ, ψ, γ, η)`:

* drift `(1 - λ) β₁ (-G^* y) + λ b(t, θ, μ) + φ_t`,
* diffusion `(1 - λ) β₁ (-G^* z) + λ σ(t, θ, μ) + ψ_t`,
* driver `(1 - λ) β₂ G x + λ f(t, θ, μ) + γ_t`,
* terminal function `(1 - λ) G x + λ g(x, ν) + η`.

These are the terms and signs of the discrete `SolvesLambda`, with the grid processes of the
sources replaced by processes on `[0, T]`.

* `ContSources`: the sources `(φ, ψ, γ, η)`; `ContSources.Admissible`: `φ, ψ, γ ∈ ℳ²` and
  `η ∈ L²(𝓕_T)`.
* `Generator.interp`: the generator of the interpolated system.
* `PaperSolutionLambda`: a solution in `ℳ²` (`PaperSolutionAE`) of the interpolated system.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}

/-- The sources of the interpolated system in continuous time: processes `φ_t ∈ ℝ^n`,
`ψ_t ∈ ℝ^{n×d}`, `γ_t ∈ ℝ^m` and a terminal source `η ∈ ℝ^m`. -/
structure ContSources (Ω : Type*) (n m d : ℕ) where
  /-- The drift source `φ`. -/
  φ : ℝ → Ω → Vec n
  /-- The diffusion source `ψ`. -/
  ψ : ℝ → Ω → Mat n d
  /-- The driver source `γ`. -/
  γ : ℝ → Ω → Vec m
  /-- The terminal source `η`. -/
  η : Ω → Vec m

/-- The zero sources. -/
instance : Zero (ContSources Ω n m d) := ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩⟩

/-- The conditions on the sources of the interpolated system: `φ, ψ, γ ∈ ℳ²(0, T)` and
`η ∈ L²(𝓕_T; ℝ^m)`. -/
structure ContSources.Admissible (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    (src : ContSources Ω n m d) : Prop where
  φ : InM2 P 𝓕 T src.φ
  ψ : InM2 P 𝓕 T src.ψ
  γ : InM2 P 𝓕 T src.γ
  η : MemL2At P (𝓕 T) src.η

/-- The generator of the interpolated system with parameter `lam` (the paper's `λ`), the matrix
`G` and constants `β₁, β₂` of (H.1)(1), and sources `src`: `λ (b, σ, f, g)` plus `(1 - λ)` times
the reference system `(-β₁ G^* y, -β₁ G^* z, β₂ G x, G x)`, plus the sources. -/
def Generator.interp (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ)
    (src : ContSources Ω n m d) : Generator Ω n m d where
  b ω t θ μ := (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose θ.y + lam • gen.b ω t θ μ
    + src.φ t ω
  σ ω t θ μ := (1 - lam) • β₁ • -Mat.leftMul G.transpose θ.z + lam • gen.σ ω t θ μ + src.ψ t ω
  f ω t θ μ := (1 - lam) • β₂ • Matrix.toEuclideanLin G θ.x + lam • gen.f ω t θ μ + src.γ t ω
  g ω x ν := (1 - lam) • Matrix.toEuclideanLin G x + lam • gen.g ω x ν + src.η ω

/-- A solution in `ℳ²` of the interpolated system on `[0, T]` in the finite-horizon setting `S`:
`(X, Y, Z)` solves (1.1) in `PaperSolutionAE` with initial value `ξ₀` and generator
`gen.interp G β₁ β₂ lam src`, that is, for every `t ∈ [0, T]`, almost surely,
`X_t = ξ₀ + ∫_0^t ((1 - λ) β₁ (-G^* Y) + λ b + φ) ds + ∫_0^t ((1 - λ) β₁ (-G^* Z) + λ σ + ψ) dW`
and `Y_t = (1 - λ) G X_T + λ g(X_T, ℙ_{X_T}) + η + ∫_t^T ((1 - λ) β₂ G X + λ f + γ) ds
  - ∫_t^T Z dW`. -/
def PaperSolutionLambda {T : ℝ} (S : Bridges.BrownianSettingOn P T d)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (src : ContSources Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) : Prop :=
  PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ lam src) X Y Z

end MVFBSDE
