/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Generator
import MVFBSDE.SolutionSpace

/-!
# The discrete MV-FBSDE (2.1) and the λ-family (2.3)

The system (2.1) of the paper (arXiv v3, lines 844–856) on the grid `π_N`, the notion of solution
of Definition 2.1, and the family (2.3) of systems with parameter `λ ∈ [0, 1]` and additive
sources (lines 1142–1165). The equations hold `P`-almost surely; the laws in the coefficients are
the laws under `P` of `Θ_i = (X_i, Y_i, Z_i)` and of `X_N`.

* `SolvesScheme` is the system (2.1); `IsSolution` and `IsSolutionTriple` are the solutions in
  `𝒮_N` and in `𝒮_N^0` of Definition 2.1.
* `Sources` holds the sources `(φ, ψ, γ, η)` of (2.3), and `Sources.Admissible` their
  adaptedness and square integrability.
* `SolvesLambda` is the system (2.3).
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The discrete MV-FBSDE (2.1) on `π_N` with initial value `ξ₀`, generator `gen` and driving
martingale `W`: almost surely, for every `i < N`,
`ΔX_i = b(t_i, Θ_i, ℙ_{Θ_i}) τ_N + σ(t_i, Θ_i, ℙ_{Θ_i}) ΔW_i` and
`ΔY_i = -f(t_i, Θ_i, ℙ_{Θ_i}) τ_N + Z_i ΔW_i + ΔM_i`, with `X_0 = ξ₀` and
`Y_N = g(X_N, ℙ_{X_N})`. -/
structure SolvesScheme (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  forward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.X i ω =
    stepSize T N • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
      + Mat.mulVec (gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) (increment W i ω)
  backward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.Y i ω =
    -(stepSize T N • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω
  initial : u.X 0 =ᵐ[P] ξ₀
  terminal : ∀ᵐ ω ∂P,
    u.Y (Fin.last N) ω = gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))

/-- A solution of (2.1) on `π_N` (Definition 2.1): a 4-tuple in `𝒮_N` that satisfies (2.1). -/
def IsSolution (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop :=
  InSN P 𝓕 T N W u ∧ SolvesScheme P T N ξ₀ gen W u

/-- A solution triple of (2.1) on `π_N` in `𝒮_N^0` (Definition 2.1): `(X, Y, Z, 0)` is a solution
in `𝒮_N`. -/
def IsSolutionTriple (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (X : Fin (N + 1) → Ω → Vec n)
    (Y : Fin (N + 1) → Ω → Vec m) (Z : Fin N → Ω → Mat m d) : Prop :=
  IsSolution P 𝓕 T N ξ₀ gen W (Tuple.ofTriple X Y Z)

/-- The sources of the λ-family (2.3): grid processes `φ_i ∈ ℝ^n`, `ψ_i ∈ ℝ^{n×d}`,
`γ_i ∈ ℝ^m` for `i < N`, and a terminal source `η ∈ ℝ^m`. -/
structure Sources (Ω : Type*) (n m d N : ℕ) where
  /-- The drift source `φ`. -/
  φ : Fin N → Ω → Vec n
  /-- The diffusion source `ψ`. -/
  ψ : Fin N → Ω → Mat n d
  /-- The driver source `γ`. -/
  γ : Fin N → Ω → Vec m
  /-- The terminal source `η`. -/
  η : Ω → Vec m

/-- The zero sources. -/
instance : Zero (Sources Ω n m d N) := ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩⟩

/-- The conditions of (2.3) on the sources: `φ_i, ψ_i, γ_i ∈ L²(𝓕_{t_i})` for `i < N` and
`η ∈ L²(𝓕_T; ℝ^m)`. -/
structure Sources.Admissible (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (s : Sources Ω n m d N) : Prop where
  φ : GridAdaptedL2 P 𝓕 T N s.φ
  ψ : GridAdaptedL2 P 𝓕 T N s.ψ
  γ : GridAdaptedL2 P 𝓕 T N s.γ
  η : MemL2At P (𝓕 T) s.η

/-- The system (2.3) with parameter `lam` (the paper's `λ`), the matrix `G` and constants
`β₁, β₂` of (H.1)(1), initial value `ξ₀`, generator `gen`, sources `s` and driving martingale
`W`: almost surely, for every `i < N`,
`ΔX_i = [(1-λ)β₁(-G^*Y_i) + λ b(t_i, Θ_i, ℙ_{Θ_i}) + φ_i] τ_N
  + [(1-λ)β₁(-G^*Z_i) + λ σ(t_i, Θ_i, ℙ_{Θ_i}) + ψ_i] ΔW_i`,
`ΔY_i = -[(1-λ)β₂ G X_i + λ f(t_i, Θ_i, ℙ_{Θ_i}) + γ_i] τ_N + Z_i ΔW_i + ΔM_i`,
with `X_0 = ξ₀` and `Y_N = (1-λ) G X_N + λ g(X_N, ℙ_{X_N}) + η`. -/
structure SolvesLambda (P : Measure Ω) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (s : Sources Ω n m d N)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  forward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.X i ω =
    stepSize T N • ((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω)
        + lam • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.φ i ω)
      + Mat.mulVec ((1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z i ω)
        + lam • gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.ψ i ω)
        (increment W i ω)
  backward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.Y i ω =
    -(stepSize T N • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (u.X i.castSucc ω)
        + lam • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.γ i ω))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω
  initial : u.X 0 =ᵐ[P] ξ₀
  terminal : ∀ᵐ ω ∂P, u.Y (Fin.last N) ω =
    (1 - lam) • Matrix.toEuclideanLin G (u.X (Fin.last N) ω)
      + lam • gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))) + s.η ω

end MVFBSDE
