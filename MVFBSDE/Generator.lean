/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Setting
import MVFBSDE.Wasserstein
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The generator and Assumption (H.1)

The generator `(b, σ, f, g)` of the discrete MV-FBSDE (2.1) and the standing Assumption (H.1) of
the paper (arXiv v3, lines 919–1011). The coefficients are random:
`b, σ, f : Ω × [0, T] × (ℝ^n × ℝ^m × ℝ^{m×d}) × 𝒫₂(ℝ^{n+m+md}) → ℝ^n, ℝ^{n×d}, ℝ^m` and
`g : Ω × ℝ^n × 𝒫₂(ℝ^n) → ℝ^m`. In Lean the time argument ranges over `ℝ` and the measure
argument over all measures; every hypothesis below concerns only `t ∈ [0, T]` and measures in
`𝒫₂`, so the other values enter nothing.

* `Generator` is the generator; the state `(x, y, z)` is one argument in `Triple n m d`.
* `Generator.IsMeasurable` is the measurability of (H.1)'s preamble.
* `MonotonicityH1`, `LipschitzH1`, `IntegrabilityH1` are (H.1)(1), (H.1)(2), (H.1)(3), and
  `AssumptionH1` is (H.1).
* `Generator.IsAdapted` is the adaptedness of the coefficients, which (H.1) does not state; it is
  kept apart from (H.1).
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MVFBSDE

/-- The generator `(b, σ, f, g)` of the discrete MV-FBSDE (2.1): random coefficients, the first
three functions of `(ω, t, θ, μ)` with `θ = (x, y, z)` and `μ` a law on the triples, the last a
function of `(ω, x, ν)` with `ν` a law on `ℝ^n`. -/
structure Generator (Ω : Type*) (n m d : ℕ) where
  /-- The drift `b`. -/
  b : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Vec n
  /-- The diffusion coefficient `σ`. -/
  σ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Mat n d
  /-- The driver `f`. -/
  f : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Vec m
  /-- The terminal function `g`. -/
  g : Ω → Vec n → Measure (Vec n) → Vec m

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

namespace Generator

/-- The measurability of the generator in (H.1)'s preamble: for every `t ∈ [0, T]` and every law
`μ ∈ 𝒫₂`, the maps `(ω, θ) ↦ b(ω, t, θ, μ)`, `σ(ω, t, θ, μ)`, `f(ω, t, θ, μ)` are measurable,
and for every `ν ∈ 𝒫₂` the map `(ω, x) ↦ g(ω, x, ν)` is measurable. -/
structure IsMeasurable (T : ℝ) (gen : Generator Ω n m d) : Prop where
  b : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable fun p : Ω × Triple n m d => gen.b p.1 t p.2 μ
  σ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable fun p : Ω × Triple n m d => gen.σ p.1 t p.2 μ
  f : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable fun p : Ω × Triple n m d => gen.f p.1 t p.2 μ
  g : ∀ ν ∈ P2 (Vec n), Measurable fun p : Ω × Vec n => gen.g p.1 p.2 ν

/-- The adaptedness of the generator, which (H.1) does not state: for every `t ∈ [0, T]` and
`μ ∈ 𝒫₂`, the maps `(ω, θ) ↦ b(ω, t, θ, μ)`, `σ(ω, t, θ, μ)`, `f(ω, t, θ, μ)` are measurable for
`𝓕_t ⊗ 𝓑`, and for `ν ∈ 𝒫₂` the map `(ω, x) ↦ g(ω, x, ν)` is measurable for `𝓕_T ⊗ 𝓑`. -/
structure IsAdapted (𝓕 : MeasureTheory.Filtration ℝ m0) (T : ℝ) (gen : Generator Ω n m d) :
    Prop where
  b : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => gen.b p.1 t p.2 μ
  σ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => gen.σ p.1 t p.2 μ
  f : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => gen.f p.1 t p.2 μ
  g : ∀ ν ∈ P2 (Vec n),
    Measurable[(𝓕 T).prod inferInstance] fun p : Ω × Vec n => gen.g p.1 p.2 ν

end Generator

/-- Lipschitz continuity in the state and the law with constant `L`:
`|φ(θ₁, μ₁) - φ(θ₂, μ₂)| ≤ L (|θ₁ - θ₂| + 𝒲₂(μ₁, μ₂))` for all states and all `μ₁, μ₂ ∈ 𝒫₂`. -/
def IsLipschitzW2 {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] (L : ℝ) (φ : E → Measure E → F) : Prop :=
  ∀ θ₁ θ₂ : E, ∀ μ₁ ∈ P2 E, ∀ μ₂ ∈ P2 E,
    ‖φ θ₁ μ₁ - φ θ₂ μ₂‖ ≤ L * (‖θ₁ - θ₂‖ + (wasserstein2 μ₁ μ₂).toReal)

/-- The conditions of (H.1)(1) on the constants: `G ∈ ℝ^{m×n}` has full rank, `α, β₁, β₂ ≥ 0`,
`α + β₁ > 0`, `β₁ + β₂ > 0`, `β₁ > 0` when `m < n`, and `α > 0`, `β₂ > 0` when `m > n`. -/
structure MonotonicityConstants (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ) : Prop where
  rank : G.rank = min m n
  alpha_nonneg : 0 ≤ α
  beta₁_nonneg : 0 ≤ β₁
  beta₂_nonneg : 0 ≤ β₂
  alpha_add_beta₁_pos : 0 < α + β₁
  beta₁_add_beta₂_pos : 0 < β₁ + β₂
  beta₁_pos_of_lt : m < n → 0 < β₁
  alpha_pos_of_gt : n < m → 0 < α
  beta₂_pos_of_gt : n < m → 0 < β₂

/-- (H.1)(1), monotonicity, with the constants `G, α, β₁, β₂`: the conditions on the constants,
and for every `t ∈ [0, T]` and all square-integrable random triples `Θᵢ = (Xᵢ, Yᵢ, Zᵢ)` the
inequality (2.2) between expectations and the inequality for `g`; here `δX = X₁ - X₂` etc. and
the laws are the laws of `Θᵢ` and of `Xᵢ`. -/
structure MonotonicityH1 (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ) : Prop where
  constants : MonotonicityConstants G α β₁ β₂
  coeff : ∀ t ∈ Set.Icc 0 T, ∀ (X₁ X₂ : Ω → Vec n) (Y₁ Y₂ : Ω → Vec m) (Z₁ Z₂ : Ω → Mat m d),
    MemLp X₁ 2 P → MemLp X₂ 2 P → MemLp Y₁ 2 P → MemLp Y₂ 2 P → MemLp Z₁ 2 P → MemLp Z₂ 2 P →
    let Θ₁ := fun ω => Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω)
    let Θ₂ := fun ω => Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω)
    (∫ ω, ⟪gen.b ω t (Θ₁ ω) (law P Θ₁) - gen.b ω t (Θ₂ ω) (law P Θ₂),
        Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)⟫_ℝ ∂P)
      + (∫ ω, ⟪gen.σ ω t (Θ₁ ω) (law P Θ₁) - gen.σ ω t (Θ₂ ω) (law P Θ₂),
        Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)⟫_ℝ ∂P)
      + (∫ ω, ⟪-gen.f ω t (Θ₁ ω) (law P Θ₁) + gen.f ω t (Θ₂ ω) (law P Θ₂),
        Matrix.toEuclideanLin G (X₁ ω - X₂ ω)⟫_ℝ ∂P)
      ≤ -β₁ * ((∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)‖ ^ 2 ∂P)
          + ∫ ω, ‖Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)‖ ^ 2 ∂P)
        - β₂ * ∫ ω, ‖Matrix.toEuclideanLin G (X₁ ω - X₂ ω)‖ ^ 2 ∂P
  terminal : ∀ X₁ X₂ : Ω → Vec n, MemLp X₁ 2 P → MemLp X₂ 2 P →
    α * ∫ ω, ‖Matrix.toEuclideanLin G (X₁ ω - X₂ ω)‖ ^ 2 ∂P
      ≤ ∫ ω, ⟪gen.g ω (X₁ ω) (law P X₁) - gen.g ω (X₂ ω) (law P X₂),
        Matrix.toEuclideanLin G (X₁ ω - X₂ ω)⟫_ℝ ∂P

/-- (H.1)(2), Lipschitz continuity with constant `L ≥ 0`: outside one `P`-null set of `ω`, for all
`t ∈ [0, T]`, the coefficients `b, σ, f` at `(ω, t)` and `g` at `ω` satisfy `IsLipschitzW2 L`. -/
structure LipschitzH1 (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  ae : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) ∧
      IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t)) ∧ IsLipschitzW2 L (gen.g ω)

/-- The part of (H.1)(3) on the coefficients: for every `t ∈ [0, T]`, `b(·, t, 0, δ₀)`,
`σ(·, t, 0, δ₀)`, `f(·, t, 0, δ₀)` lie in `L²(𝓕_t)`, and `g(·, 0, δ₀) ∈ L²(𝓕_T; ℝ^m)`. -/
structure CoeffIntegrability (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    (gen : Generator Ω n m d) : Prop where
  b : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.b ω t 0 (Measure.dirac 0)
  σ : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.σ ω t 0 (Measure.dirac 0)
  f : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.f ω t 0 (Measure.dirac 0)
  g : MemL2At P (𝓕 T) fun ω => gen.g ω 0 (Measure.dirac 0)

/-- (H.1)(3), integrability: `ξ₀ ∈ L²(𝓕_0; ℝ^n)`, and the coefficients at `(0, δ₀)` are as in
`CoeffIntegrability`. -/
structure IntegrabilityH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) : Prop where
  init : MemL2At P (𝓕 0) ξ₀
  coeff : CoeffIntegrability P 𝓕 T gen

/-- Assumption (H.1) with the constants `G, α, β₁, β₂` of (H.1)(1) and `L` of (H.1)(2): the
measurability of its preamble and its items (1), (2), (3). -/
structure AssumptionH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ) : Prop where
  measurable : gen.IsMeasurable (m0 := m0) T
  monotone : MonotonicityH1 P T gen G α β₁ β₂
  lipschitz : LipschitzH1 P T gen L
  integrable : IntegrabilityH1 P 𝓕 T ξ₀ gen

end MVFBSDE
