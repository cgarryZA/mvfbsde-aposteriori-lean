/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Scheme
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The a priori estimate of Lemma A.2

The inequality of Lemma A.2 of the paper (arXiv v3, lines 4199–4300) between two solutions of
the family (2.3) with the same parameter `λ₀` and different generators, sources and initial
values. Every term is an expectation of a nonnegative quantity and lies in `[0, ∞]`; the
coefficients `ε`, `1/(4ε)`, `τ_N`, the constants of (H.1) and the constant `C` enter through
`ENNReal.ofReal`. `‖G‖` is the spectral norm of `G`, the operator norm of `x ↦ G x` between the
Euclidean spaces.

* `StabAprioriEstimate` is the inequality.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The inequality of Lemma A.2 for two 4-tuples `u = (X, Y, Z, M)` and `v = (X̄, Ȳ, Z̄, M̄)`,
generators `gen = (b, σ, f, g)` and `gen' = (b̄, σ̄, f̄, ḡ)`, sources `s = (φ, ψ, γ, η)` and
`s' = (φ̄, ψ̄, γ̄, η̄)`, initial values `ξ₀, ξ̄₀`, parameter `lam` (the paper's `λ₀`), constants
`G, α, β₁, β₂`, `ε₁, ε₂, ε₃` and `C`: with `δX = X - X̄` etc.,
`min{1, α} 𝔼|GδX_N|² + ∑_{i<N} 𝔼[β₂|GδX_i|² + β₁(|G^*δY_i|² + |G^*δZ_i|²)] τ_N` is at most
`ε₁ 𝔼|G^*δY_0|² + (4ε₁)⁻¹ 𝔼|δξ₀|² + ε₂ 𝔼|GδX_N|² + (4ε₂)⁻¹ 𝔼|λ₀(g - ḡ)(X̄_N, ℙ_{X̄_N}) + δη|²`
plus `∑_{i<N} 𝔼[ε₂|GδX_i|² + ε₃(|G^*δY_i|² + |G^*δZ_i|²) + ((4ε₂)⁻¹ + τ_N)|λ₀(f̂ - f̄)_i + δγ_i|²
+ ((4ε₃)⁻¹ + τ_N‖G‖²)|λ₀(b̂ - b̄)_i + δφ_i|² + (4ε₃)⁻¹|λ₀(σ̂ - σ̄)_i + δψ_i|²] τ_N` plus
`C ∑_{i<N} 𝔼[|δX_i|² + |δY_i|² + |δZ_i|²] τ_N²`, where `ĥ_i` and `h̄_i` are the coefficients of
`gen` and of `gen'` at `(t_i, Θ̄_i, ℙ_{Θ̄_i})`. -/
def StabAprioriEstimate (P : Measure Ω) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (α β₁ β₂ lam : ℝ) (gen gen' : Generator Ω n m d) (s s' : Sources Ω n m d N)
    (ξ₀ ξ₀' : Ω → Vec n) (u v : Tuple Ω n m d N) (ε₁ ε₂ ε₃ C : ℝ) : Prop :=
  let τ := stepSize T N
  -- `x ↦ G x`, `y ↦ G^* y`, `z ↦ G^* z`, and the spectral norm `‖G‖`
  let Gx : Vec n → Vec m := Matrix.toEuclideanLin G
  let Gty : Vec m → Vec n := Matrix.toEuclideanLin G.transpose
  let Gtz : Mat m d → Mat n d := Mat.leftMul G.transpose
  let normG : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖
  let δX : Fin (N + 1) → Ω → Vec n := fun i ω => u.X i ω - v.X i ω
  let δY : Fin (N + 1) → Ω → Vec m := fun i ω => u.Y i ω - v.Y i ω
  let δZ : Fin N → Ω → Mat m d := fun i ω => u.Z i ω - v.Z i ω
  -- `λ₀(ĥ(t_i) - h̄(t_i)) + δ(source)_i` for `h = b, σ, f`, the coefficients at `Θ̄_i`
  let db : Fin N → Ω → Vec n := fun i ω =>
    lam • (gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - gen'.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + (s.φ i ω - s'.φ i ω)
  let dσ : Fin N → Ω → Mat n d := fun i ω =>
    lam • (gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - gen'.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + (s.ψ i ω - s'.ψ i ω)
  let df : Fin N → Ω → Vec m := fun i ω =>
    lam • (gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - gen'.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + (s.γ i ω - s'.γ i ω)
  -- `λ₀(g(X̄_N, ℙ_{X̄_N}) - ḡ(X̄_N, ℙ_{X̄_N})) + δη`
  let dg : Ω → Vec m := fun ω =>
    lam • (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
      - gen'.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))) + (s.η ω - s'.η ω)
  ENNReal.ofReal (min 1 α) * meanSq P (fun ω => Gx (δX (Fin.last N) ω))
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Gx (δX i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Gty (δY i.castSucc ω)‖ₑ ^ 2 + ‖Gtz (δZ i ω)‖ₑ ^ 2) ∂P)
        * ENNReal.ofReal τ
    ≤ ENNReal.ofReal ε₁ * meanSq P (fun ω => Gty (δY 0 ω))
      + ENNReal.ofReal (1 / (4 * ε₁)) * meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
      + ENNReal.ofReal ε₂ * meanSq P (fun ω => Gx (δX (Fin.last N) ω))
      + ENNReal.ofReal (1 / (4 * ε₂)) * meanSq P dg
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal ε₂ * ‖Gx (δX i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal ε₃ * (‖Gty (δY i.castSucc ω)‖ₑ ^ 2 + ‖Gtz (δZ i ω)‖ₑ ^ 2)
          + ENNReal.ofReal (1 / (4 * ε₂) + τ) * ‖df i ω‖ₑ ^ 2
          + ENNReal.ofReal (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db i ω‖ₑ ^ 2
          + ENNReal.ofReal (1 / (4 * ε₃)) * ‖dσ i ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal τ
      + ENNReal.ofReal C * ∑ i : Fin N,
          (∫⁻ ω, ‖δX i.castSucc ω‖ₑ ^ 2 + ‖δY i.castSucc ω‖ₑ ^ 2 + ‖δZ i ω‖ₑ ^ 2 ∂P)
            * ENNReal.ofReal (τ ^ 2)

end MVFBSDE
