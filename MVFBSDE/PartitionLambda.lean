/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Partition

/-!
# The λ-family (2.3) and the auxiliary processes on a partition

The objects of the proofs of Proposition 2.1 and Theorem 3.2 on a partition
`0 = t_0 < ⋯ < t_N = T` of `[0, T]`, with `t_i` in place of `i τ_N` and the steps `Δ_i` in
place of `τ_N`.

* `Sources.AdmissibleOn` is the adaptedness and square integrability of the sources of (2.3).
* `SolvesLambdaOn` is the system (2.3) on the partition.
* `Tuple.auxiliaryOn` are the auxiliary processes of Section 3 on the partition.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ} {T : ℝ} {N : ℕ}

/-- The conditions of (2.3) on the sources on a partition: `φ_i, ψ_i, γ_i ∈ L²(𝓕_{t_i})` for
`i < N` and `η ∈ L²(𝓕_T; ℝ^m)`. -/
structure Sources.AdmissibleOn (P : Measure Ω) (𝓕 : Filtration ℝ m0) (π : Partition T N)
    (s : Sources Ω n m d N) : Prop where
  φ : GridAdaptedL2On' P 𝓕 π s.φ
  ψ : GridAdaptedL2On' P 𝓕 π s.ψ
  γ : GridAdaptedL2On' P 𝓕 π s.γ
  η : MemL2At P (𝓕 T) s.η

/-- The system (2.3) on a partition, with the steps `Δ_i` in place of `τ_N`: almost surely, for
every `i < N`,
`ΔX_i = [(1-λ)β₁(-G^*Y_i) + λ b(t_i, Θ_i, ℙ_{Θ_i}) + φ_i] Δ_i
  + [(1-λ)β₁(-G^*Z_i) + λ σ(t_i, Θ_i, ℙ_{Θ_i}) + ψ_i] ΔW_i`,
`ΔY_i = -[(1-λ)β₂ G X_i + λ f(t_i, Θ_i, ℙ_{Θ_i}) + γ_i] Δ_i + Z_i ΔW_i + ΔM_i`,
with `X_0 = ξ₀` and `Y_N = (1-λ) G X_N + λ g(X_N, ℙ_{X_N}) + η`. -/
structure SolvesLambdaOn (P : Measure Ω) (π : Partition T N) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (s : Sources Ω n m d N)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  forward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.X i ω =
    π.step i • ((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω)
        + lam • gen.b ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)) + s.φ i ω)
      + Mat.mulVec ((1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z i ω)
        + lam • gen.σ ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)) + s.ψ i ω)
        (increment W i ω)
  backward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.Y i ω =
    -(π.step i • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (u.X i.castSucc ω)
        + lam • gen.f ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)) + s.γ i ω))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω
  initial : u.X 0 =ᵐ[P] ξ₀
  terminal : ∀ᵐ ω ∂P, u.Y (Fin.last N) ω =
    (1 - lam) • Matrix.toEuclideanLin G (u.X (Fin.last N) ω)
      + lam • gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))) + s.η ω

/-- The auxiliary processes of Section 3 on a partition, built from `u = (X̂, Ŷ, Ẑ, M̂)`:
`Z̄ = Ẑ`, `M̄ = M̂`, `X̄_0 = X̂_0`, `Ȳ_0 = Ŷ_0`, and for `i < N`
`ΔX̄_i = b(t_i, Θ̂_i, ℙ_{Θ̂_i}) Δ_i + σ(t_i, Θ̂_i, ℙ_{Θ̂_i}) ΔW_i`,
`ΔȲ_i = -f(t_i, Θ̂_i, ℙ_{Θ̂_i}) Δ_i + Ẑ_i ΔW_i + ΔM̂_i`. -/
def Tuple.auxiliaryOn (P : Measure Ω) (π : Partition T N) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Tuple Ω n m d N where
  X := Fin.induction (u.X 0) fun i Xi ω => Xi ω
    + (π.step i • gen.b ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))
      + Mat.mulVec (gen.σ ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))) (increment W i ω))
  Y := Fin.induction (u.Y 0) fun i Yi ω => Yi ω
    + (-(π.step i • gen.f ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω)
  Z := u.Z
  M := u.M

end MVFBSDE
