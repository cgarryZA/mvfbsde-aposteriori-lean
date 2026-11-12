/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Generator
import MVFBSDE.SolutionSpace

/-!
# The deep BSDE scheme and its terminal loss

The forward Euler scheme (arXiv v3, lines 3031–3054) that the Deep BSDE Solver runs from trial
functions `y₀ : ℝ^n → ℝ^m` and `z_i : ℝ^n → ℝ^{m×d}`, `i < N`, and its terminal loss
`𝔼|Ŷ_N - g(X̂_N, ℙ_{X̂_N})|²` over a trial family `𝒞 = 𝒴 × ∏_i 𝒵_i` (lines 3057–3089). The laws
in the coefficients are the exact laws. The scheme defines `Ẑ_i` for `i < N` only.

* `Trial n m d N` is a choice `(y₀, (z_i)_{i<N})`, and `trialFamily 𝒴 𝒵` the family `𝒞`.
* `LinearGrowth` is linear growth, and `Trial.Admissible` asks it with measurability of every
  trial function.
* `deepX`, `deepY`, `deepZ` are `X̂^{y,z}`, `Ŷ^{y,z}`, `Ẑ^{y,z}`.
* `terminalLoss` is `𝔼|Ŷ^{y,z}_N - g(X̂^{y,z}_N, ℙ_{X̂^{y,z}_N})|²`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The trial functions of the Deep BSDE Solver on `π_N`: `y₀ : ℝ^n → ℝ^m` and
`z_i : ℝ^n → ℝ^{m×d}` for `i < N`. -/
structure Trial (n m d N : ℕ) where
  /-- The initial value function `y₀`. -/
  y₀ : Vec n → Vec m
  /-- The control functions `z_i`. -/
  z : Fin N → Vec n → Mat m d

/-- The trial family `𝒞 = 𝒴 × ∏_{i<N} 𝒵_i` of families `𝒴` of functions `ℝ^n → ℝ^m` and `𝒵_i`
of functions `ℝ^n → ℝ^{m×d}`. -/
def trialFamily (𝒴 : Set (Vec n → Vec m)) (𝒵 : Fin N → Set (Vec n → Mat m d)) :
    Set (Trial n m d N) :=
  {c | c.y₀ ∈ 𝒴 ∧ ∀ i, c.z i ∈ 𝒵 i}

/-- A function `φ : E → F` of linear growth: `|φ(x)| ≤ K (1 + |x|)` for some `K`. -/
def LinearGrowth {E F : Type*} [Norm E] [Norm F] (φ : E → F) : Prop :=
  ∃ K : ℝ, ∀ x, ‖φ x‖ ≤ K * (1 + ‖x‖)

/-- The trial functions are measurable and of linear growth. -/
structure Trial.Admissible (c : Trial n m d N) : Prop where
  measurable_y₀ : Measurable c.y₀
  measurable_z : ∀ i, Measurable (c.z i)
  growth_y₀ : LinearGrowth c.y₀
  growth_z : ∀ i, LinearGrowth (c.z i)

/-- The pair `(X̂_i, Ŷ_i)` of the scheme (lines 3031–3054) driven by `W` from `ξ₀`:
`X̂_0 = ξ₀`, `Ŷ_0 = y₀(X̂_0)`, `Ẑ_i = z_i(X̂_i)`, and for `i < N`
`ΔX̂_i = b(t_i, Θ̂_i, ℙ_{Θ̂_i}) τ_N + σ(t_i, Θ̂_i, ℙ_{Θ̂_i}) ΔW_i`,
`ΔŶ_i = -f(t_i, Θ̂_i, ℙ_{Θ̂_i}) τ_N + Ẑ_i ΔW_i`, with `Θ̂_i = (X̂_i, Ŷ_i, Ẑ_i)`. -/
def deepState (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N) : Fin (N + 1) → Ω → Vec n × Vec m :=
  Fin.induction (fun ω => (ξ₀ ω, c.y₀ (ξ₀ ω))) fun i XY ω =>
    let Θ : Ω → Triple n m d := fun ω' => Triple.mk (XY ω').1 (XY ω').2 (c.z i (XY ω').1)
    ((XY ω).1 + (stepSize T N • gen.b ω (gridTime T N i) (Θ ω) (law P Θ)
        + Mat.mulVec (gen.σ ω (gridTime T N i) (Θ ω) (law P Θ)) (increment W i ω)),
      (XY ω).2 + (-(stepSize T N • gen.f ω (gridTime T N i) (Θ ω) (law P Θ))
        + Mat.mulVec (c.z i (XY ω).1) (increment W i ω)))

/-- The forward component `X̂^{y,z}` of the deep BSDE scheme. -/
def deepX (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N) (i : Fin (N + 1)) (ω : Ω) : Vec n :=
  (deepState P T N ξ₀ gen W c i ω).1

/-- The backward component `Ŷ^{y,z}` of the deep BSDE scheme. -/
def deepY (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N) (i : Fin (N + 1)) (ω : Ω) : Vec m :=
  (deepState P T N ξ₀ gen W c i ω).2

/-- The control component `Ẑ^{y,z}_i = z_i(X̂^{y,z}_i)`, `i < N`, of the deep BSDE scheme. -/
def deepZ (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N) (i : Fin N) (ω : Ω) : Mat m d :=
  c.z i (deepX P T N ξ₀ gen W c i.castSucc ω)

/-- The output `(X̂^{y,z}, Ŷ^{y,z}, Ẑ^{y,z}, 0)` of the deep BSDE scheme as a 4-tuple on
`π_N`. -/
def deepTuple (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N) : Tuple Ω n m d N :=
  Tuple.ofTriple (deepX P T N ξ₀ gen W c) (deepY P T N ξ₀ gen W c) (deepZ P T N ξ₀ gen W c)

/-- The terminal loss `𝔼|Ŷ^{y,z}_N - g(X̂^{y,z}_N, ℙ_{X̂^{y,z}_N})|²` of the deep BSDE scheme,
in `[0, ∞]`. -/
def terminalLoss (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N) : ℝ≥0∞ :=
  meanSq P fun ω => deepY P T N ξ₀ gen W c (Fin.last N) ω
    - gen.g ω (deepX P T N ξ₀ gen W c (Fin.last N) ω)
      (law P (deepX P T N ξ₀ gen W c (Fin.last N)))

section Lemmas

variable (P : Measure Ω) (T : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
  (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N)

@[simp] lemma deepX_zero : deepX P T N ξ₀ gen W c 0 = ξ₀ := rfl

@[simp] lemma deepY_zero (ω : Ω) : deepY P T N ξ₀ gen W c 0 ω = c.y₀ (ξ₀ ω) := rfl

/-- The forward step of the scheme:
`ΔX̂_i = b(t_i, Θ̂_i, ℙ_{Θ̂_i}) τ_N + σ(t_i, Θ̂_i, ℙ_{Θ̂_i}) ΔW_i`,
where `Θ̂_i = (X̂_i, Ŷ_i, Ẑ_i)`. -/
lemma increment_deepX (i : Fin N) (ω : Ω) :
    increment (deepX P T N ξ₀ gen W c) i ω =
      stepSize T N • gen.b ω (gridTime T N i)
          ((deepTuple P T N ξ₀ gen W c).Θ i ω)
          (law P ((deepTuple P T N ξ₀ gen W c).Θ i))
        + Mat.mulVec (gen.σ ω (gridTime T N i)
          ((deepTuple P T N ξ₀ gen W c).Θ i ω)
          (law P ((deepTuple P T N ξ₀ gen W c).Θ i))) (increment W i ω) := by
  simp only [increment_apply, deepX, deepState, Fin.induction_succ]
  rw [add_sub_cancel_left]
  rfl

/-- The backward step of the scheme: `ΔŶ_i = -f(t_i, Θ̂_i, ℙ_{Θ̂_i}) τ_N + Ẑ_i ΔW_i`. -/
lemma increment_deepY (i : Fin N) (ω : Ω) :
    increment (deepY P T N ξ₀ gen W c) i ω =
      -(stepSize T N • gen.f ω (gridTime T N i)
          ((deepTuple P T N ξ₀ gen W c).Θ i ω)
          (law P ((deepTuple P T N ξ₀ gen W c).Θ i)))
        + Mat.mulVec (deepZ P T N ξ₀ gen W c i ω) (increment W i ω) := by
  simp only [increment_apply, deepY, deepState, Fin.induction_succ]
  rw [add_sub_cancel_left]
  rfl

end Lemmas

end MVFBSDE
