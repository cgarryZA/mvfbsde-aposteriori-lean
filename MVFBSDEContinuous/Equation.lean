/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Ito
import MVFBSDE.Generator

/-!
# The continuous MV-FBSDE (1.1) and Assumption (H.2)

The McKean–Vlasov FBSDE (1.1) of the paper (arXiv v3, lines 353–367), in the Brownian setting of
Section 4 (lines 2373–2385), and the time regularity (H.2) of its coefficients (lines 2389–2397).
For `t ∈ [0, T]`,
`X_t = ξ₀ + ∫_0^t b(s, Θ_s, ℙ_{Θ_s}) ds + ∫_0^t σ(s, Θ_s, ℙ_{Θ_s}) dW_s` and
`Y_t = g(X_T, ℙ_{X_T}) + ∫_t^T f(s, Θ_s, ℙ_{Θ_s}) ds - ∫_t^T Z_s dW_s`,
with `Θ_s = (X_s, Y_s, Z_s)`.
The generator is the one of Sections 2 and 3 (`MVFBSDE.Generator`).

* `InM2 P 𝓕 T U`: `U ∈ ℳ²(0, T)`, adapted on `[0, T]`, jointly measurable and
  `𝔼 ∫_0^T |U_s|² ds < ∞`.
* `SolvesMVFBSDE S T ξ₀ gen X Y Z`: `(X, Y, Z)` lies in `ℳ²` and solves (1.1).
* `TimeRegularity P T gen ρ` is (H.2) with the modulus `ρ` (the paper's `ω̄`).

The paper cites existence and uniqueness of a solution (lines 2380–2385); statements of
Section 4 take a solution as a hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E]

/-- The space `ℳ²(0, T)` of the paper (lines 806–808) for a process on `[0, T]`: `U_t` is
`𝓕_t`-measurable for every `t ∈ [0, T]`, `(ω, s) ↦ U_s(ω)` is measurable on `Ω × [0, T]`, and
`𝔼 ∫_0^T |U_s|² ds < ∞`. -/
structure InM2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (U : ℝ → Ω → E) : Prop where
  adapted : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (U t)
  measurable : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1
  sq_integrable : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P < ∞

variable {P : Measure Ω} [IsProbabilityMeasure P] {n m d : ℕ}

/-- The triple `Θ_s = (X_s, Y_s, Z_s)` of three processes. -/
def tripleProcess (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (s : ℝ)
    (ω : Ω) : Triple n m d :=
  Triple.mk (X s ω) (Y s ω) (Z s ω)

/-- A solution of the MV-FBSDE (1.1) on `[0, T]` in the Brownian setting `S`, with initial value
`ξ₀` and generator `gen`: `X, Y ∈ ℳ²`, `Z` and `σ(·, Θ, ℙ_Θ)` are integrands of the Itô
integral on `[0, T]`, `b(·, Θ, ℙ_Θ)` and `f(·, Θ, ℙ_Θ)` are almost surely integrable on
`[0, T]`, and for every `t ∈ [0, T]`, almost surely,
`X_t = ξ₀ + ∫_0^t b(s, Θ_s, ℙ_{Θ_s}) ds + ∫_0^t σ(s, Θ_s, ℙ_{Θ_s}) dW_s` and
`Y_t = g(X_T, ℙ_{X_T}) + ∫_t^T f(s, Θ_s, ℙ_{Θ_s}) ds - (∫_0^T Z_s dW_s - ∫_0^t Z_s dW_s)`. -/
structure SolvesMVFBSDE (S : BrownianSetting P d) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    Prop where
  X_mem : InM2 P S.filtration T X
  Y_mem : InM2 P S.filtration T Y
  Z_mem : IsItoIntegrand P S.filtration T Z
  σ_mem : IsItoIntegrand P S.filtration T fun s ω =>
    gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))
  b_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  f_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  forward : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ₀ ω
    + (∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    + S.itoIntegral σ_mem t ω
  backward : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T))
    + (∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    - (S.itoIntegral Z_mem T ω - S.itoIntegral Z_mem t ω)

/-- Assumption (H.2), time regularity, with the modulus `ρ : [0, ∞] → [0, ∞]` (the paper's
`ω̄`): `ρ` is
monotone, vanishes at `0` and is continuous at `0`, and outside one `P`-null set of `ω`, for all
`t, s ∈ [0, T]`, all states `θ` and all laws `μ ∈ 𝒫₂`,
`|φ(t, θ, μ) - φ(s, θ, μ)| ≤ ρ(|t - s|)` for `φ = b, σ, f`. -/
structure TimeRegularity (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d)
    (ρ : ℝ≥0∞ → ℝ≥0∞) : Prop where
  monotone : Monotone ρ
  map_zero : ρ 0 = 0
  continuousAt_zero : ContinuousAt ρ 0
  ae : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
    ∀ μ ∈ P2 (Triple n m d),
      ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|) ∧
      ‖gen.σ ω t θ μ - gen.σ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|) ∧
      ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)

omit [IsProbabilityMeasure P] in
/-- A generator whose coefficients do not depend on time satisfies (H.2) with the modulus `0`. -/
lemma timeRegularity_of_const (T : ℝ) (gen : Generator Ω n m d)
    (hb : ∀ ω t s θ μ, gen.b ω t θ μ = gen.b ω s θ μ)
    (hσ : ∀ ω t s θ μ, gen.σ ω t θ μ = gen.σ ω s θ μ)
    (hf : ∀ ω t s θ μ, gen.f ω t θ μ = gen.f ω s θ μ) :
    TimeRegularity P T gen fun _ => 0 :=
  ⟨fun _ _ _ => le_rfl, rfl, continuousAt_const,
    ae_of_all _ fun ω t _ s _ θ μ _ => by simp [hb ω t s, hσ ω t s, hf ω t s]⟩

end MVFBSDE
