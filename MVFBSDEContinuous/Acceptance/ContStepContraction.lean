/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContStepSources

/-!
# The contraction of the continuation step

The map of the continuation step sends an input `(x, y, z, ξ)` to a solution `(X, Y, Z)` of the
interpolated system at `λ₀` with the shifted sources of `ContStepSources`, read as the input
`(X, Y, Z, X_T)`. With the squared distance
`D = 𝔼 ∫_0^T (|δx|² + |δy|² + |δz|²) + 𝔼|δξ|²`, the stability estimate `cont_stability` and the
Lipschitz bounds of (H.1)(2) give `D(out) ≤ (T + 2) C · 8 δ² M · D(in)`, with `C` the constant of
`cont_stability` and `M` a constant of `G, β₁, β₂, L` (`contM`).

* `distM2`, `distL2`: the squared distances in `L²(dt ⊗ dP)` on `[0, T]` and in `L²(P)`.
* `stability_enn`: `cont_stability` in `[0, ∞]`.
* `dist_shift_le`, `distL2_shift_η_le`: the distances of the shifted sources.
* `step_contraction`: the contraction estimate.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

section Dist

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F]

/-- The squared distance `𝔼 ∫_0^T |U_s - V_s|² ds` in `L²(dt ⊗ dP)` on `[0, T]`. -/
def distM2 (P : Measure Ω) (T : ℝ) (U V : ℝ → Ω → E) : ℝ≥0∞ :=
  ∫⁻ p, ‖U p.2 p.1 - V p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))

/-- The squared distance `𝔼|U - V|²` in `L²(P)`. -/
def distL2 (P : Measure Ω) (U V : Ω → E) : ℝ≥0∞ := ∫⁻ ω, ‖U ω - V ω‖ₑ ^ 2 ∂P

lemma enorm_sq_eq_ofReal (v : E) : ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The integral of the squared norm of a square-integrable function, in `[0, ∞]`. -/
lemma ofReal_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : α → E}
    (hU : MemLp U 2 μ) : ENNReal.ofReal (∫ a, ‖U a‖ ^ 2 ∂μ) = ∫⁻ a, ‖U a‖ₑ ^ 2 ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hU.norm.integrable_sq
    (ae_of_all _ fun _ => by positivity)]
  simp_rw [enorm_sq_eq_ofReal]

/-- A real bound `|a|² ≤ c (|u|² + |v|²)` in `[0, ∞]`. -/
lemma enorm_sq_le_of_real {G : Type*} [NormedAddCommGroup G] {a : E} {u : F} {v : G} {c : ℝ}
    (hc : 0 ≤ c) (h : ‖a‖ ^ 2 ≤ c * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal c * (‖u‖ₑ ^ 2 + ‖v‖ₑ ^ 2) := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- A real bound `|a|² ≤ c |u|²` in `[0, ∞]`. -/
lemma enorm_sq_le_of_real' {a : E} {u : F} {c : ℝ} (hc : 0 ≤ c) (h : ‖a‖ ^ 2 ≤ c * ‖u‖ ^ 2) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal c * ‖u‖ₑ ^ 2 := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- `|δ (u + v)|² ≤ 2 δ² (|u|² + |v|²)`. -/
lemma norm_smul_add_sq_le [NormedSpace ℝ E] (δ : ℝ) (u v : E) :
    ‖δ • (u + v)‖ ^ 2 ≤ 2 * δ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have h4 : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith

/-- The quasi-triangle inequality `D(U, W) ≤ 2 (D(U, V) + D(V, W))`. -/
lemma lintegral_sub_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {U V W : α → E}
    (hUV : AEMeasurable (fun a => ‖U a - V a‖ₑ ^ 2) μ) :
    ∫⁻ a, ‖U a - W a‖ₑ ^ 2 ∂μ
      ≤ 2 * (∫⁻ a, ‖U a - V a‖ₑ ^ 2 ∂μ + ∫⁻ a, ‖V a - W a‖ₑ ^ 2 ∂μ) := by
  rw [← lintegral_add_left' hUV, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun a => ?_
  have h : ‖U a - W a‖ₑ ≤ ‖U a - V a‖ₑ + ‖V a - W a‖ₑ := by
    rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
    exact edist_triangle _ _ _
  exact (pow_le_pow_left₀ (zero_le _) h 2).trans (ennreal_add_sq_le _ _)

end Dist

end ContStep

end Acceptance

end MVFBSDE
