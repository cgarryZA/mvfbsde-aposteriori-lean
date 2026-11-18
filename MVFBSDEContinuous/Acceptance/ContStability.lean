/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.ContStability
import MVFBSDEContinuous.Acceptance.WellPosedStability

/-!
# The stability estimate of the interpolated family in continuous time

`cont_stability`: for two solutions of the interpolated system (`PaperSolutionLambda`) at one
`λ ∈ [0, 1]`, under (H.1), adapted coefficients, the joint measurability of the coefficients and
`b(·, ·, 0, δ₀) ∈ ℳ²`,
`𝔼|δX_t|² + 𝔼|δY_t|² + 𝔼 ∫_0^T |δZ|² ≤ C (𝔼|δξ₀|² + 𝔼 ∫_0^T (|δφ|² + |δψ|² + |δγ|²) + 𝔼|δη|²)`.

The differences `δX`, `δY` are square-integrable Itô processes on `[0, T]`. Three identities of
LevyStochCalc give, with `x_s = 𝔼|δX_s|²`, `y_s = 𝔼|δY_s|²`, `z_s = 𝔼|δZ_s|²` and the energy
`σ_s` of the differences of the sources:

* the weighted energy identity for `δX` and the Lipschitz bounds of (H.1)(2): Gronwall's bound
  `x_t ≤ e^{K T} (𝔼|δξ₀|² + K ∫_0^T (y + z) + 3 ∫_0^T σ)` at every `t` (`forward_energy_le`);
* the weighted energy identity for `δY`:
  `y_0 + ∫_0^T (y + z / 2) ≤ e^{K T} (y_T + ∫_0^T (K x + 3σ))` (`backward_energy_le`), and the
  plain one: `y_t ≤ y_0 + ∫_0^T (K (x + y + z) + 3σ)`;
* the expected product identity for `⟪G δX, δY⟫` with the inequalities of (H.1)(1), applied to
  `λ (b, σ, f, g)`, the exact identities of the reference system, and Young's inequality with a
  free parameter `ε` on the source terms and on the initial and terminal pairings:
  `α_λ 𝔼|G δX_T|² + β₁ ∫ (𝔼|G^* δY|² + 𝔼|G^* δZ|²) + β₂ ∫ 𝔼|G δX|²
    ≤ ε/2 (𝔼|G δX_T|² + y_0 + ∫ (𝔼|G^* δY|² + 𝔼|G^* δZ|² + 𝔼|G δX|²))
      + (|G|² 𝔼|δξ₀|² + 𝔼|δη|² + ∫ σ) / (2ε)`, with `α_λ = λ α + 1 - λ`.

The two cases of (H.1)(1) close these inequalities (`alg_case_one`, `alg_case_two`): with
`0 < β₁` and `G` of rank `m`, `G^*` is injective and the second term controls `∫ (y + z)`; with
`0 < α`, `0 < β₂` and `G` of rank `n`, `G` is injective, `α_λ ≥ min α 1` and the first and third
terms control `x_T` and `∫ x`. In both cases `ε` is chosen from the constants alone.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MVFBSDE

set_option linter.unusedSectionVars false

namespace Acceptance

section Algebra

/-- **Absorption.** If `β V ≤ ε (a V + b D) + c D / ε` for every `ε > 0`, with `β > 0` and
`a, b, c ≥ 0`, then `V ≤ C D` for a constant `C` depending on `β, a, b, c` only. -/
lemma absorb {β a b c : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V D : ℝ, 0 ≤ V → 0 ≤ D →
      (∀ ε > 0, β * V ≤ ε * (a * V + b * D) + c * D / ε) → V ≤ C * D := by
  set ε : ℝ := β / (2 * a + 1) with hε
  have h2a : 0 < 2 * a + 1 := by linarith
  have hε0 : 0 < ε := div_pos hβ h2a
  refine ⟨2 / β * (ε * b + c / ε), by positivity, fun V D hV hD h => ?_⟩
  have h1 := h ε hε0
  have h3 : ε * a * V ≤ β / 2 * V := by
    have : ε * a ≤ β / 2 := by
      rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ h2a two_pos]
      nlinarith
    exact mul_le_mul_of_nonneg_right this hV
  have h4 : β / 2 * V ≤ ε * b * D + c / ε * D := by
    have e : c * D / ε = c / ε * D := by ring
    nlinarith
  have h5 : V ≤ 2 / β * (ε * b * D + c / ε * D) := by
    have := mul_le_mul_of_nonneg_left h4 (le_of_lt (div_pos two_pos hβ))
    calc V = 2 / β * (β / 2 * V) := by field_simp
      _ ≤ _ := this
  calc V ≤ 2 / β * (ε * b * D + c / ε * D) := h5
    _ = 2 / β * (ε * b + c / ε) * D := by ring

/-- The bound of the source term: `(c e₀ + e_η + π) / (2ε) ≤ ((c + 1) / 2) D / ε` with
`D = e₀ + π + e_η`. -/
lemma source_div_le {c e0 π eη ε : ℝ} (hc : 0 ≤ c) (he0 : 0 ≤ e0) (hπ : 0 ≤ π) (heη : 0 ≤ eη)
    (hε : 0 < ε) :
    (c * e0 + eη + π) / (2 * ε) ≤ (c + 1) / 2 * (e0 + π + eη) / ε := by
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith [mul_nonneg hc hπ, mul_nonneg hc heη, mul_nonneg hε.le he0, mul_nonneg hε.le hπ,
    mul_nonneg hε.le heη, mul_nonneg (mul_nonneg hε.le hc) hπ,
    mul_nonneg (mul_nonneg hε.le hc) heη]

/-- **The algebra of the first case of (H.1)(1)** (`0 < β₁`, `G^*` injective). The forward
bound, the backward bound, the terminal bound, the bounds through `G`, the injectivity bound
`U ≤ κ ∫ (𝔼|G^* δY|² + 𝔼|G^* δZ|²)` and the monotonicity bound with a free `ε` give
`U + ∫ x + y_0 ≤ C (e₀ + π + e_η)`, `C` depending on the constants only. -/
lemma alg_case_one {T eF K₁ eB cT K₂ cG2 κ β₁ : ℝ} (hT : 0 ≤ T) (heF : 0 ≤ eF) (hK₁ : 0 ≤ K₁)
    (heB : 0 ≤ eB) (hcT : 0 ≤ cT) (hK₂ : 0 ≤ K₂) (hcG : 0 ≤ cG2) (hκ : 0 ≤ κ) (hβ₁ : 0 < β₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e0 π eη xT Ix U y0 yT A IG IgX αl β₂ : ℝ),
      0 ≤ e0 → 0 ≤ π → 0 ≤ eη → 0 ≤ U → 0 ≤ A → 0 ≤ IG → 0 ≤ IgX → 0 ≤ αl → 0 ≤ β₂ →
      xT ≤ eF * (e0 + K₁ * U + 3 * π) → Ix ≤ T * (eF * (e0 + K₁ * U + 3 * π)) →
      y0 ≤ eB * (yT + K₂ * Ix + 3 * π) → yT ≤ cT * (xT + eη) → A ≤ cG2 * xT →
      IgX ≤ cG2 * Ix → U ≤ κ * IG →
      (∀ ε > 0, αl * A + β₁ * IG + β₂ * IgX
        ≤ ε / 2 * (A + y0 + IG + IgX) + (cG2 * e0 + eη + π) / (2 * ε)) →
      U + Ix + y0 ≤ C * (e0 + π + eη) := by
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℝ, a = eF * (K₁ + 3) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a : ℝ, a = eB * (cT * (a₁ + 1) + K₂ * (T * a₁) + 3) := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a : ℝ, a = cG2 * a₁ + a₂ + cG2 * (T * a₁) := ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  have ha₃0 : 0 ≤ a₃ := by rw [ha₃]; positivity
  obtain ⟨C₀, hC₀, hab⟩ := absorb (β := β₁) (a := (1 + a₃ * κ) / 2) (b := a₃ / 2)
    (c := (cG2 + 1) / 2) hβ₁ (by positivity) (by positivity) (by positivity)
  refine ⟨κ * C₀ + (T * a₁ + a₂) * (κ * C₀ + 1), by positivity, ?_⟩
  intro e0 π eη xT Ix U y0 yT A IG IgX αl β₂ he0 hπ heη hU hA0 hIG hIgX hαl hβ₂ hF hFI hB hTm
    hA hgX hK hstar
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = e0 + π + eη := ⟨_, rfl⟩
  rw [← hD]
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = U + D := ⟨_, rfl⟩
  have hDW : D ≤ W := by rw [hW]; linarith
  have hX : e0 + K₁ * U + 3 * π ≤ (K₁ + 3) * W := by
    have e : (K₁ + 3) * W = K₁ * U + K₁ * D + 3 * U + 3 * D := by rw [hW]; ring
    rw [e]
    linarith [mul_nonneg hK₁ hD0]
  have hxT : xT ≤ a₁ * W := calc
    xT ≤ eF * (e0 + K₁ * U + 3 * π) := hF
    _ ≤ eF * ((K₁ + 3) * W) := mul_le_mul_of_nonneg_left hX heF
    _ = a₁ * W := by rw [ha₁]; ring
  have hIx : Ix ≤ T * a₁ * W := calc
    Ix ≤ T * (eF * (e0 + K₁ * U + 3 * π)) := hFI
    _ ≤ T * (eF * ((K₁ + 3) * W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX heF) hT
    _ = T * a₁ * W := by rw [ha₁]; ring
  have hyT : yT ≤ cT * (a₁ + 1) * W := calc
    yT ≤ cT * (xT + eη) := hTm
    _ ≤ cT * (a₁ * W + W) := by
      refine mul_le_mul_of_nonneg_left ?_ hcT
      have : eη ≤ D := by rw [hD]; linarith
      linarith
    _ = cT * (a₁ + 1) * W := by ring
  have hy0 : y0 ≤ a₂ * W := calc
    y0 ≤ eB * (yT + K₂ * Ix + 3 * π) := hB
    _ ≤ eB * (cT * (a₁ + 1) * W + K₂ * (T * a₁ * W) + 3 * W) := by
      refine mul_le_mul_of_nonneg_left ?_ heB
      have h3 : π ≤ W := by rw [hW, hD]; linarith
      have h2 : K₂ * Ix ≤ K₂ * (T * a₁ * W) := mul_le_mul_of_nonneg_left hIx hK₂
      linarith
    _ = a₂ * W := by rw [ha₂]; ring
  have hsum : A + y0 + IgX ≤ a₃ * W := by
    have h1 : A ≤ cG2 * a₁ * W := calc
      A ≤ cG2 * xT := hA
      _ ≤ cG2 * (a₁ * W) := mul_le_mul_of_nonneg_left hxT hcG
      _ = cG2 * a₁ * W := by ring
    have h2 : IgX ≤ cG2 * (T * a₁) * W := calc
      IgX ≤ cG2 * Ix := hgX
      _ ≤ cG2 * (T * a₁ * W) := mul_le_mul_of_nonneg_left hIx hcG
      _ = cG2 * (T * a₁) * W := by ring
    have e : a₃ * W = cG2 * a₁ * W + a₂ * W + cG2 * (T * a₁) * W := by rw [ha₃]; ring
    linarith
  have hIGD : IG ≤ C₀ * D := by
    refine hab IG D hIG hD0 fun ε hε => ?_
    have h1 := hstar ε hε
    have hWle : W ≤ κ * IG + D := by rw [hW]; linarith
    have h2 : A + y0 + IG + IgX ≤ IG + a₃ * (κ * IG + D) := by
      have := mul_le_mul_of_nonneg_left hWle ha₃0
      linarith
    have h3 : ε / 2 * (A + y0 + IG + IgX) ≤ ε / 2 * (IG + a₃ * (κ * IG + D)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 := source_div_le (c := cG2) (ε := ε) hcG he0 hπ heη hε
    rw [← hD] at h4
    have h5 : 0 ≤ αl * A + β₂ * IgX := by positivity
    have e : ε / 2 * (IG + a₃ * (κ * IG + D)) = ε * ((1 + a₃ * κ) / 2 * IG + a₃ / 2 * D) := by
      ring
    have e' : (cG2 + 1) / 2 * D / ε = (cG2 + 1) / 2 * D / ε := rfl
    linarith
  have hUD : U ≤ κ * C₀ * D := calc
    U ≤ κ * IG := hK
    _ ≤ κ * (C₀ * D) := mul_le_mul_of_nonneg_left hIGD hκ
    _ = κ * C₀ * D := by ring
  have hWD : W ≤ (κ * C₀ + 1) * D := by
    have e : (κ * C₀ + 1) * D = κ * C₀ * D + D := by ring
    rw [hW, e]; linarith
  have h1 : Ix ≤ T * a₁ * ((κ * C₀ + 1) * D) :=
    hIx.trans (mul_le_mul_of_nonneg_left hWD (by positivity))
  have h2 : y0 ≤ a₂ * ((κ * C₀ + 1) * D) := hy0.trans (mul_le_mul_of_nonneg_left hWD ha₂0)
  have e : (κ * C₀ + (T * a₁ + a₂) * (κ * C₀ + 1)) * D
      = κ * C₀ * D + T * a₁ * ((κ * C₀ + 1) * D) + a₂ * ((κ * C₀ + 1) * D) := by ring
  rw [e]
  linarith

/-- **The algebra of the second case of (H.1)(1)** (`0 < α`, `0 < β₂`, `G` injective). With
`α₀ ≤ α_λ`, `x_T ≤ κ 𝔼|G δX_T|²`, `∫ x ≤ κ ∫ 𝔼|G δX|²` and
`∫ (𝔼|G^* δY|² + 𝔼|G^* δZ|²) ≤ c_Y U`, the backward, the terminal and the monotonicity bounds
give `U + ∫ x + y_0 ≤ C (e₀ + π + e_η)`, `C` depending on the constants only. -/
lemma alg_case_two {eB cT K₂ cG2 cY κ α₀ β₂ : ℝ} (heB : 0 ≤ eB) (hcT : 0 ≤ cT)
    (hK₂ : 0 ≤ K₂) (hcG : 0 ≤ cG2) (hcY : 0 ≤ cY) (hκ : 0 ≤ κ) (hα₀ : 0 < α₀) (hβ₂ : 0 < β₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e0 π eη xT Ix U y0 yT A IG IgX αl β₁ : ℝ),
      0 ≤ e0 → 0 ≤ π → 0 ≤ eη → 0 ≤ U → 0 ≤ y0 → 0 ≤ A → 0 ≤ IG →
      0 ≤ IgX → α₀ ≤ αl → 0 ≤ β₁ →
      y0 + U / 2 ≤ eB * (yT + K₂ * Ix + 3 * π) → yT ≤ cT * (xT + eη) →
      xT ≤ κ * A → Ix ≤ κ * IgX → IG ≤ cY * U →
      (∀ ε > 0, αl * A + β₁ * IG + β₂ * IgX
        ≤ ε / 2 * (A + y0 + IG + IgX) + (cG2 * e0 + eη + π) / (2 * ε)) →
      U + Ix + y0 ≤ C * (e0 + π + eη) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min α₀ β₂ := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min hα₀ hβ₂
  obtain ⟨b₁, hb₁⟩ : ∃ b : ℝ, b = eB * (cT * κ + K₂ * κ) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℝ, b = eB * (cT + 3) := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; positivity
  have hb₂0 : 0 ≤ b₂ := by rw [hb₂]; positivity
  obtain ⟨C₀, hC₀, hab⟩ := absorb (β := μ) (a := (1 + (1 + 2 * cY) * b₁) / 2)
    (b := (1 + 2 * cY) * b₂ / 2) (c := (cG2 + 1) / 2) hμ0 (by positivity) (by positivity)
    (by positivity)
  refine ⟨2 * (b₁ * C₀ + b₂) + κ * C₀ + (b₁ * C₀ + b₂), by positivity, ?_⟩
  intro e0 π eη xT Ix U y0 yT A IG IgX αl β₁ he0 hπ heη hU hy00 hA0 hIG0 hIgX hαl hβ₁
    hB hTm hxT hIx hIGU hstar
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = e0 + π + eη := ⟨_, rfl⟩
  rw [← hD]
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hyU : y0 + U / 2 ≤ b₁ * (A + IgX) + b₂ * D := by
    refine hB.trans ?_
    have h1 : cT * (xT + eη) ≤ cT * (κ * A + D) := by
      refine mul_le_mul_of_nonneg_left ?_ hcT
      have : eη ≤ D := by rw [hD]; linarith
      linarith
    have h2 : K₂ * Ix ≤ K₂ * (κ * IgX) := mul_le_mul_of_nonneg_left hIx hK₂
    have h3 : π ≤ D := by rw [hD]; linarith
    have h4 : yT + K₂ * Ix + 3 * π ≤ cT * (κ * A + D) + K₂ * (κ * IgX) + 3 * D := by
      linarith
    have h5 : cT * (κ * A + D) + K₂ * (κ * IgX) + 3 * D
        ≤ (cT * κ + K₂ * κ) * (A + IgX) + (cT + 3) * D := by
      have e : (cT * κ + K₂ * κ) * (A + IgX) + (cT + 3) * D
          = cT * (κ * A + D) + K₂ * (κ * IgX) + 3 * D + (cT * κ * IgX + K₂ * κ * A) := by ring
      rw [e]
      have : 0 ≤ cT * κ * IgX + K₂ * κ * A := by positivity
      linarith
    calc eB * (yT + K₂ * Ix + 3 * π)
        ≤ eB * ((cT * κ + K₂ * κ) * (A + IgX) + (cT + 3) * D) :=
          mul_le_mul_of_nonneg_left (h4.trans h5) heB
      _ = b₁ * (A + IgX) + b₂ * D := by rw [hb₁, hb₂]; ring
  have hyIG : y0 + IG ≤ (1 + 2 * cY) * (b₁ * (A + IgX) + b₂ * D) := by
    have h1 : y0 + IG ≤ (1 + 2 * cY) * (y0 + U / 2) := by
      have e : (1 + 2 * cY) * (y0 + U / 2) = y0 + U / 2 + 2 * cY * y0 + cY * U := by ring
      rw [e]
      have : 0 ≤ 2 * cY * y0 := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hyU (by positivity))
  have hV : A + IgX ≤ C₀ * D := by
    refine hab (A + IgX) D (by positivity) hD0 fun ε hε => ?_
    have h1 := hstar ε hε
    have h2 : μ * (A + IgX) ≤ αl * A + β₁ * IG + β₂ * IgX := by
      have e1 : μ * A ≤ αl * A :=
        mul_le_mul_of_nonneg_right (hμ ▸ (min_le_left _ _).trans hαl) hA0
      have e2 : μ * IgX ≤ β₂ * IgX := mul_le_mul_of_nonneg_right (hμ ▸ min_le_right _ _) hIgX
      have e3 : 0 ≤ β₁ * IG := mul_nonneg hβ₁ hIG0
      linarith
    have h3 : A + y0 + IG + IgX ≤ (A + IgX) + (1 + 2 * cY) * (b₁ * (A + IgX) + b₂ * D) := by
      linarith
    have h4 : ε / 2 * (A + y0 + IG + IgX)
        ≤ ε / 2 * ((A + IgX) + (1 + 2 * cY) * (b₁ * (A + IgX) + b₂ * D)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 := source_div_le (c := cG2) (ε := ε) hcG he0 hπ heη hε
    rw [← hD] at h5
    have e : ε / 2 * ((A + IgX) + (1 + 2 * cY) * (b₁ * (A + IgX) + b₂ * D))
        = ε * ((1 + (1 + 2 * cY) * b₁) / 2 * (A + IgX) + (1 + 2 * cY) * b₂ / 2 * D) := by ring
    linarith
  have h1 : y0 + U / 2 ≤ b₁ * C₀ * D + b₂ * D := by
    have := mul_le_mul_of_nonneg_left hV hb₁0
    have e : b₁ * (C₀ * D) = b₁ * C₀ * D := by ring
    linarith
  have h2 : Ix ≤ κ * C₀ * D := by
    have : IgX ≤ C₀ * D := by linarith
    calc Ix ≤ κ * IgX := hIx
      _ ≤ κ * (C₀ * D) := mul_le_mul_of_nonneg_left this hκ
      _ = κ * C₀ * D := by ring
  have e : (2 * (b₁ * C₀ + b₂) + κ * C₀ + (b₁ * C₀ + b₂)) * D
      = 2 * (b₁ * C₀ * D + b₂ * D) + κ * C₀ * D + (b₁ * C₀ * D + b₂ * D) := by ring
  rw [e]
  linarith

end Algebra

section Energy

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ℱ : Filtration ℝ m0} {T : ℝ}

open LevyStochCalc.Ito.FiniteHorizon in
/-- The time integral of the squared norm of the integrand of an isometry is integrable on
`[0, T]`. -/
lemma integrableOn_integrand_sq {M : ℝ → Ω → E} {H : ℝ → Ω → F}
    (hM : HasPolarisedIsometryOn P T M M H H) :
    IntegrableOn (fun s => ∫ ω, ‖H s ω‖ ^ 2 ∂P) (Set.Icc 0 T) :=
  ((memLp_two_iff_integrable_sq_norm hM.integrand_left.1).1 hM.integrand_left).integral_prod_right

open LevyStochCalc.Ito.FiniteHorizon in
/-- The energy rate `s ↦ 2 𝔼⟪X_s, a_s⟫` of an Itô process is integrable on `[0, t]`. -/
lemma integrableOn_two_rate {X a M : ℝ → Ω → E} {X₀ : Ω → E}
    (hX : IsL2ItoProcessOn ℱ P T X X₀ a M) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntegrableOn (fun s => 2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P) (Set.Icc 0 t) :=
  (integrableOn_rate hX hX ht0 htT).congr_fun (fun s _ => integral_inner_add_inner_eq s)
    measurableSet_Icc

open LevyStochCalc.Ito.FiniteHorizon in
/-- An Itô process on `[0, T]` has at time `0` the second moment of its initial value. -/
lemma integral_norm_sq_zero {X a M : ℝ → Ω → E} {X₀ : Ω → E} {H : ℝ → Ω → F}
    (hT : 0 ≤ T) (hX : IsL2ItoProcessOn ℱ P T X X₀ a M) (hM : HasPolarisedIsometryOn P T M M H H) :
    ∫ ω, ‖X 0 ω‖ ^ 2 ∂P = ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
  rw [integral_norm_sq_eq hX hM le_rfl hT]
  simp [Set.Icc_self]

open LevyStochCalc.Ito.FiniteHorizon in
/-- **Gronwall's bound for a forward Itô process with a source.** If `X = X₀ + ∫ a ds + M` on
`[0, T]`, `𝔼|M_t|² = 𝔼 ∫_0^t |H|²` and `2 𝔼⟪X_s, a_s⟫ + 𝔼|H_s|² ≤ C 𝔼|X_s|² + u_s` at almost
every time with `C ≥ 0` and `u ≥ 0` integrable, then for every `t ∈ [0, T]`,
`𝔼|X_t|² ≤ e^{C T} (𝔼|X₀|² + ∫_0^T u)`. -/
theorem forward_energy_le (hT : 0 < T) {X a M : ℝ → Ω → E} {X₀ : Ω → E} {H : ℝ → Ω → F}
    (hX : IsL2ItoProcessOn ℱ P T X X₀ a M) (hM : HasPolarisedIsometryOn P T M M H H)
    (hxint : IntegrableOn (fun s => ∫ ω, ‖X s ω‖ ^ 2 ∂P) (Set.Icc 0 T))
    {C : ℝ} (hC : 0 ≤ C) {u : ℝ → ℝ} (hu : IntegrableOn u (Set.Icc 0 T))
    (hu0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), 0 ≤ u s)
    (hbound : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P ≤ C * ∫ ω, ‖X s ω‖ ^ 2 ∂P + u s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ Real.exp (C * T) * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P + ∫ s in Set.Icc 0 T, u s) := by
  have hU0 : 0 ≤ ∫ s in Set.Icc 0 T, u s := setIntegral_nonneg_of_ae_restrict hu0
  have hx0 : 0 ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hexp : 1 ≤ Real.exp (C * T) := Real.one_le_exp (mul_nonneg hC hT.le)
  rcases ht.1.eq_or_lt with h0 | ht0
  · subst h0
    rw [integral_norm_sq_zero hT.le hX hM]
    nlinarith
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have hid := exp_mul_integral_norm_sq_eq hX hM ht0 ht.2 (-C)
  have hI1 : IntegrableOn (fun s => Real.exp (-C * s) * (-C * ∫ ω, ‖X s ω‖ ^ 2 ∂P
      + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P))) (Set.Icc 0 t) :=
    IntegrableOn.continuousOn_mul (by fun_prop)
      (show IntegrableOn (fun s => -C * ∫ ω, ‖X s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P)) (Set.Icc 0 t) volume from
        ((hxint.mono_set hsub).const_mul (-C)).add ((integrableOn_two_rate hX ht.1 ht.2).add
          ((integrableOn_integrand_sq hM).mono_set hsub))) isCompact_Icc
  have hle : ∫ s in Set.Icc 0 t, Real.exp (-C * s) * (-C * ∫ ω, ‖X s ω‖ ^ 2 ∂P
      + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P)) ≤ ∫ s in Set.Icc 0 t, u s := by
    refine setIntegral_mono_ae_restrict hI1 (hu.mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hbound,
      ae_restrict_of_ae_restrict_of_subset hsub hu0, ae_restrict_mem measurableSet_Icc]
      with s hs hs0 hsI
    have he1 : Real.exp (-C * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hsI.1])
    have he0 : 0 < Real.exp (-C * s) := Real.exp_pos _
    have h1 : -C * ∫ ω, ‖X s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P) ≤ u s := by linarith
    calc Real.exp (-C * s) * (-C * ∫ ω, ‖X s ω‖ ^ 2 ∂P
          + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P))
        ≤ Real.exp (-C * s) * u s := mul_le_mul_of_nonneg_left h1 he0.le
      _ ≤ 1 * u s := mul_le_mul_of_nonneg_right he1 hs0
      _ = u s := one_mul _
  have hmono : ∫ s in Set.Icc 0 t, u s ≤ ∫ s in Set.Icc 0 T, u s :=
    setIntegral_mono_set hu hu0 (Eventually.of_forall hsub)
  have hxt : Real.exp (-C * t) * ∫ ω, ‖X t ω‖ ^ 2 ∂P
      ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P + ∫ s in Set.Icc 0 T, u s := by linarith
  have hxt' : ∫ ω, ‖X t ω‖ ^ 2 ∂P
      = Real.exp (C * t) * (Real.exp (-C * t) * ∫ ω, ‖X t ω‖ ^ 2 ∂P) := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have het : Real.exp (C * t) ≤ Real.exp (C * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hC)
  rw [hxt']
  calc Real.exp (C * t) * (Real.exp (-C * t) * ∫ ω, ‖X t ω‖ ^ 2 ∂P)
      ≤ Real.exp (C * t) * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P + ∫ s in Set.Icc 0 T, u s) :=
        mul_le_mul_of_nonneg_left hxt (Real.exp_pos _).le
    _ ≤ Real.exp (C * T) * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P + ∫ s in Set.Icc 0 T, u s) :=
        mul_le_mul_of_nonneg_right het (by positivity)

open LevyStochCalc.Ito.FiniteHorizon in
/-- **The energy bound of a backward Itô process with a source.** If `Y = Y₀ + ∫ a ds + N` on
`[0, T]`, `𝔼|N_t|² = 𝔼 ∫_0^t |K|²` and `2 𝔼⟪Y_s, a_s⟫ ≥ -C 𝔼|Y_s|² - 𝔼|K_s|² / 2 - v_s` at
almost every time with `C ≥ 0` and `v ≥ 0` integrable, then
`𝔼|Y₀|² + ∫_0^T (𝔼|Y|² + 𝔼|K|² / 2) ≤ e^{(C + 1) T} (𝔼|Y_T|² + ∫_0^T v)`. -/
theorem backward_energy_le (hT : 0 < T) {Y a N : ℝ → Ω → E} {Y₀ : Ω → E} {K : ℝ → Ω → F}
    (hY : IsL2ItoProcessOn ℱ P T Y Y₀ a N) (hN : HasPolarisedIsometryOn P T N N K K)
    (hyint : IntegrableOn (fun s => ∫ ω, ‖Y s ω‖ ^ 2 ∂P) (Set.Icc 0 T))
    {C : ℝ} (hC : 0 ≤ C) {v : ℝ → ℝ} (hv : IntegrableOn v (Set.Icc 0 T))
    (hv0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), 0 ≤ v s)
    (hbound : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      -(C * ∫ ω, ‖Y s ω‖ ^ 2 ∂P) - (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2 - v s
        ≤ 2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P) :
    ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P
        + ∫ s in Set.Icc 0 T, (∫ ω, ‖Y s ω‖ ^ 2 ∂P + (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2)
      ≤ Real.exp ((C + 1) * T) * (∫ ω, ‖Y T ω‖ ^ 2 ∂P + ∫ s in Set.Icc 0 T, v s) := by
  set β : ℝ := C + 1 with hβ
  have hβ0 : 0 ≤ β := by linarith
  have hid := exp_mul_integral_norm_sq_eq hY hN hT le_rfl β
  have hr2 := integrableOn_integrand_sq hN
  have huint : IntegrableOn (fun s => ∫ ω, ‖Y s ω‖ ^ 2 ∂P + (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2)
      (Set.Icc 0 T) := hyint.add (hr2.div_const 2)
  have hI1 : IntegrableOn (fun s => Real.exp (β * s) * (β * ∫ ω, ‖Y s ω‖ ^ 2 ∂P
      + (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P))) (Set.Icc 0 T) :=
    IntegrableOn.continuousOn_mul (by fun_prop)
      (show IntegrableOn (fun s => β * ∫ ω, ‖Y s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P)) (Set.Icc 0 T) volume from
        (hyint.const_mul β).add ((integrableOn_two_rate hY hT.le le_rfl).add hr2)) isCompact_Icc
  have hI2 : IntegrableOn (fun s => (∫ ω, ‖Y s ω‖ ^ 2 ∂P + (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2)
      - Real.exp (β * T) * v s) (Set.Icc 0 T) := huint.sub (hv.const_mul _)
  have hle : ∫ s in Set.Icc 0 T, ((∫ ω, ‖Y s ω‖ ^ 2 ∂P + (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2)
      - Real.exp (β * T) * v s)
      ≤ ∫ s in Set.Icc 0 T, Real.exp (β * s) * (β * ∫ ω, ‖Y s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P)) := by
    refine setIntegral_mono_ae_restrict hI2 hI1 ?_
    filter_upwards [hbound, hv0, ae_restrict_mem measurableSet_Icc] with s hs hs0 hsI
    have he1 : 1 ≤ Real.exp (β * s) := Real.one_le_exp (mul_nonneg hβ0 hsI.1)
    have heT : Real.exp (β * s) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsI.2 hβ0)
    have hy0 : 0 ≤ ∫ ω, ‖Y s ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hk0 : 0 ≤ ∫ ω, ‖K s ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    set w := ∫ ω, ‖Y s ω‖ ^ 2 ∂P + (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2 with hw
    have hw0 : 0 ≤ w := by positivity
    have h1 : w - v s ≤ β * ∫ ω, ‖Y s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P) := by
      simp only [hw, hβ]; linarith
    have h2 : w - Real.exp (β * T) * v s ≤ Real.exp (β * s) * (w - v s) := by
      have : w ≤ Real.exp (β * s) * w := le_mul_of_one_le_left hw0 he1
      have : Real.exp (β * s) * v s ≤ Real.exp (β * T) * v s :=
        mul_le_mul_of_nonneg_right heT hs0
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  rw [integral_sub huint (hv.const_mul _), integral_const_mul] at hle
  have hY0 : 0 ≤ ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hv' : 0 ≤ ∫ s in Set.Icc 0 T, v s := setIntegral_nonneg_of_ae_restrict hv0
  have hexp : 1 ≤ Real.exp (β * T) := Real.one_le_exp (mul_nonneg hβ0 hT.le)
  have : ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P ≤ Real.exp (β * T) * ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P :=
    le_mul_of_one_le_left hY0 hexp
  rw [mul_add]
  linarith

open LevyStochCalc.Ito.FiniteHorizon in
/-- **The energy of an Itô process at every time.** If `2 𝔼⟪Y_s, a_s⟫ + 𝔼|K_s|² ≤ w_s` at
almost every time with `w ≥ 0` integrable, then `𝔼|Y_t|² ≤ 𝔼|Y₀|² + ∫_0^T w` for every
`t ∈ [0, T]`. -/
theorem energy_le_of_rate_le {Y a N : ℝ → Ω → E} {Y₀ : Ω → E} {K : ℝ → Ω → F}
    (hY : IsL2ItoProcessOn ℱ P T Y Y₀ a N) (hN : HasPolarisedIsometryOn P T N N K K)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Icc 0 T))
    (hw0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), 0 ≤ w s)
    (hbound : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P ≤ w s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ ω, ‖Y t ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P + ∫ s in Set.Icc 0 T, w s := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have hid := integral_norm_sq_eq hY hN ht.1 ht.2
  have hKt : Integrable (fun p : Ω × ℝ => ‖K p.2 p.1‖ ^ 2)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) :=
    ((memLp_two_iff_integrable_sq_norm hN.integrand_left.1).1 hN.integrand_left).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
  rw [integral_integral_swap (f := fun ω r => ‖K r ω‖ ^ 2) hKt] at hid
  have hr1 := integrableOn_two_rate hY ht.1 ht.2
  have hr2 := (integrableOn_integrand_sq hN).mono_set hsub
  have hle : ∫ s in Set.Icc 0 t, (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P)
      ≤ ∫ s in Set.Icc 0 t, w s :=
    setIntegral_mono_ae_restrict (hr1.add hr2) (hw.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hbound)
  rw [integral_add hr1 hr2, integral_const_mul] at hle
  have hmono : ∫ s in Set.Icc 0 t, w s ≤ ∫ s in Set.Icc 0 T, w s :=
    setIntegral_mono_set hw hw0 (Eventually.of_forall hsub)
  linarith

end Energy

section Pointwise

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The squared norm of a square-integrable function is integrable. -/
lemma integrable_sq {U : Ω → E} (hU : MemLp U 2 P) : Integrable (fun ω => ‖U ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hU.1).1 hU

/-- The integral of a sum of three integrable functions. -/
lemma integral_add3 {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hh : Integrable h P) :
    ∫ ω, (f ω + g ω + h ω) ∂P = (∫ ω, f ω ∂P) + (∫ ω, g ω ∂P) + ∫ ω, h ω ∂P := by
  rw [integral_add (f := fun ω => f ω + g ω) (hf.add hg) hh, integral_add hf hg]

/-- If `|U| ≤ c |V|` pointwise with `c ≥ 0` and `V ∈ L²`, then `𝔼|U|² ≤ c² 𝔼|V|²`. -/
lemma integral_sq_le_of_norm_le {U : Ω → E} {V : Ω → F} (hV : MemLp V 2 P) {c : ℝ}
    (_hc : 0 ≤ c) (h : ∀ ω, ‖U ω‖ ≤ c * ‖V ω‖) :
    ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ c ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_sq hV).const_mul _) (Eventually.of_forall fun ω => ?_)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h ω) 2
  nlinarith [h1]

/-- `𝔼|U + V + W|² ≤ 3 (𝔼|U|² + 𝔼|V|² + 𝔼|W|²)`. -/
lemma integral_sq_add3_le {U V W : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hW : MemLp W 2 P) :
    ∫ ω, ‖U ω + V ω + W ω‖ ^ 2 ∂P
      ≤ 3 * (∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, ‖V ω‖ ^ 2 ∂P + ∫ ω, ‖W ω‖ ^ 2 ∂P) := by
  have iU := integrable_sq hU
  have iV := integrable_sq hV
  have iW := integrable_sq hW
  have e : ∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, ‖V ω‖ ^ 2 ∂P + ∫ ω, ‖W ω‖ ^ 2 ∂P
      = ∫ ω, (‖U ω‖ ^ 2 + ‖V ω‖ ^ 2 + ‖W ω‖ ^ 2) ∂P := by
    rw [integral_add (f := fun ω => ‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) (iU.add iV) iW,
      integral_add iU iV]
  rw [e, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (((iU.add iV).add iW).const_mul _) (Eventually.of_forall fun ω => ?_)
  have h1 : ‖U ω + V ω + W ω‖ ≤ ‖U ω‖ + ‖V ω‖ + ‖W ω‖ := norm_add₃_le
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  change ‖U ω + V ω + W ω‖ ^ 2 ≤ 3 * (‖U ω‖ ^ 2 + ‖V ω‖ ^ 2 + ‖W ω‖ ^ 2)
  nlinarith [sq_nonneg (‖U ω‖ - ‖V ω‖), sq_nonneg (‖U ω‖ - ‖W ω‖),
    sq_nonneg (‖V ω‖ - ‖W ω‖)]

/-- **Young's inequality in expectation.** For `U, V ∈ L²` and `c > 0`,
`2 𝔼⟪U, V⟫ ≤ c 𝔼|U|² + c⁻¹ 𝔼|V|²`. -/
lemma two_integral_inner_le {U V : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P) {c : ℝ}
    (hc : 0 < c) :
    2 * ∫ ω, ⟪U ω, V ω⟫ ∂P ≤ c * ∫ ω, ‖U ω‖ ^ 2 ∂P + c⁻¹ * ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have iU := integrable_sq hU
  have iV := integrable_sq hV
  have i1 := LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp hU hV
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (iU.const_mul _) (iV.const_mul _)]
  refine integral_mono (i1.const_mul _) ((iU.const_mul _).add (iV.const_mul _)) fun ω => ?_
  have h1 := real_inner_le_norm (U ω) (V ω)
  have h2 : 0 ≤ (c * ‖U ω‖ - ‖V ω‖) ^ 2 / c := by positivity
  have h3 : (c * ‖U ω‖ - ‖V ω‖) ^ 2 / c
      = c * ‖U ω‖ ^ 2 + c⁻¹ * ‖V ω‖ ^ 2 - 2 * (‖U ω‖ * ‖V ω‖) := by
    field_simp
    ring
  linarith

/-- The lower form of Young's inequality: `-(c 𝔼|U|² + c⁻¹ 𝔼|V|²) ≤ 2 𝔼⟪U, V⟫`. -/
lemma neg_le_two_integral_inner {U V : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P) {c : ℝ}
    (hc : 0 < c) :
    -(c * ∫ ω, ‖U ω‖ ^ 2 ∂P + c⁻¹ * ∫ ω, ‖V ω‖ ^ 2 ∂P) ≤ 2 * ∫ ω, ⟪U ω, V ω⟫ ∂P := by
  have h := two_integral_inner_le hU hV.neg hc
  simp only [Pi.neg_apply, inner_neg_right, integral_neg, norm_neg] at h
  linarith

variable {n m d : ℕ}

/-- **The forward rate at one time.** If the drift is `a = u₁ + u₂ + u₃` and the integrand is
`H = w₁ + w₂ + w₃` with `𝔼|u₁|² ≤ c₁² y`, `𝔼|w₁|² ≤ c₂² z`,
`𝔼|u₂|², 𝔼|w₂|² ≤ 4 L² (x + y + z)`, then
`2 𝔼⟪δx, a⟫ + 𝔼|H|² ≤ K x + K (y + z) + 3 (𝔼|u₃|² + 𝔼|w₃|²)` with
`K = 24 L² + 3 (c₁² + c₂²) + 1`. -/
lemma pt_forward {L c₁ c₂ : ℝ} {x a u₁ u₂ u₃ : Ω → Vec n} {y : Ω → Vec m} {z : Ω → Mat m d}
    {H w₁ w₂ w₃ : Ω → Mat n d} (hx : MemLp x 2 P) (hu₁ : MemLp u₁ 2 P) (hu₂ : MemLp u₂ 2 P)
    (hu₃ : MemLp u₃ 2 P) (hw₁ : MemLp w₁ 2 P) (hw₂ : MemLp w₂ 2 P) (hw₃ : MemLp w₃ 2 P)
    (ha : ∀ ω, a ω = u₁ ω + u₂ ω + u₃ ω) (hH : ∀ ω, H ω = w₁ ω + w₂ ω + w₃ ω)
    (e₁ : ∫ ω, ‖u₁ ω‖ ^ 2 ∂P ≤ c₁ ^ 2 * ∫ ω, ‖y ω‖ ^ 2 ∂P)
    (e₂ : ∫ ω, ‖u₂ ω‖ ^ 2 ∂P
      ≤ 4 * L ^ 2 * (∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P))
    (e₃ : ∫ ω, ‖w₁ ω‖ ^ 2 ∂P ≤ c₂ ^ 2 * ∫ ω, ‖z ω‖ ^ 2 ∂P)
    (e₄ : ∫ ω, ‖w₂ ω‖ ^ 2 ∂P
      ≤ 4 * L ^ 2 * (∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P)) :
    2 * ∫ ω, ⟪x ω, a ω⟫ ∂P + ∫ ω, ‖H ω‖ ^ 2 ∂P
      ≤ (24 * L ^ 2 + 3 * (c₁ ^ 2 + c₂ ^ 2) + 1) * ∫ ω, ‖x ω‖ ^ 2 ∂P
        + (24 * L ^ 2 + 3 * (c₁ ^ 2 + c₂ ^ 2) + 1)
          * (∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P)
        + 3 * (∫ ω, ‖u₃ ω‖ ^ 2 ∂P + ∫ ω, ‖w₃ ω‖ ^ 2 ∂P) := by
  have hae : a = fun ω => u₁ ω + u₂ ω + u₃ ω := funext ha
  have hHe : H = fun ω => w₁ ω + w₂ ω + w₃ ω := funext hH
  have hamem : MemLp a 2 P := by rw [hae]; exact (hu₁.add hu₂).add hu₃
  have h1 := two_integral_inner_le hx hamem one_pos
  have h2 := integral_sq_add3_le hu₁ hu₂ hu₃
  have h3 := integral_sq_add3_le hw₁ hw₂ hw₃
  have ea : ∫ ω, ‖a ω‖ ^ 2 ∂P = ∫ ω, ‖u₁ ω + u₂ ω + u₃ ω‖ ^ 2 ∂P := by rw [hae]
  have eH : ∫ ω, ‖H ω‖ ^ 2 ∂P = ∫ ω, ‖w₁ ω + w₂ ω + w₃ ω‖ ^ 2 ∂P := by rw [hHe]
  rw [← ea] at h2
  rw [← eH] at h3
  have hx0 : 0 ≤ ∫ ω, ‖x ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hy0 : 0 ≤ ∫ ω, ‖y ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hz0 : 0 ≤ ∫ ω, ‖z ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  simp only [one_mul, inv_one] at h1
  nlinarith [mul_nonneg (sq_nonneg c₁) hz0, mul_nonneg (sq_nonneg c₂) hy0,
    mul_nonneg (sq_nonneg c₁) hx0, mul_nonneg (sq_nonneg c₂) hx0]

/-- **The backward rate at one time.** If the drift is `a = -(u₁ + u₂ + u₃)` with
`𝔼|u₁|² ≤ c² x` and `𝔼|u₂|² ≤ 4 L² (x + y + z)`, then
`-(24 L² + 3/2) y - z / 2 - ((1 + 3 c²) x + 3 𝔼|u₃|²) ≤ 2 𝔼⟪δy, a⟫` and
`2 𝔼⟪δy, a⟫ + z ≤ (1 + 12 L² + 3 c²) (x + y + z) + 3 𝔼|u₃|²`. -/
lemma pt_backward {L c : ℝ} {x : Ω → Vec n} {y a u₁ u₂ u₃ : Ω → Vec m} {z : Ω → Mat m d}
    (hy : MemLp y 2 P) (hu₁ : MemLp u₁ 2 P) (hu₂ : MemLp u₂ 2 P) (hu₃ : MemLp u₃ 2 P)
    (ha : ∀ ω, a ω = -(u₁ ω + u₂ ω + u₃ ω))
    (e₁ : ∫ ω, ‖u₁ ω‖ ^ 2 ∂P ≤ c ^ 2 * ∫ ω, ‖x ω‖ ^ 2 ∂P)
    (e₂ : ∫ ω, ‖u₂ ω‖ ^ 2 ∂P
      ≤ 4 * L ^ 2 * (∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P)) :
    (-((24 * L ^ 2 + 3 / 2) * ∫ ω, ‖y ω‖ ^ 2 ∂P) - (∫ ω, ‖z ω‖ ^ 2 ∂P) / 2
        - ((1 + 3 * c ^ 2) * ∫ ω, ‖x ω‖ ^ 2 ∂P + 3 * ∫ ω, ‖u₃ ω‖ ^ 2 ∂P)
      ≤ 2 * ∫ ω, ⟪y ω, a ω⟫ ∂P) ∧
    2 * ∫ ω, ⟪y ω, a ω⟫ ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P
      ≤ (1 + 12 * L ^ 2 + 3 * c ^ 2)
          * (∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P)
        + 3 * ∫ ω, ‖u₃ ω‖ ^ 2 ∂P := by
  have hae : a = fun ω => -(u₁ ω + u₂ ω + u₃ ω) := funext ha
  have hamem : MemLp a 2 P := by rw [hae]; exact ((hu₁.add hu₂).add hu₃).neg
  have h2 := integral_sq_add3_le hu₁ hu₂ hu₃
  have hna : ∫ ω, ‖a ω‖ ^ 2 ∂P = ∫ ω, ‖u₁ ω + u₂ ω + u₃ ω‖ ^ 2 ∂P := by
    rw [hae]; simp only [norm_neg]
  rw [← hna] at h2
  have hx0 : 0 ≤ ∫ ω, ‖x ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hy0 : 0 ≤ ∫ ω, ‖y ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hz0 : 0 ≤ ∫ ω, ‖z ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hr0 : 0 ≤ ∫ ω, ‖u₃ ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hA0 : 0 ≤ ∫ ω, ‖a ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  set k : ℝ := 24 * L ^ 2 + 1 with hk
  have hk1 : 1 ≤ k := by nlinarith [sq_nonneg L]
  have hk0 : 0 < k := by linarith
  refine ⟨?_, ?_⟩
  · have h1 := neg_le_two_integral_inner hy hamem hk0
    -- `k⁻¹ 𝔼|a|² ≤ (x + y + z) / 2 + 3 c² x + 3 r`
    have h3 : k⁻¹ * ∫ ω, ‖a ω‖ ^ 2 ∂P
        ≤ (∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P) / 2
          + 3 * c ^ 2 * ∫ ω, ‖x ω‖ ^ 2 ∂P + 3 * ∫ ω, ‖u₃ ω‖ ^ 2 ∂P := by
      rw [inv_mul_le_iff₀ hk0]
      have hS : 0 ≤ ∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P := by positivity
      have e1 : 12 * L ^ 2 * (∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P)
          ≤ k * ((∫ ω, ‖x ω‖ ^ 2 ∂P + ∫ ω, ‖y ω‖ ^ 2 ∂P + ∫ ω, ‖z ω‖ ^ 2 ∂P) / 2) := by
        rw [hk]; nlinarith
      have e2 : 3 * c ^ 2 * ∫ ω, ‖x ω‖ ^ 2 ∂P ≤ k * (3 * c ^ 2 * ∫ ω, ‖x ω‖ ^ 2 ∂P) :=
        le_mul_of_one_le_left (by positivity) hk1
      have e3 : 3 * ∫ ω, ‖u₃ ω‖ ^ 2 ∂P ≤ k * (3 * ∫ ω, ‖u₃ ω‖ ^ 2 ∂P) :=
        le_mul_of_one_le_left (by positivity) hk1
      nlinarith
    rw [hk] at h1 h3
    linarith
  · have h1 := two_integral_inner_le hy hamem one_pos
    simp only [one_mul, inv_one] at h1
    nlinarith [mul_nonneg (sq_nonneg c) hy0, mul_nonneg (sq_nonneg c) hz0,
      mul_nonneg (sq_nonneg L) hx0]


/-- **The monotonicity rate at one time.** For the drift `a`, the driver part `b` and the
integrand `H` of the interpolated system, written with the differences `Δb, Δσ, Δf` of the
coefficients and `dφ, dψ, dγ` of the sources, the inequality of (H.1)(1) for `(Δb, Δσ, Δf)`, the
reference identities and Young's inequality with `ε > 0` give
`𝔼(⟪G a, δy⟫ + ⟪G δx, b⟫) + 𝔼⟪G H, δz⟫ ≤ -β₁ (𝔼|G^* δy|² + 𝔼|G^* δz|²) - β₂ 𝔼|G δx|²
  + ε/2 (𝔼|G^* δy|² + 𝔼|G^* δz|² + 𝔼|G δx|²) + (𝔼|dφ|² + 𝔼|dψ|² + 𝔼|dγ|²) / (2ε)`. -/
lemma pt_mono {β₁ β₂ lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    (G' : Vec n →L[ℝ] Vec m) (Gt : Vec m →L[ℝ] Vec n) (Gm : Mat n d →L[ℝ] Mat m d)
    (Gz : Mat m d →L[ℝ] Mat n d) (hadj₁ : ∀ u v, ⟪G' u, v⟫ = ⟪u, Gt v⟫)
    (hadj₂ : ∀ u v, ⟪Gm u, v⟫ = ⟪u, Gz v⟫)
    {x Δb dφ a : Ω → Vec n} {y Δf dγ b : Ω → Vec m} {z : Ω → Mat m d}
    {Δσ dψ H : Ω → Mat n d} (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hz : MemLp z 2 P)
    (hΔb : MemLp Δb 2 P) (hΔσ : MemLp Δσ 2 P) (hΔf : MemLp Δf 2 P) (hdφ : MemLp dφ 2 P)
    (hdψ : MemLp dψ 2 P) (hdγ : MemLp dγ 2 P)
    (ha : ∀ ω, a ω = (1 - lam) • β₁ • -Gt (y ω) + lam • Δb ω + dφ ω)
    (hb : ∀ ω, b ω = -((1 - lam) • β₂ • G' (x ω) + lam • Δf ω + dγ ω))
    (hH : ∀ ω, H ω = (1 - lam) • β₁ • -Gz (z ω) + lam • Δσ ω + dψ ω)
    (hcoeff : (∫ ω, ⟪Δb ω, Gt (y ω)⟫ ∂P) + (∫ ω, ⟪Δσ ω, Gz (z ω)⟫ ∂P)
        + (∫ ω, ⟪-Δf ω, G' (x ω)⟫ ∂P)
      ≤ -β₁ * ((∫ ω, ‖Gt (y ω)‖ ^ 2 ∂P) + ∫ ω, ‖Gz (z ω)‖ ^ 2 ∂P)
        - β₂ * ∫ ω, ‖G' (x ω)‖ ^ 2 ∂P) :
    ∫ ω, (⟪G' (a ω), y ω⟫ + ⟪G' (x ω), b ω⟫) ∂P + ∫ ω, ⟪Gm (H ω), z ω⟫ ∂P
      ≤ -β₁ * ((∫ ω, ‖Gt (y ω)‖ ^ 2 ∂P) + ∫ ω, ‖Gz (z ω)‖ ^ 2 ∂P)
        - β₂ * ∫ ω, ‖G' (x ω)‖ ^ 2 ∂P
        + ε / 2 * ((∫ ω, ‖Gt (y ω)‖ ^ 2 ∂P) + (∫ ω, ‖Gz (z ω)‖ ^ 2 ∂P)
          + ∫ ω, ‖G' (x ω)‖ ^ 2 ∂P)
        + ((∫ ω, ‖dφ ω‖ ^ 2 ∂P) + (∫ ω, ‖dψ ω‖ ^ 2 ∂P) + ∫ ω, ‖dγ ω‖ ^ 2 ∂P) / (2 * ε) := by
  have hGy : MemLp (fun ω => Gt (y ω)) 2 P := Gt.comp_memLp' hy
  have hGz : MemLp (fun ω => Gz (z ω)) 2 P := Gz.comp_memLp' hz
  have hGx : MemLp (fun ω => G' (x ω)) 2 P := G'.comp_memLp' hx
  have inn := fun {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {u v : Ω → E'}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) =>
    LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp hu hv
  have j1 := inn hΔb hGy
  have j2 := inn hΔσ hGz
  have j3 := inn hΔf.neg hGx
  have j4 := inn hdφ hGy
  have j5 := inn hdψ hGz
  have j6 := inn hGx hdγ.neg
  have k1 := integrable_sq hGy
  have k2 := integrable_sq hGz
  have k3 := integrable_sq hGx
  set I1 : Ω → ℝ := fun ω => ⟪Δb ω, Gt (y ω)⟫ + ⟪Δσ ω, Gz (z ω)⟫ + ⟪-Δf ω, G' (x ω)⟫ with hI1
  set I2 : Ω → ℝ := fun ω => β₁ * (‖Gt (y ω)‖ ^ 2 + ‖Gz (z ω)‖ ^ 2) + β₂ * ‖G' (x ω)‖ ^ 2
    with hI2
  set I3 : Ω → ℝ := fun ω => ⟪dφ ω, Gt (y ω)⟫ + ⟪dψ ω, Gz (z ω)⟫ + ⟪G' (x ω), -dγ ω⟫ with hI3
  have iI1 : Integrable I1 P := (j1.add j2).add j3
  have iI2 : Integrable I2 P := ((k1.add k2).const_mul β₁).add (k3.const_mul β₂)
  have iI3 : Integrable I3 P := (j4.add j5).add j6
  have key : ∀ ω, ⟪G' (a ω), y ω⟫ + ⟪G' (x ω), b ω⟫ + ⟪Gm (H ω), z ω⟫
      = lam * I1 ω - (1 - lam) * I2 ω + I3 ω := by
    intro ω
    rw [hadj₁ (a ω), hadj₂, ha, hb, hH]
    simp only [hI1, hI2, hI3, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (Δf ω) (G' (x ω))]
    ring
  have hL : ∫ ω, (⟪G' (a ω), y ω⟫ + ⟪G' (x ω), b ω⟫) ∂P + ∫ ω, ⟪Gm (H ω), z ω⟫ ∂P
      = lam * ∫ ω, I1 ω ∂P - (1 - lam) * ∫ ω, I2 ω ∂P + ∫ ω, I3 ω ∂P := by
    have i1 : Integrable (fun ω => ⟪G' (a ω), y ω⟫ + ⟪G' (x ω), b ω⟫) P := by
      have e : (fun ω => ⟪G' (a ω), y ω⟫ + ⟪G' (x ω), b ω⟫)
          = fun ω => lam * I1 ω - (1 - lam) * I2 ω + I3 ω - ⟪Gm (H ω), z ω⟫ := by
        funext ω; rw [← key ω]; ring
      have hH' : MemLp H 2 P := by
        have e' : H = fun ω => (1 - lam) • β₁ • -Gz (z ω) + lam • Δσ ω + dψ ω := funext hH
        rw [e']
        exact ((hGz.neg.const_smul β₁).const_smul (1 - lam) |>.add (hΔσ.const_smul lam)).add hdψ
      rw [e]
      exact (((iI1.const_mul lam).sub (iI2.const_mul _)).add iI3).sub
        (inn (Gm.comp_memLp' hH') hz)
    have i2 : Integrable (fun ω => ⟪Gm (H ω), z ω⟫) P := by
      have hH' : MemLp H 2 P := by
        have e' : H = fun ω => (1 - lam) • β₁ • -Gz (z ω) + lam • Δσ ω + dψ ω := funext hH
        rw [e']
        exact ((hGz.neg.const_smul β₁).const_smul (1 - lam) |>.add (hΔσ.const_smul lam)).add hdψ
      exact inn (Gm.comp_memLp' hH') hz
    calc ∫ ω, (⟪G' (a ω), y ω⟫ + ⟪G' (x ω), b ω⟫) ∂P + ∫ ω, ⟪Gm (H ω), z ω⟫ ∂P
        = ∫ ω, (lam * I1 ω - (1 - lam) * I2 ω + I3 ω) ∂P := by
          rw [← integral_add i1 i2]
          exact integral_congr_ae (Eventually.of_forall fun ω => key ω)
      _ = lam * ∫ ω, I1 ω ∂P - (1 - lam) * ∫ ω, I2 ω ∂P + ∫ ω, I3 ω ∂P := by
          rw [integral_add (f := fun ω => lam * I1 ω - (1 - lam) * I2 ω)
            ((iI1.const_mul _).sub (iI2.const_mul _)) iI3,
            integral_sub (iI1.const_mul _) (iI2.const_mul _), integral_const_mul,
            integral_const_mul]
  have hI1v : ∫ ω, I1 ω ∂P = (∫ ω, ⟪Δb ω, Gt (y ω)⟫ ∂P) + (∫ ω, ⟪Δσ ω, Gz (z ω)⟫ ∂P)
      + (∫ ω, ⟪-Δf ω, G' (x ω)⟫ ∂P) := by
    exact integral_add3 j1 j2 j3
  have hI2v : ∫ ω, I2 ω ∂P = β₁ * ((∫ ω, ‖Gt (y ω)‖ ^ 2 ∂P) + ∫ ω, ‖Gz (z ω)‖ ^ 2 ∂P)
      + β₂ * ∫ ω, ‖G' (x ω)‖ ^ 2 ∂P := by
    rw [hI2, integral_add (f := fun ω => β₁ * (‖Gt (y ω)‖ ^ 2 + ‖Gz (z ω)‖ ^ 2))
      ((k1.add k2).const_mul β₁) (k3.const_mul β₂), integral_const_mul,
      integral_const_mul, integral_add k1 k2]
  have hI3v : ∫ ω, I3 ω ∂P = (∫ ω, ⟪dφ ω, Gt (y ω)⟫ ∂P) + (∫ ω, ⟪dψ ω, Gz (z ω)⟫ ∂P)
      + ∫ ω, ⟪G' (x ω), -dγ ω⟫ ∂P := by
    exact integral_add3 j4 j5 j6
  have y1 := two_integral_inner_le hdφ hGy (inv_pos.2 hε)
  have y2 := two_integral_inner_le hdψ hGz (inv_pos.2 hε)
  have y3 := two_integral_inner_le hGx hdγ.neg hε
  simp only [inv_inv, Pi.neg_apply, norm_neg] at y1 y2 y3
  have hlam0 := hlam.1
  have hlam1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  have hc := mul_le_mul_of_nonneg_left hcoeff hlam0
  rw [hL, hI1v, hI2v, hI3v]
  have e : ((∫ ω, ‖dφ ω‖ ^ 2 ∂P) + (∫ ω, ‖dψ ω‖ ^ 2 ∂P) + ∫ ω, ‖dγ ω‖ ^ 2 ∂P) / (2 * ε)
      = ε⁻¹ * ((∫ ω, ‖dφ ω‖ ^ 2 ∂P) + (∫ ω, ‖dψ ω‖ ^ 2 ∂P) + ∫ ω, ‖dγ ω‖ ^ 2 ∂P) / 2 := by
    field_simp
  rw [e]
  nlinarith

end Pointwise

section TwoGenerators

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen gen' : Generator Ω n m d}
  {ξ₀ ξ₀' : Ω → Vec n} {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m}
  {Z Z' : ℝ → Ω → Mat m d}

/-- **The difference of the forward components of two solutions for two generators is an Itô
process.** As `isL2ItoProcessOn_sub_forward`, with the generators `gen`, `gen'` of the two
solutions, and the drift `a` given as the difference of their drifts along the solutions. -/
theorem isL2ItoProcessOn_sub_forward₂ (hT : 0 < T)
    (h : PaperSolutionAE S ξ₀ gen X Y Z) (h' : PaperSolutionAE S ξ₀' gen' X' Y' Z')
    (hξ : MemL2At P (S.filtration 0) ξ₀) (hξ' : MemL2At P (S.filtration 0) ξ₀')
    {D D' : ℝ → Ω → Mat n d} (hD : InM2 P S.filtration T D) (hD' : InM2 P S.filtration T D')
    {J J' : ℝ → Ω → Vec n}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W D t (J t))
    (hJ' : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W D' t (J' t))
    (hXJ : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ₀ ω
      + (∫ s in Set.Icc 0 t, alongSol P gen.b X Y Z s ω) + J t ω)
    (hXJ' : ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] fun ω => ξ₀' ω
      + (∫ s in Set.Icc 0 t, alongSol P gen'.b X' Y' Z' s ω) + J' t ω)
    {a : ℝ → Ω → Vec n}
    (ha : ∀ s ω, a s ω = alongSol P gen.b X Y Z s ω - alongSol P gen'.b X' Y' Z' s ω)
    (hb : MemLp (fun p : Ω × ℝ => a p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hba : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      AEStronglyMeasurable[S.filtration s] (a s) P) :
    LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn S.filtration P T
      (fun t ω => X t ω - X' t ω) (fun ω => ξ₀ ω - ξ₀' ω) a (fun t ω => J t ω - J' t ω) where
  initial_aestronglyMeasurable := (hξ.1.sub hξ'.1).aestronglyMeasurable
  initial_memLp := hξ.2.sub hξ'.2
  drift_memLp := hb
  drift_adapted := hba
  martingale := S.hasOrthogonalIncrementsOn_sub hT hD hD' hJ hJ'
  decomposition t ht0 htT := by
    filter_upwards [hXJ t ⟨ht0, htT⟩, hXJ' t ⟨ht0, htT⟩, h.b_integrable, h'.b_integrable]
      with ω h1 h2 h3 h4
    have e : ∫ s in Set.Icc (0 : ℝ) t, a s ω
        = (∫ s in Set.Icc (0 : ℝ) t, alongSol P gen.b X Y Z s ω)
          - ∫ s in Set.Icc (0 : ℝ) t, alongSol P gen'.b X' Y' Z' s ω := by
      simp_rw [ha]
      exact integral_sub (h3.mono_set (Set.Icc_subset_Icc le_rfl htT))
        (h4.mono_set (Set.Icc_subset_Icc le_rfl htT))
    rw [h1, h2, e]
    abel

/-- **The difference of the backward components of two solutions for two generators is an Itô
process.** As `isL2ItoProcessOn_sub_backward`, with the generators `gen`, `gen'` of the two
solutions, and the drift `a` given as minus the difference of their drivers. -/
theorem isL2ItoProcessOn_sub_backward₂ (hT : 0 < T)
    (h : PaperSolutionAE S ξ₀ gen X Y Z) (h' : PaperSolutionAE S ξ₀' gen' X' Y' Z')
    {J J' : ℝ → Ω → Vec m}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z t (J t))
    (hJ' : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z' t (J' t))
    (hYJ : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => Y 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen.f X Y Z s ω) + J t ω)
    (hYJ' : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] fun ω => Y' 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen'.f X' Y' Z' s ω) + J' t ω)
    (hY0 : MemLp (fun ω => Y 0 ω - Y' 0 ω) 2 P) {a : ℝ → Ω → Vec m}
    (ha : ∀ s ω, a s ω = -(alongSol P gen.f X Y Z s ω - alongSol P gen'.f X' Y' Z' s ω))
    (hf : MemLp (fun p : Ω × ℝ => a p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hfa : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      AEStronglyMeasurable[S.filtration s] (a s) P) :
    LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn S.filtration P T
      (fun t ω => Y t ω - Y' t ω) (fun ω => Y 0 ω - Y' 0 ω) a
      (fun t ω => J t ω - J' t ω) where
  initial_aestronglyMeasurable :=
    ((h.Y_mem.adapted 0 ⟨le_rfl, hT.le⟩).sub
      (h'.Y_mem.adapted 0 ⟨le_rfl, hT.le⟩)).aestronglyMeasurable
  initial_memLp := hY0
  drift_memLp := hf
  drift_adapted := hfa
  martingale := S.hasOrthogonalIncrementsOn_sub hT h.Z_mem h'.Z_mem hJ hJ'
  decomposition t ht0 htT := by
    filter_upwards [hYJ t ⟨ht0, htT⟩, hYJ' t ⟨ht0, htT⟩, h.f_integrable, h'.f_integrable]
      with ω h1 h2 h3 h4
    have e : ∫ s in Set.Icc (0 : ℝ) t, a s ω
        = -((∫ s in Set.Icc (0 : ℝ) t, alongSol P gen.f X Y Z s ω)
          - ∫ s in Set.Icc (0 : ℝ) t, alongSol P gen'.f X' Y' Z' s ω) := by
      simp_rw [ha]
      rw [integral_neg]
      congr 1
      exact integral_sub (h3.mono_set (Set.Icc_subset_Icc le_rfl htT))
        (h4.mono_set (Set.Icc_subset_Icc le_rfl htT))
    rw [h1, h2, e]
    abel

/-- The initial value of the difference of the backward components is square integrable when the
difference of the terminal values and the difference of the drivers are (two generators). -/
theorem memLp_sub_initial_backward₂ (hT : 0 < T)
    (h : PaperSolutionAE S ξ₀ gen X Y Z) (h' : PaperSolutionAE S ξ₀' gen' X' Y' Z')
    {J J' : ℝ → Ω → Vec m}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z t (J t))
    (hJ' : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z' t (J' t))
    (hYJ : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => Y 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen.f X Y Z s ω) + J t ω)
    (hYJ' : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] fun ω => Y' 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen'.f X' Y' Z' s ω) + J' t ω)
    (hYT : MemLp (fun ω => Y T ω - Y' T ω) 2 P)
    (hf : MemLp (fun p : Ω × ℝ => alongSol P gen.f X Y Z p.2 p.1
      - alongSol P gen'.f X' Y' Z' p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))) :
    MemLp (fun ω => Y 0 ω - Y' 0 ω) 2 P := by
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hF := memLp_setIntegral_of_memLp_prod (k := m)
    (f := fun s ω => alongSol P gen.f X Y Z s ω - alongSol P gen'.f X' Y' Z' s ω) hT.le hf
  have hJT := S.memLp_of_isMatItoIntegralAt hT h.Z_mem hTI (hJ T hTI)
  have hJT' := S.memLp_of_isMatItoIntegralAt hT h'.Z_mem hTI (hJ' T hTI)
  refine ((hYT.add hF).sub (hJT.sub hJT')).ae_eq ?_
  filter_upwards [hYJ T hTI, hYJ' T hTI, h.f_integrable, h'.f_integrable]
    with ω h1 h2 h5 h6
  simp only [alongSol, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
  rw [integral_sub h5 h6, h1, h2]
  abel

end TwoGenerators

section Interp

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
  {β₁ β₂ lam : ℝ} {src src' : ContSources Ω n m d}
  {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

/-- The difference of the drifts of the interpolated system along two triples. -/
lemma interp_b_sub (s : ℝ) (ω : Ω) :
    alongSol P (gen.interp G β₁ β₂ lam src).b X Y Z s ω
        - alongSol P (gen.interp G β₁ β₂ lam src').b X' Y' Z' s ω
      = (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)
        + lam • (alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω)
        + (src.φ s ω - src'.φ s ω) := by
  simp only [alongSol, Generator.interp, tripleProcess, Triple.y_mk, map_sub]
  module

/-- The difference of the diffusions of the interpolated system along two triples. -/
lemma interp_σ_sub (s : ℝ) (ω : Ω) :
    alongSol P (gen.interp G β₁ β₂ lam src).σ X Y Z s ω
        - alongSol P (gen.interp G β₁ β₂ lam src').σ X' Y' Z' s ω
      = (1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z s ω - Z' s ω)
        + lam • (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
        + (src.ψ s ω - src'.ψ s ω) := by
  simp only [alongSol, Generator.interp, tripleProcess, Triple.z_mk, map_sub,
    Mat.leftMulL_apply]
  module

/-- The difference of the drivers of the interpolated system along two triples. -/
lemma interp_f_sub (s : ℝ) (ω : Ω) :
    -(alongSol P (gen.interp G β₁ β₂ lam src).f X Y Z s ω
        - alongSol P (gen.interp G β₁ β₂ lam src').f X' Y' Z' s ω)
      = -((1 - lam) • β₂ • Matrix.toEuclideanLin G (X s ω - X' s ω)
        + lam • (alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)
        + (src.γ s ω - src'.γ s ω)) := by
  simp only [alongSol, Generator.interp, tripleProcess, Triple.x_mk, map_sub]
  module

/-- The difference of the terminal functions of the interpolated system. -/
lemma interp_g_sub (U U' : Ω → Vec n) (ω : Ω) :
    (gen.interp G β₁ β₂ lam src).g ω (U ω) (law P U)
        - (gen.interp G β₁ β₂ lam src').g ω (U' ω) (law P U')
      = (1 - lam) • Matrix.toEuclideanLin G (U ω - U' ω)
        + lam • (gen.g ω (U ω) (law P U) - gen.g ω (U' ω) (law P U'))
        + (src.η ω - src'.η ω) := by
  simp only [Generator.interp, map_sub]
  module

end Interp

section Processes

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {ξ₀ ξ₀' : Ω → Vec n} {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m}
  {Z Z' : ℝ → Ω → Mat m d}

/-- A coefficient with an `ℳ²` value at the origin, Lipschitz and jointly measurable, is square
integrable for `P ⊗ dt` on `[0, T]` along an `ℳ²` triple. -/
lemma memLp_prod_alongSol {𝓕 : Filtration ℝ m0} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} {L : ℝ}
    (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (h0 : InM2 P 𝓕 T fun t ω => φ ω t 0 (Measure.dirac 0))
    (hm : AEStronglyMeasurable (fun p : Ω × ℝ => alongSol P φ X Y Z p.2 p.1)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) :
    MemLp (fun p : Ω × ℝ => alongSol P φ X Y Z p.2 p.1) 2
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  refine memLp_of_meanSq_lt_top hm ?_
  unfold meanSq
  rw [lintegral_prod _ (hm.enorm.pow_const 2)]
  exact lintegral_alongSol_sq_lt_top hlip h0 hX hY hZ

/-- The identity matrix acts as the identity on matrices. -/
lemma leftMul_one_apply {k l : ℕ} (z : Mat k l) :
    Mat.leftMul (1 : Matrix (Fin k) (Fin k) ℝ) z = z := Mat.leftMul_one z

set_option maxHeartbeats 1000000 in
-- the proof elaborates many integral identities over long expressions
/-- **The two differences of two solutions of the interpolated system are Itô processes.** For
two solutions of the interpolated system at one `λ`, with initial values `ξ₀, ξ₀'` and admissible
sources `src, src'`, under the hypotheses of `cont_stability`: `δX = X - X'` is an Itô process on
`[0, T]` with initial value `ξ₀ - ξ₀'`, drift
`a = (1 - λ) β₁ (-G^* δY) + λ (b(Θ) - b(Θ')) + (φ - φ')` and martingale part `M`; `δY` is an Itô
process with initial value `δY_0` and drift `-((1 - λ) β₂ G δX + λ (f(Θ) - f(Θ')) + (γ - γ'))` and
martingale part `N`; `M` and `N` satisfy the isometries with the integrands
`H = (1 - λ) β₁ (-G^* δZ) + λ (σ(Θ) - σ(Θ')) + (ψ - ψ')` and `δZ`, and `G M`, `N` the polarised
isometry with `G H` and `δZ`; `X_T, X'_T ∈ L²`, and
`δY_T = (1 - λ) G δX_T + λ (g(X_T) - g(X'_T)) + (η - η')` almost surely. -/
theorem interp_processes (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (hξ' : MemL2At P (S.filtration 0) ξ₀') (hAd : gen.IsAdapted S.filtration T)
    (hσm : gen.SigmaMeasurableW2 T) (hbm : gen.DriftMeasurableW2 T)
    (hfm : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)))
    {src src' : ContSources Ω n m d} (hsrc : src.Admissible P S.filtration T)
    (hsrc' : src'.Admissible P S.filtration T)
    (h : PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z)
    (h' : PaperSolutionLambda S G β₁ β₂ lam ξ₀' gen src' X' Y' Z') :
    ∃ (M : ℝ → Ω → Vec n) (N : ℝ → Ω → Vec m),
      LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn S.filtration P T
        (fun t ω => X t ω - X' t ω) (fun ω => ξ₀ ω - ξ₀' ω)
        (fun s ω => (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)
          + lam • (alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω)
          + (src.φ s ω - src'.φ s ω)) M ∧
      LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn S.filtration P T
        (fun t ω => Y t ω - Y' t ω) (fun ω => Y 0 ω - Y' 0 ω)
        (fun s ω => -((1 - lam) • β₂ • Matrix.toEuclideanLin G (X s ω - X' s ω)
          + lam • (alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)
          + (src.γ s ω - src'.γ s ω))) N ∧
      LevyStochCalc.Ito.FiniteHorizon.HasPolarisedIsometryOn P T M M
        (fun s ω => (1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z s ω - Z' s ω)
          + lam • (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
          + (src.ψ s ω - src'.ψ s ω))
        (fun s ω => (1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z s ω - Z' s ω)
          + lam • (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
          + (src.ψ s ω - src'.ψ s ω)) ∧
      LevyStochCalc.Ito.FiniteHorizon.HasPolarisedIsometryOn P T N N
        (fun s ω => Z s ω - Z' s ω) (fun s ω => Z s ω - Z' s ω) ∧
      LevyStochCalc.Ito.FiniteHorizon.HasPolarisedIsometryOn P T
        (fun t ω => Matrix.toEuclideanLin G (M t ω)) N
        (fun s ω => Mat.leftMulL G ((1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z s ω - Z' s ω)
          + lam • (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
          + (src.ψ s ω - src'.ψ s ω)))
        (fun s ω => Z s ω - Z' s ω) ∧
      MemLp (X T) 2 P ∧ MemLp (X' T) 2 P ∧
      (fun ω => Y T ω - Y' T ω) =ᵐ[P] fun ω =>
        (1 - lam) • Matrix.toEuclideanLin G (X T ω - X' T ω)
          + lam • (gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)))
          + (src.η ω - src'.η ω) := by
  have h₀ : PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ lam src) X Y Z := h
  have h₀' : PaperSolutionAE S ξ₀' (gen.interp G β₁ β₂ lam src') X' Y' Z' := h'
  have hL := hH.lipschitz.nonneg
  have hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).1
  have hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.1
  have hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.2
  have hlg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hH.lipschitz.ae.mono fun ω hω => hω.2
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hξ := hH.integrable.init
  set μ := P.prod (volume.restrict (Set.Icc (0 : ℝ) T)) with hμ
  set Gt' : Vec m →L[ℝ] Vec n := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose) with hGt'
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  -- the coefficients along the solutions
  have hbA := aestronglyMeasurable_alongSol (φ := gen.b) hbm h₀.X_mem h₀.Y_mem h₀.Z_mem
  have hbB := aestronglyMeasurable_alongSol (φ := gen.b) hbm h₀'.X_mem h₀'.Y_mem h₀'.Z_mem
  have hσA := aestronglyMeasurable_alongSol (φ := gen.σ) hσm h₀.X_mem h₀.Y_mem h₀.Z_mem
  have hσB := aestronglyMeasurable_alongSol (φ := gen.σ) hσm h₀'.X_mem h₀'.Y_mem h₀'.Z_mem
  have hfA := aestronglyMeasurable_alongSol (φ := gen.f) hfm h₀.X_mem h₀.Y_mem h₀.Z_mem
  have hfB := aestronglyMeasurable_alongSol (φ := gen.f) hfm h₀'.X_mem h₀'.Y_mem h₀'.Z_mem
  have hδb := memLp_prod_alongSol_sub hlb h₀.X_mem h₀.Y_mem h₀.Z_mem h₀'.X_mem h₀'.Y_mem
    h₀'.Z_mem (hbA.sub hbB)
  have hδf := memLp_prod_alongSol_sub hlf h₀.X_mem h₀.Y_mem h₀.Z_mem h₀'.X_mem h₀'.Y_mem
    h₀'.Z_mem (hfA.sub hfB)
  have hδba := ae_stronglyMeasurable_alongSol_sub hAd.b h₀.X_mem h₀.Y_mem h₀.Z_mem h₀'.X_mem
    h₀'.Y_mem h₀'.Z_mem
  have hδfa := ae_stronglyMeasurable_alongSol_sub hAd.f h₀.X_mem h₀.Y_mem h₀.Z_mem h₀'.X_mem
    h₀'.Y_mem h₀'.Z_mem
  have hδY := h₀.Y_mem.memLp_prod.sub h₀'.Y_mem.memLp_prod
  have hδX := h₀.X_mem.memLp_prod.sub h₀'.X_mem.memLp_prod
  have hδZ := h₀.Z_mem.memLp_prod.sub h₀'.Z_mem.memLp_prod
  -- the forward difference
  obtain ⟨D, hD, hDσ, J, hJ, hXJ⟩ := h₀.exists_forward
  obtain ⟨D', hD', hDσ', J', hJ', hXJ'⟩ := h₀'.exists_forward
  have haX : MemLp (fun p : Ω × ℝ =>
      (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y p.2 p.1 - Y' p.2 p.1)
        + lam • (alongSol P gen.b X Y Z p.2 p.1 - alongSol P gen.b X' Y' Z' p.2 p.1)
        + (src.φ p.2 p.1 - src'.φ p.2 p.1)) 2 μ :=
    ((((Gt'.comp_memLp' hδY).neg.const_smul β₁).const_smul (1 - lam)).add
      (hδb.const_smul lam)).add (hsrc.φ.memLp_prod.sub hsrc'.φ.memLp_prod)
  have haXa : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), AEStronglyMeasurable[S.filtration s]
      (fun ω => (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)
        + lam • (alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω)
        + (src.φ s ω - src'.φ s ω)) P := by
    filter_upwards [hδba, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have hy := ((h₀.Y_mem.adapted s hsI).sub (h₀'.Y_mem.adapted s hsI)).aestronglyMeasurable
      (μ := P)
    have hφ := ((hsrc.φ.adapted s hsI).sub (hsrc'.φ.adapted s hsI)).aestronglyMeasurable (μ := P)
    exact (((Gt'.continuous.comp_aestronglyMeasurable hy).neg.const_smul β₁).const_smul
      (1 - lam)).add (hs.aestronglyMeasurable.const_smul lam) |>.add hφ
  have hXp := isL2ItoProcessOn_sub_forward₂ hT h₀ h₀' hξ hξ' hD hD' hJ hJ' hXJ hXJ'
    (fun s ω => (interp_b_sub s ω).symm) haX haXa
  -- the terminal values of the forward components
  have hbL : ∀ {X₁ : ℝ → Ω → Vec n} {Y₁ : ℝ → Ω → Vec m} {Z₁ : ℝ → Ω → Mat m d}
      {s₁ : ContSources Ω n m d}, s₁.Admissible P S.filtration T →
      InM2 P S.filtration T X₁ → InM2 P S.filtration T Y₁ → InM2 P S.filtration T Z₁ →
      MemLp (fun p : Ω × ℝ => alongSol P (gen.interp G β₁ β₂ lam s₁).b X₁ Y₁ Z₁ p.2 p.1) 2 μ := by
    intro X₁ Y₁ Z₁ s₁ hs₁ hX₁ hY₁ hZ₁
    have hA := aestronglyMeasurable_alongSol (φ := gen.b) hbm hX₁ hY₁ hZ₁
    have h1 := memLp_prod_alongSol hlb hb0 hA hX₁ hY₁ hZ₁
    exact ((((Gt'.comp_memLp' hY₁.memLp_prod).neg.const_smul β₁).const_smul (1 - lam)).add
      (h1.const_smul lam)).add hs₁.φ.memLp_prod
  have hXTm : ∀ {ξ : Ω → Vec n} {X₁ : ℝ → Ω → Vec n} {Y₁ : ℝ → Ω → Vec m}
      {Z₁ : ℝ → Ω → Mat m d} {s₁ : ContSources Ω n m d}, s₁.Admissible P S.filtration T →
      MemL2At P (S.filtration 0) ξ →
      PaperSolutionAE S ξ (gen.interp G β₁ β₂ lam s₁) X₁ Y₁ Z₁ → MemLp (X₁ T) 2 P := by
    intro ξ X₁ Y₁ Z₁ s₁ hs₁ hξ₁ h₁
    obtain ⟨D₁, hD₁, -, J₁, hJ₁, hXJ₁⟩ := h₁.exists_forward
    have hI := memLp_setIntegral_of_memLp_prod (k := n) hT.le
      (hbL hs₁ h₁.X_mem h₁.Y_mem h₁.Z_mem)
    have hJT := S.memLp_of_isMatItoIntegralAt hT hD₁ hTI (hJ₁ T hTI)
    exact ((hξ₁.2.add hI).add hJT).ae_eq (hXJ₁ T hTI).symm
  have hXT := hXTm hsrc hξ h₀
  have hXT' := hXTm hsrc' hξ' h₀'
  -- the backward difference
  obtain ⟨K, hK, hYK, hYT⟩ := h₀.exists_backward hT
  obtain ⟨K', hK', hYK', hYT'⟩ := h₀'.exists_backward hT
  have hYTδ : (fun ω => Y T ω - Y' T ω) =ᵐ[P] fun ω =>
      (1 - lam) • Matrix.toEuclideanLin G (X T ω - X' T ω)
        + lam • (gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)))
        + (src.η ω - src'.η ω) := by
    filter_upwards [hYT, hYT'] with ω h1 h2
    rw [h1, h2]
    exact interp_g_sub (X T) (X' T) ω
  have hg := memLp_g_sub hL hlg hH.measurable.g hXT hXT'
  have hYTm : MemLp (fun ω => Y T ω - Y' T ω) 2 P :=
    ((((G'.comp_memLp' (hXT.sub hXT')).const_smul (1 - lam)).add (hg.const_smul lam)).add
      (hsrc.η.2.sub hsrc'.η.2)).ae_eq hYTδ.symm
  have haY : MemLp (fun p : Ω × ℝ =>
      -((1 - lam) • β₂ • Matrix.toEuclideanLin G (X p.2 p.1 - X' p.2 p.1)
        + lam • (alongSol P gen.f X Y Z p.2 p.1 - alongSol P gen.f X' Y' Z' p.2 p.1)
        + (src.γ p.2 p.1 - src'.γ p.2 p.1))) 2 μ :=
    (((((G'.comp_memLp' hδX).const_smul β₂).const_smul (1 - lam)).add
      (hδf.const_smul lam)).add (hsrc.γ.memLp_prod.sub hsrc'.γ.memLp_prod)).neg
  have haYa : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), AEStronglyMeasurable[S.filtration s]
      (fun ω => -((1 - lam) • β₂ • Matrix.toEuclideanLin G (X s ω - X' s ω)
        + lam • (alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)
        + (src.γ s ω - src'.γ s ω))) P := by
    filter_upwards [hδfa, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have hx := ((h₀.X_mem.adapted s hsI).sub (h₀'.X_mem.adapted s hsI)).aestronglyMeasurable
      (μ := P)
    have hγ := ((hsrc.γ.adapted s hsI).sub (hsrc'.γ.adapted s hsI)).aestronglyMeasurable
      (μ := P)
    exact ((((G'.continuous.comp_aestronglyMeasurable hx).const_smul β₂).const_smul
      (1 - lam)).add (hs.aestronglyMeasurable.const_smul lam) |>.add hγ).neg
  have hfL : MemLp (fun p : Ω × ℝ => alongSol P (gen.interp G β₁ β₂ lam src).f X Y Z p.2 p.1
      - alongSol P (gen.interp G β₁ β₂ lam src').f X' Y' Z' p.2 p.1) 2 μ := by
    refine haY.neg.ae_eq (Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]
    rw [← interp_f_sub p.2 p.1, neg_neg]
  have hY0 := memLp_sub_initial_backward₂ hT h₀ h₀' hK hK' hYK hYK' hYTm hfL
  have hYp := isL2ItoProcessOn_sub_backward₂ hT h₀ h₀' hK hK' hYK hYK' hY0
    (fun s ω => (interp_f_sub s ω).symm) haY haYa
  -- the isometries
  have hσL : ∀ {X₁ : ℝ → Ω → Vec n} {Y₁ : ℝ → Ω → Vec m} {Z₁ : ℝ → Ω → Mat m d}
      {s₁ : ContSources Ω n m d}, s₁.Admissible P S.filtration T →
      InM2 P S.filtration T X₁ → InM2 P S.filtration T Y₁ → InM2 P S.filtration T Z₁ →
      AEStronglyMeasurable
        (fun p : Ω × ℝ => alongSol P (gen.interp G β₁ β₂ lam s₁).σ X₁ Y₁ Z₁ p.2 p.1) μ := by
    intro X₁ Y₁ Z₁ s₁ hs₁ hX₁ hY₁ hZ₁
    have hA := aestronglyMeasurable_alongSol (φ := gen.σ) hσm hX₁ hY₁ hZ₁
    exact (((((Mat.leftMulL G.transpose).comp_memLp' hZ₁.memLp_prod).1.neg.const_smul
      β₁).const_smul (1 - lam)).add (hA.const_smul lam)).add hs₁.ψ.memLp_prod.1
  have hDe := ae_prod_eq_of_aeEqOn hD.measurable (hσL hsrc h₀.X_mem h₀.Y_mem h₀.Z_mem) hDσ
  have hDe' := ae_prod_eq_of_aeEqOn hD'.measurable (hσL hsrc' h₀'.X_mem h₀'.Y_mem h₀'.Z_mem)
    hDσ'
  have hδD : (fun p : Ω × ℝ => D p.2 p.1 - D' p.2 p.1) =ᵐ[μ] fun p =>
      (1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z p.2 p.1 - Z' p.2 p.1)
        + lam • (alongSol P gen.σ X Y Z p.2 p.1 - alongSol P gen.σ X' Y' Z' p.2 p.1)
        + (src.ψ p.2 p.1 - src'.ψ p.2 p.1) := by
    filter_upwards [hDe, hDe'] with p h1 h2
    rw [h1, h2]
    exact interp_σ_sub p.2 p.1
  have hMN := (S.hasPolarisedIsometryOn_sub hT G hD hD' h₀.Z_mem h₀'.Z_mem hJ hJ' hK
    hK').congr
    (H' := fun s ω => Mat.leftMulL G ((1 - lam) • β₁ • -Mat.leftMulL G.transpose
      (Z s ω - Z' s ω) + lam • (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
        + (src.ψ s ω - src'.ψ s ω)))
    (K' := fun s ω => Z s ω - Z' s ω)
    (hδD.mono fun p hp => congrArg (Mat.leftMulL G) hp) (ae_eq_refl _)
  have hMM := S.hasPolarisedIsometryOn_sub hT (1 : Matrix (Fin n) (Fin n) ℝ) hD hD' hD hD'
    hJ hJ' hJ hJ'
  simp only [toEuclideanLin_one_apply, Mat.leftMul_one] at hMM
  replace hMM := hMM.congr
    (H' := fun s ω => (1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z s ω - Z' s ω)
        + lam • (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
        + (src.ψ s ω - src'.ψ s ω))
    (K' := fun s ω => (1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z s ω - Z' s ω)
        + lam • (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
        + (src.ψ s ω - src'.ψ s ω)) hδD hδD
  have hNN := S.hasPolarisedIsometryOn_sub hT (1 : Matrix (Fin m) (Fin m) ℝ) h₀.Z_mem h₀'.Z_mem
    h₀.Z_mem h₀'.Z_mem hK hK' hK hK'
  simp only [toEuclideanLin_one_apply, Mat.leftMul_one] at hNN
  exact ⟨fun t ω => J t ω - J' t ω, fun t ω => K t ω - K' t ω, hXp, hYp, hMM, hNN, hMN, hXT,
    hXT', hYTδ⟩

end Processes

section Helpers2

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ}

/-- If `|U|² ≤ κ |V|²` pointwise and `V ∈ L²`, then `𝔼|U|² ≤ κ 𝔼|V|²`. -/
lemma integral_sq_le_of_sq_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {U : Ω → E} {V : Ω → F} (hV : MemLp V 2 P) {κ : ℝ}
    (h : ∀ ω, ‖U ω‖ ^ 2 ≤ κ * ‖V ω‖ ^ 2) :
    ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ κ * ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (((memLp_two_iff_integrable_sq_norm hV.1).1 hV).const_mul _) (Eventually.of_forall h)

/-- The energy of the difference of a Lipschitz terminal function along two square-integrable
random vectors: `𝔼|g(U, ℙ_U) - g(U', ℙ_{U'})|² ≤ 4 L² 𝔼|U - U'|²`. -/
lemma integral_norm_g_sub_sq_le {gen : Generator Ω n m d} {L : ℝ}
    (hlip : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω)) {U U' : Ω → Vec n} (hU : MemLp U 2 P)
    (hU' : MemLp U' 2 P) :
    ∫ ω, ‖gen.g ω (U ω) (law P U) - gen.g ω (U' ω) (law P U')‖ ^ 2 ∂P
      ≤ 4 * L ^ 2 * ∫ ω, ‖U ω - U' ω‖ ^ 2 ∂P := by
  set w := (wasserstein2 (law P U) (law P U')).toReal with hw
  have hw2 : w ^ 2 ≤ ∫ ω, ‖U ω - U' ω‖ ^ 2 ∂P := toReal_wasserstein2_law_sq_le hU hU'
  have hint : Integrable (fun ω => ‖U ω - U' ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hU.sub hU').1).1 (hU.sub hU')
  have hpt : ∀ᵐ ω ∂P, ‖gen.g ω (U ω) (law P U) - gen.g ω (U' ω) (law P U')‖ ^ 2
      ≤ 2 * L ^ 2 * (‖U ω - U' ω‖ ^ 2 + w ^ 2) := by
    filter_upwards [hlip] with ω hω
    have h1 := hω (U ω) (U' ω) _ (law_mem_P2 hU) _ (law_mem_P2 hU')
    have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
    have h2 : ‖gen.g ω (U ω) (law P U) - gen.g ω (U' ω) (law P U')‖ ^ 2
        ≤ (L * (‖U ω - U' ω‖ + w)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖U ω - U' ω‖ - w), sq_nonneg L]
  calc ∫ ω, ‖gen.g ω (U ω) (law P U) - gen.g ω (U' ω) (law P U')‖ ^ 2 ∂P
      ≤ ∫ ω, 2 * L ^ 2 * (‖U ω - U' ω‖ ^ 2 + w ^ 2) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
          ((hint.add (integrable_const _)).const_mul _) hpt
    _ = 2 * L ^ 2 * (∫ ω, ‖U ω - U' ω‖ ^ 2 ∂P + w ^ 2) := by
        rw [integral_const_mul, integral_add hint (integrable_const _), integral_const]
        simp
    _ ≤ 4 * L ^ 2 * ∫ ω, ‖U ω - U' ω‖ ^ 2 ∂P := by nlinarith [sq_nonneg L]

/-- A set integral bounded through an almost-everywhere bound by a multiple. -/
lemma setIntegral_le_const_mul {f g : ℝ → ℝ} {I : Set ℝ} (hf : IntegrableOn f I)
    (hg : IntegrableOn g I) {c : ℝ} (h : ∀ᵐ s ∂(volume.restrict I), f s ≤ c * g s) :
    ∫ s in I, f s ≤ c * ∫ s in I, g s := by
  rw [← integral_const_mul]
  exact setIntegral_mono_ae_restrict hf (hg.const_mul c) h

/-- The set integral of a linear combination of four integrable functions. -/
lemma setIntegral_lincomb4 {f₁ f₂ f₃ f₄ : ℝ → ℝ} {I : Set ℝ} (h₁ : IntegrableOn f₁ I)
    (h₂ : IntegrableOn f₂ I) (h₃ : IntegrableOn f₃ I) (h₄ : IntegrableOn f₄ I)
    (c₁ c₂ c₃ c₄ : ℝ) :
    ∫ s in I, (c₁ * f₁ s + c₂ * f₂ s + c₃ * f₃ s + c₄ * f₄ s)
      = c₁ * (∫ s in I, f₁ s) + c₂ * (∫ s in I, f₂ s) + c₃ * (∫ s in I, f₃ s)
        + c₄ * ∫ s in I, f₄ s := by
  rw [integral_add (f := fun s => c₁ * f₁ s + c₂ * f₂ s + c₃ * f₃ s)
      (((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)) (h₄.const_mul c₄),
    integral_add (f := fun s => c₁ * f₁ s + c₂ * f₂ s)
      ((h₁.const_mul c₁).add (h₂.const_mul c₂)) (h₃.const_mul c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₂), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- The set integral of `c (f + g) + e h`. -/
lemma setIntegral_lincomb3 {f g h : ℝ → ℝ} {I : Set ℝ} (hf : IntegrableOn f I)
    (hg : IntegrableOn g I) (hh : IntegrableOn h I) (c e : ℝ) :
    ∫ s in I, (c * (f s + g s) + e * h s)
      = c * ((∫ s in I, f s) + ∫ s in I, g s) + e * ∫ s in I, h s := by
  rw [integral_add (f := fun s => c * (f s + g s)) ((hf.add hg).const_mul c) (hh.const_mul e),
    integral_const_mul, integral_const_mul, integral_add hf hg]

/-- A scaled reference term: for `0 ≤ a ≤ 1`, `0 ≤ b` and `|v| ≤ c |w|`, `|a b v| ≤ b c |w|`. -/
lemma norm_smul_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) {v : E} {w : F}
    (hv : ‖v‖ ≤ c * ‖w‖) : ‖a • b • v‖ ≤ b * c * ‖w‖ := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0,
    abs_of_nonneg hb]
  calc a * (b * ‖v‖) ≤ 1 * (b * ‖v‖) := by gcongr
    _ = b * ‖v‖ := one_mul _
    _ ≤ b * (c * ‖w‖) := by gcongr
    _ = b * c * ‖w‖ := by ring

/-- A continuous linear map injective on a finite-dimensional space is bounded below:
`|x|² ≤ κ |A x|²` for some `κ ≥ 0`. -/
lemma exists_sq_le_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F)
    (hA : Function.Injective A) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x, ‖x‖ ^ 2 ≤ κ * ‖A x‖ ^ 2 := by
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz (A : E →ₗ[ℝ] F)).1 hA
  refine ⟨(K : ℝ) ^ 2, by positivity, fun x => ?_⟩
  have h := ContinuousLinearMap.bound_of_antilipschitz A hK x
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  calc ‖x‖ ^ 2 ≤ ((K : ℝ) * ‖A x‖) ^ 2 := h2
    _ = (K : ℝ) ^ 2 * ‖A x‖ ^ 2 := by ring

/-- **The terminal pairing.** If `w = (1 - λ) u + λ Δg + dη` with `λ ∈ [0, 1]` and
`α 𝔼|u|² ≤ 𝔼⟪Δg, u⟫`, then for every `ε > 0`,
`(λ α + 1 - λ) 𝔼|u|² - (ε 𝔼|u|² + ε⁻¹ 𝔼|dη|²) / 2 ≤ 𝔼⟪u, w⟫`. -/
lemma pt_terminal {α lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    {u Δg dη w : Ω → Vec m} (hu : MemLp u 2 P) (hΔg : MemLp Δg 2 P) (hdη : MemLp dη 2 P)
    (hw : w =ᵐ[P] fun ω => (1 - lam) • u ω + lam • Δg ω + dη ω)
    (hterm : α * ∫ ω, ‖u ω‖ ^ 2 ∂P ≤ ∫ ω, ⟪Δg ω, u ω⟫ ∂P) :
    (lam * α + (1 - lam)) * ∫ ω, ‖u ω‖ ^ 2 ∂P
        - (ε * ∫ ω, ‖u ω‖ ^ 2 ∂P + ε⁻¹ * ∫ ω, ‖dη ω‖ ^ 2 ∂P) / 2
      ≤ ∫ ω, ⟪u ω, w ω⟫ ∂P := by
  have i1 := integrable_sq hu
  have i2 := LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp hΔg hu
  have i3 := LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp hu hdη
  have e : ∫ ω, ⟪u ω, w ω⟫ ∂P = (1 - lam) * ∫ ω, ‖u ω‖ ^ 2 ∂P
      + lam * ∫ ω, ⟪Δg ω, u ω⟫ ∂P + ∫ ω, ⟪u ω, dη ω⟫ ∂P := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _),
      ← integral_add (f := fun ω => (1 - lam) * ‖u ω‖ ^ 2 + lam * ⟪Δg ω, u ω⟫)
        ((i1.const_mul _).add (i2.const_mul _)) i3]
    refine integral_congr_ae ?_
    filter_upwards [hw] with ω hω
    rw [hω]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (Δg ω) (u ω)]
  have y1 := neg_le_two_integral_inner hu hdη hε
  have hc := mul_le_mul_of_nonneg_left hterm hlam.1
  rw [e]
  nlinarith

end Helpers2

section Estimates

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {ξ₀ ξ₀' : Ω → Vec n} {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m}
  {Z Z' : ℝ → Ω → Mat m d}

set_option maxHeartbeats 4000000 in
-- the proof elaborates many integral identities over long expressions
/-- **The energy inequalities of two solutions of the interpolated system.** With
`x_s = 𝔼|δX_s|²`, `y_s = 𝔼|δY_s|²`, `z_s = 𝔼|δZ_s|²`, `g_X(s) = 𝔼|G δX_s|²`,
`g_Y(s) = 𝔼|G^* δY_s|²`, `g_Z(s) = 𝔼|G^* δZ_s|²`, the energy `σ_s` of the differences of the
sources, `e₀ = 𝔼|δξ₀|²`, `e_η = 𝔼|δη|²`, and bounds `c_G, c_{G^*}, c_Z` of the norms of `G` and
`G^*`: the forward, backward and terminal bounds, the monotonicity bound with a free `ε > 0`, the
bounds through `G`, and the bounds from below through `G` or `G^*` when these are injective. -/
theorem stability_estimates (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ}
    {cG cGt cGz : ℝ} (hcG : 0 ≤ cG) (hcGt : 0 ≤ cGt) (hcGz : 0 ≤ cGz)
    (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ cG * ‖v‖)
    (hGt : ∀ v, ‖Matrix.toEuclideanLin G.transpose v‖ ≤ cGt * ‖v‖)
    (hGz : ∀ w : Mat m d, ‖Mat.leftMulL G.transpose w‖ ≤ cGz * ‖w‖)
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (hξ' : MemL2At P (S.filtration 0) ξ₀') (hAd : gen.IsAdapted S.filtration T)
    (hσm : gen.SigmaMeasurableW2 T) (hbm : gen.DriftMeasurableW2 T)
    (hfm : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)))
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {src src' : ContSources Ω n m d} (hsrc : src.Admissible P S.filtration T)
    (hsrc' : src'.Admissible P S.filtration T)
    (h : PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z)
    (h' : PaperSolutionLambda S G β₁ β₂ lam ξ₀' gen src' X' Y' Z')
    {x gX : ℝ → ℝ} (hx : x = fun s => ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P)
    (hgX : gX = fun s => ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P)
    {y gY : ℝ → ℝ} (hy : y = fun s => ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P)
    (hgY : gY = fun s => ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P)
    {z gZ : ℝ → ℝ} (hz : z = fun s => ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P)
    (hgZ : gZ = fun s => ∫ ω, ‖Mat.leftMulL G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
    {σ : ℝ → ℝ} (hσ : σ = fun s => ∫ ω, (‖src.φ s ω - src'.φ s ω‖ ^ 2
      + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂P)
    {e0 eη : ℝ} (he0 : e0 = ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P)
    (heη : eη = ∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P)
    {K₁ K₂ K₃ cT : ℝ} (hK₁ : K₁ = 24 * L ^ 2 + 3 * ((β₁ * cGt) ^ 2 + (β₁ * cGz) ^ 2) + 1)
    (hK₂ : K₂ = 1 + 3 * (β₂ * cG) ^ 2) (hK₃ : K₃ = 1 + 12 * L ^ 2 + 3 * (β₂ * cG) ^ 2)
    (hcT : cT = 3 * (cG ^ 2 + 4 * L ^ 2 + 1)) :
    (∀ t ∈ Set.Icc 0 T, x t ≤ Real.exp (K₁ * T) * (e0 + K₁ * ((∫ s in Set.Icc 0 T, y s)
      + ∫ s in Set.Icc 0 T, z s) + 3 * ∫ s in Set.Icc 0 T, σ s)) ∧
    (∫ s in Set.Icc 0 T, x s ≤ T * (Real.exp (K₁ * T) * (e0 + K₁ * ((∫ s in Set.Icc 0 T, y s)
      + ∫ s in Set.Icc 0 T, z s) + 3 * ∫ s in Set.Icc 0 T, σ s))) ∧
    (y 0 + ((∫ s in Set.Icc 0 T, y s) + (∫ s in Set.Icc 0 T, z s) / 2)
      ≤ Real.exp ((24 * L ^ 2 + 3 / 2 + 1) * T)
        * (y T + K₂ * (∫ s in Set.Icc 0 T, x s) + 3 * ∫ s in Set.Icc 0 T, σ s)) ∧
    (∀ t ∈ Set.Icc 0 T, y t ≤ y 0 + K₃ * ((∫ s in Set.Icc 0 T, x s)
      + (∫ s in Set.Icc 0 T, y s) + ∫ s in Set.Icc 0 T, z s) + 3 * ∫ s in Set.Icc 0 T, σ s) ∧
    y T ≤ cT * (x T + eη) ∧
    (∀ ε > 0, (lam * α + (1 - lam)) * gX T
        + β₁ * ((∫ s in Set.Icc 0 T, gY s) + ∫ s in Set.Icc 0 T, gZ s)
        + β₂ * ∫ s in Set.Icc 0 T, gX s
      ≤ ε / 2 * (gX T + y 0 + ((∫ s in Set.Icc 0 T, gY s) + ∫ s in Set.Icc 0 T, gZ s)
          + ∫ s in Set.Icc 0 T, gX s)
        + (cG ^ 2 * e0 + eη + ∫ s in Set.Icc 0 T, σ s) / (2 * ε)) ∧
    gX T ≤ cG ^ 2 * x T ∧ (∫ s in Set.Icc 0 T, gX s) ≤ cG ^ 2 * ∫ s in Set.Icc 0 T, x s ∧
    (∫ s in Set.Icc 0 T, gY s) ≤ cGt ^ 2 * ∫ s in Set.Icc 0 T, y s ∧
    (∫ s in Set.Icc 0 T, gZ s) ≤ cGz ^ 2 * ∫ s in Set.Icc 0 T, z s ∧
    (∀ κ : ℝ, (∀ v : Vec m, ‖v‖ ^ 2 ≤ κ * ‖Matrix.toEuclideanLin G.transpose v‖ ^ 2) →
      ∫ s in Set.Icc 0 T, y s ≤ κ * ∫ s in Set.Icc 0 T, gY s) ∧
    (∀ κ : ℝ, (∀ w : Mat m d, ‖w‖ ^ 2 ≤ κ * ‖Mat.leftMulL G.transpose w‖ ^ 2) →
      ∫ s in Set.Icc 0 T, z s ≤ κ * ∫ s in Set.Icc 0 T, gZ s) ∧
    (∀ κ : ℝ, (∀ v : Vec n, ‖v‖ ^ 2 ≤ κ * ‖Matrix.toEuclideanLin G v‖ ^ 2) →
      x T ≤ κ * gX T ∧ ∫ s in Set.Icc 0 T, x s ≤ κ * ∫ s in Set.Icc 0 T, gX s) ∧
    (∫ s in Set.Icc 0 T, z s) = ∫ ω, ∫ s in Set.Icc 0 T, ‖Z s ω - Z' s ω‖ ^ 2 ∂volume ∂P ∧
    (∫ s in Set.Icc 0 T, σ s) = ∫ ω, ∫ s in Set.Icc 0 T, (‖src.φ s ω - src'.φ s ω‖ ^ 2
      + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂volume ∂P := by
  obtain ⟨M, N, hXp, hYp, hMM, hNN, hMN, hXT, hXT', hYTδ⟩ :=
    interp_processes hT hH hξ' hAd hσm hbm hfm hb0 hsrc hsrc' h h'
  have h₀ : PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ lam src) X Y Z := h
  have h₀' : PaperSolutionAE S ξ₀' (gen.interp G β₁ β₂ lam src') X' Y' Z' := h'
  have hL := hH.lipschitz.nonneg
  have hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).1
  have hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.1
  have hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.2
  have hlg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hH.lipschitz.ae.mono fun ω hω => hω.2
  have hc := hH.monotone.constants
  have hβ₁ := hc.beta₁_nonneg
  have hβ₂ := hc.beta₂_nonneg
  have hl0 := hlam.1
  have hl1 := hlam.2
  have h1l : 0 ≤ 1 - lam := by linarith
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hξ := hH.integrable.init
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  set Gt' : Vec m →L[ℝ] Vec n := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose) with hGt'
  set Gz' : Mat m d →L[ℝ] Mat n d := Mat.leftMulL G.transpose with hGz'
  set Gm' : Mat n d →L[ℝ] Mat m d := Mat.leftMulL G with hGm'
  -- products
  have hδXp := h₀.X_mem.memLp_prod.sub h₀'.X_mem.memLp_prod
  have hδYp := h₀.Y_mem.memLp_prod.sub h₀'.Y_mem.memLp_prod
  have hδZp := h₀.Z_mem.memLp_prod.sub h₀'.Z_mem.memLp_prod
  have hδφp := hsrc.φ.memLp_prod.sub hsrc'.φ.memLp_prod
  have hδψp := hsrc.ψ.memLp_prod.sub hsrc'.ψ.memLp_prod
  have hδγp := hsrc.γ.memLp_prod.sub hsrc'.γ.memLp_prod
  -- integrability in time
  have ix : IntegrableOn x (Set.Icc 0 T) := hx ▸ integrable_integral_norm_sq hδXp
  have iy : IntegrableOn y (Set.Icc 0 T) := hy ▸ integrable_integral_norm_sq hδYp
  have iz : IntegrableOn z (Set.Icc 0 T) := hz ▸ integrable_integral_norm_sq hδZp
  have igX : IntegrableOn gX (Set.Icc 0 T) := hgX ▸ integrable_integral_norm_sq
    (G'.comp_memLp' hδXp)
  have igY : IntegrableOn gY (Set.Icc 0 T) := hgY ▸ integrable_integral_norm_sq
    (Gt'.comp_memLp' hδYp)
  have igZ : IntegrableOn gZ (Set.Icc 0 T) := hgZ ▸ integrable_integral_norm_sq
    (Gz'.comp_memLp' hδZp)
  have iσp : Integrable (fun p : Ω × ℝ => ‖src.φ p.2 p.1 - src'.φ p.2 p.1‖ ^ 2
      + ‖src.ψ p.2 p.1 - src'.ψ p.2 p.1‖ ^ 2 + ‖src.γ p.2 p.1 - src'.γ p.2 p.1‖ ^ 2)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
    (((memLp_two_iff_integrable_sq_norm hδφp.1).1 hδφp).add
      ((memLp_two_iff_integrable_sq_norm hδψp.1).1 hδψp)).add
      ((memLp_two_iff_integrable_sq_norm hδγp.1).1 hδγp)
  have iσ : IntegrableOn σ (Set.Icc 0 T) := hσ ▸ iσp.integral_prod_right
  -- the good times
  have hδba := ae_stronglyMeasurable_alongSol_sub hAd.b h₀.X_mem h₀.Y_mem h₀.Z_mem h₀'.X_mem
    h₀'.Y_mem h₀'.Z_mem
  have hδσa := ae_stronglyMeasurable_alongSol_sub hAd.σ h₀.X_mem h₀.Y_mem h₀.Z_mem h₀'.X_mem
    h₀'.Y_mem h₀'.Z_mem
  have hδfa := ae_stronglyMeasurable_alongSol_sub hAd.f h₀.X_mem h₀.Y_mem h₀.Z_mem h₀'.X_mem
    h₀'.Y_mem h₀'.Z_mem
  have hgood : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ∈ Set.Icc 0 T ∧
      MemLp (X s) 2 P ∧ MemLp (X' s) 2 P ∧ MemLp (Y s) 2 P ∧ MemLp (Y' s) 2 P ∧
      MemLp (Z s) 2 P ∧ MemLp (Z' s) 2 P ∧
      MemLp (fun ω => alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω) 2 P ∧
      MemLp (fun ω => alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω) 2 P ∧
      MemLp (fun ω => alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω) 2 P ∧
      MemLp (fun ω => src.φ s ω - src'.φ s ω) 2 P ∧ MemLp (fun ω => src.ψ s ω - src'.ψ s ω) 2 P ∧
      MemLp (fun ω => src.γ s ω - src'.γ s ω) 2 P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h₀.X_mem.ae_memLp, h₀'.X_mem.ae_memLp,
      h₀.Y_mem.ae_memLp, h₀'.Y_mem.ae_memLp, h₀.Z_mem.ae_memLp, h₀'.Z_mem.ae_memLp, hδba,
      hδσa, hδfa, hsrc.φ.ae_memLp, hsrc'.φ.ae_memLp, hsrc.ψ.ae_memLp, hsrc'.ψ.ae_memLp,
      hsrc.γ.ae_memLp, hsrc'.γ.ae_memLp]
      with s hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    have hΘ := memLp_tripleProcess h1 h3 h5
    have hΘ' := memLp_tripleProcess h2 h4 h6
    exact ⟨hs, h1, h2, h3, h4, h5, h6,
      memLp_alongSol_sub hL hlb hs hΘ hΘ' (h7.mono (S.filtration.le s)).aestronglyMeasurable,
      memLp_alongSol_sub hL hlσ hs hΘ hΘ' (h8.mono (S.filtration.le s)).aestronglyMeasurable,
      memLp_alongSol_sub hL hlf hs hΘ hΘ' (h9.mono (S.filtration.le s)).aestronglyMeasurable,
      h10.sub h11, h12.sub h13, h14.sub h15⟩
  -- the Lipschitz energies at the good times
  have hlipE : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E},
      (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t)) → ∀ {s : ℝ}, s ∈ Set.Icc 0 T →
      MemLp (X s) 2 P → MemLp (X' s) 2 P → MemLp (Y s) 2 P → MemLp (Y' s) 2 P →
      MemLp (Z s) 2 P → MemLp (Z' s) 2 P →
      ∫ ω, ‖lam • (alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω)‖ ^ 2 ∂P
        ≤ 4 * L ^ 2 * (∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P + ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P
          + ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P) := by
    intro E _ _ φ hlφ s hs h1 h2 h3 h4 h5 h6
    have hΘ := memLp_tripleProcess h1 h3 h5
    have hΘ' := memLp_tripleProcess h2 h4 h6
    have e1 := integral_norm_alongSol_sub_sq_le (φ := φ) hlφ hs hΘ hΘ'
    rw [integral_norm_tripleProcess_sub_sq (h1.sub h2) (h3.sub h4) (h5.sub h6)] at e1
    have e2 : ∫ ω, ‖lam • (alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω)‖ ^ 2 ∂P
        ≤ ∫ ω, ‖alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω‖ ^ 2 ∂P := by
      simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul]
      exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _)
        (pow_le_one₀ hl0 hl1)
    exact e2.trans e1
  -- nonnegativity
  have hx0 : ∀ s, 0 ≤ x s := fun s => by rw [hx]; exact integral_nonneg fun _ => sq_nonneg _
  have hy0 : ∀ s, 0 ≤ y s := fun s => by rw [hy]; exact integral_nonneg fun _ => sq_nonneg _
  have hz0 : ∀ s, 0 ≤ z s := fun s => by rw [hz]; exact integral_nonneg fun _ => sq_nonneg _
  have hσ0 : ∀ s, 0 ≤ σ s := fun s => by
    rw [hσ]; exact integral_nonneg fun _ => by positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  -- the energy of the sources at the good times
  have hσs : ∀ s, MemLp (fun ω => src.φ s ω - src'.φ s ω) 2 P →
      MemLp (fun ω => src.ψ s ω - src'.ψ s ω) 2 P → MemLp (fun ω => src.γ s ω - src'.γ s ω) 2 P →
      σ s = ∫ ω, ‖src.φ s ω - src'.φ s ω‖ ^ 2 ∂P + ∫ ω, ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 ∂P
        + ∫ ω, ‖src.γ s ω - src'.γ s ω‖ ^ 2 ∂P := fun s h1 h2 h3 => by
    rw [hσ]; exact integral_add3 (integrable_sq h1) (integrable_sq h2) (integrable_sq h3)
  -- the forward bound
  have hF : ∀ t ∈ Set.Icc 0 T, x t ≤ Real.exp (K₁ * T) * (e0 + K₁ * ((∫ s in Set.Icc 0 T, y s)
      + ∫ s in Set.Icc 0 T, z s) + 3 * ∫ s in Set.Icc 0 T, σ s) := by
    intro t ht
    have hu : IntegrableOn (fun s => K₁ * (y s + z s) + 3 * σ s) (Set.Icc 0 T) :=
      ((iy.add iz).const_mul K₁).add (iσ.const_mul 3)
    have hb := forward_energy_le hT hXp hMM (hx ▸ ix) hK₁0 hu
      (Eventually.of_forall fun s => add_nonneg (mul_nonneg hK₁0 (add_nonneg (hy0 s) (hz0 s)))
        (mul_nonneg (by norm_num) (hσ0 s))) ?_ ht
    · rw [setIntegral_lincomb3 iy iz iσ K₁ 3] at hb
      have e : x t = ∫ ω, ‖X t ω - X' t ω‖ ^ 2 ∂P := by rw [hx]
      rw [e, he0]
      linarith [hb]
    filter_upwards [hgood] with s hs
    obtain ⟨hs, hx1, hx2, hy1, hy2, hz1, hz2, hΔb, hΔσ, hΔf, hφs, hψs, hγs⟩ := hs
    have hGy : ∀ ω, ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖
        ≤ β₁ * cGt * ‖Y s ω - Y' s ω‖ := fun ω =>
      norm_smul_smul_le h1l (by linarith) hβ₁ (by rw [norm_neg]; exact hGt _)
    have hGz₁ : ∀ ω, ‖(1 - lam) • β₁ • -Mat.leftMulL G.transpose (Z s ω - Z' s ω)‖
        ≤ β₁ * cGz * ‖Z s ω - Z' s ω‖ := fun ω =>
      norm_smul_smul_le h1l (by linarith) hβ₁ (by rw [norm_neg]; exact hGz _)
    have key := pt_forward (L := L) (c₁ := β₁ * cGt) (c₂ := β₁ * cGz) (hx1.sub hx2)
      (((Gt'.comp_memLp' (hy1.sub hy2)).neg.const_smul β₁).const_smul (1 - lam))
      (hΔb.const_smul lam) hφs
      (((Gz'.comp_memLp' (hz1.sub hz2)).neg.const_smul β₁).const_smul (1 - lam))
      (hΔσ.const_smul lam) hψs (fun ω => rfl) (fun ω => rfl)
      (integral_sq_le_of_norm_le (hy1.sub hy2) (by positivity) hGy)
      (hlipE hlb hs hx1 hx2 hy1 hy2 hz1 hz2)
      (integral_sq_le_of_norm_le (hz1.sub hz2) (by positivity) hGz₁)
      (hlipE hlσ hs hx1 hx2 hy1 hy2 hz1 hz2)
    refine key.trans ?_
    have eσ := hσs s hφs hψs hγs
    have hr0 : 0 ≤ ∫ ω, ‖src.γ s ω - src'.γ s ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    rw [hy, hz, hK₁, eσ]
    simp only [Pi.sub_apply]
    linarith
  have hFI : ∫ s in Set.Icc 0 T, x s ≤ T * (Real.exp (K₁ * T) * (e0
      + K₁ * ((∫ s in Set.Icc 0 T, y s) + ∫ s in Set.Icc 0 T, z s)
      + 3 * ∫ s in Set.Icc 0 T, σ s)) := by
    calc ∫ s in Set.Icc 0 T, x s
        ≤ ∫ _ in Set.Icc 0 T, Real.exp (K₁ * T) * (e0
          + K₁ * ((∫ s in Set.Icc 0 T, y s) + ∫ s in Set.Icc 0 T, z s)
          + 3 * ∫ s in Set.Icc 0 T, σ s) :=
          setIntegral_mono_on ix continuous_const.integrableOn_Icc measurableSet_Icc hF
      _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le, smul_eq_mul, sub_zero]
  -- the backward rates at the good times
  have hBr : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (-((24 * L ^ 2 + 3 / 2) * ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P)
          - (∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P) / 2 - (K₂ * x s + 3 * σ s)
        ≤ 2 * ∫ ω, ⟪Y s ω - Y' s ω, -((1 - lam) • β₂ • Matrix.toEuclideanLin G (X s ω - X' s ω)
          + lam • (alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)
          + (src.γ s ω - src'.γ s ω))⟫ ∂P) ∧
      2 * ∫ ω, ⟪Y s ω - Y' s ω, -((1 - lam) • β₂ • Matrix.toEuclideanLin G (X s ω - X' s ω)
          + lam • (alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)
          + (src.γ s ω - src'.γ s ω))⟫ ∂P + ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P
        ≤ K₃ * x s + K₃ * y s + K₃ * z s + 3 * σ s := by
    filter_upwards [hgood] with s hs
    obtain ⟨hs, hx1, hx2, hy1, hy2, hz1, hz2, hΔb, hΔσ, hΔf, hφs, hψs, hγs⟩ := hs
    have hGx : ∀ ω, ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G (X s ω - X' s ω)‖
        ≤ β₂ * cG * ‖X s ω - X' s ω‖ := fun ω => norm_smul_smul_le h1l (by linarith) hβ₂ (hG _)
    have key := pt_backward (L := L) (c := β₂ * cG) (hy1.sub hy2)
      (((G'.comp_memLp' (hx1.sub hx2)).const_smul β₂).const_smul (1 - lam))
      (hΔf.const_smul lam) hγs (fun ω => rfl)
      (integral_sq_le_of_norm_le (hx1.sub hx2) (by positivity) hGx)
      (hlipE hlf hs hx1 hx2 hy1 hy2 hz1 hz2)
    obtain ⟨k1, k2⟩ := key
    simp only [Pi.sub_apply] at k1 k2
    have eσ := hσs s hφs hψs hγs
    have hp0 : 0 ≤ ∫ ω, ‖src.φ s ω - src'.φ s ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hq0 : 0 ≤ ∫ ω, ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    rw [hx, hy, hz, hK₂, hK₃, eσ]
    simp only
    constructor
    · refine le_trans ?_ k1
      linarith
    · refine le_trans k2 ?_
      linarith
  -- the backward bound
  have hB : y 0 + ((∫ s in Set.Icc 0 T, y s) + (∫ s in Set.Icc 0 T, z s) / 2)
      ≤ Real.exp ((24 * L ^ 2 + 3 / 2 + 1) * T)
        * (y T + K₂ * (∫ s in Set.Icc 0 T, x s) + 3 * ∫ s in Set.Icc 0 T, σ s) := by
    have hv : IntegrableOn (fun s => K₂ * x s + 3 * σ s) (Set.Icc 0 T) :=
      (ix.const_mul K₂).add (iσ.const_mul 3)
    have hb := backward_energy_le hT hYp hNN (hy ▸ iy) (C := 24 * L ^ 2 + 3 / 2) (by positivity)
      hv (Eventually.of_forall fun s => add_nonneg (mul_nonneg hK₂0 (hx0 s))
        (mul_nonneg (by norm_num) (hσ0 s))) (hBr.mono fun s hs => hs.1)
    have e1 : (fun s => ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P + (∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P) / 2)
        = fun s => y s + z s / 2 := by simp only [hy, hz]
    rw [e1, integral_add iy (iz.div_const 2), integral_div,
      integral_add (ix.const_mul K₂) (iσ.const_mul 3), integral_const_mul,
      integral_const_mul] at hb
    have e2 : y 0 = ∫ ω, ‖Y 0 ω - Y' 0 ω‖ ^ 2 ∂P := by rw [hy]
    have e3 : y T = ∫ ω, ‖Y T ω - Y' T ω‖ ^ 2 ∂P := by rw [hy]
    rw [e2, e3]
    linarith [hb]
  -- the backward bound at every time
  have hB2 : ∀ t ∈ Set.Icc 0 T, y t ≤ y 0 + K₃ * ((∫ s in Set.Icc 0 T, x s)
      + (∫ s in Set.Icc 0 T, y s) + ∫ s in Set.Icc 0 T, z s) + 3 * ∫ s in Set.Icc 0 T, σ s := by
    intro t ht
    have hw : IntegrableOn (fun s => K₃ * x s + K₃ * y s + K₃ * z s + 3 * σ s) (Set.Icc 0 T) :=
      (((ix.const_mul K₃).add (iy.const_mul K₃)).add (iz.const_mul K₃)).add (iσ.const_mul 3)
    have hb := energy_le_of_rate_le hYp hNN hw (Eventually.of_forall fun s =>
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg hK₃0 (hx0 s)) (mul_nonneg hK₃0 (hy0 s)))
        (mul_nonneg hK₃0 (hz0 s))) (mul_nonneg (by norm_num) (hσ0 s)))
      (hBr.mono fun s hs => hs.2) ht
    rw [setIntegral_lincomb4 ix iy iz iσ K₃ K₃ K₃ 3] at hb
    have e2 : y 0 = ∫ ω, ‖Y 0 ω - Y' 0 ω‖ ^ 2 ∂P := by rw [hy]
    have e3 : y t = ∫ ω, ‖Y t ω - Y' t ω‖ ^ 2 ∂P := by rw [hy]
    rw [e2, e3]
    linarith [hb]
  -- the terminal bound
  have hΔgT := memLp_g_sub hL hlg hH.measurable.g hXT hXT'
  have hδηm : MemLp (fun ω => src.η ω - src'.η ω) 2 P := hsrc.η.2.sub hsrc'.η.2
  have hTm : y T ≤ cT * (x T + eη) := by
    have e1 : y T = ∫ ω, ‖(1 - lam) • Matrix.toEuclideanLin G (X T ω - X' T ω)
        + lam • (gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)))
        + (src.η ω - src'.η ω)‖ ^ 2 ∂P := by
      rw [hy]
      exact integral_congr_ae (hYTδ.mono fun ω hω => by simp only at hω ⊢; rw [hω])
    have h1 := integral_sq_add3_le
      (U := fun ω => (1 - lam) • Matrix.toEuclideanLin G (X T ω - X' T ω))
      (V := fun ω => lam • (gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T))))
      (W := fun ω => src.η ω - src'.η ω)
      (((G'.comp_memLp' (hXT.sub hXT')).const_smul (1 - lam))) (hΔgT.const_smul lam) hδηm
    have h2 : ∫ ω, ‖(1 - lam) • Matrix.toEuclideanLin G (X T ω - X' T ω)‖ ^ 2 ∂P
        ≤ cG ^ 2 * x T := by
      rw [hx]
      refine integral_sq_le_of_norm_le (hXT.sub hXT') hcG fun ω => ?_
      have := norm_smul_smul_le (b := 1) h1l (by linarith) zero_le_one (hG (X T ω - X' T ω))
      simpa using this
    have h3 : ∫ ω, ‖lam • (gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)))‖
        ^ 2 ∂P ≤ 4 * L ^ 2 * x T := by
      have e : ∫ ω, ‖lam • (gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)))‖
          ^ 2 ∂P = lam ^ 2 * ∫ ω, ‖gen.g ω (X T ω) (law P (X T))
            - gen.g ω (X' T ω) (law P (X' T))‖ ^ 2 ∂P := by
        simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [integral_const_mul]
      rw [e, hx]
      have h4 := integral_norm_g_sub_sq_le hlg hXT hXT'
      have h5 : lam ^ 2 ≤ 1 := pow_le_one₀ hl0 hl1
      have h6 : 0 ≤ ∫ ω, ‖gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T))‖ ^ 2 ∂P
        := integral_nonneg fun _ => sq_nonneg _
      simp only
      nlinarith
    rw [e1, hcT, heη]
    have hxT0 := hx0 T
    have heη0 : 0 ≤ ∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    nlinarith [mul_nonneg (sq_nonneg cG) heη0, mul_nonneg (sq_nonneg L) heη0]
  -- the monotonicity bound
  have hstar : ∀ ε > 0, (lam * α + (1 - lam)) * gX T
        + β₁ * ((∫ s in Set.Icc 0 T, gY s) + ∫ s in Set.Icc 0 T, gZ s)
        + β₂ * ∫ s in Set.Icc 0 T, gX s
      ≤ ε / 2 * (gX T + y 0 + ((∫ s in Set.Icc 0 T, gY s) + ∫ s in Set.Icc 0 T, gZ s)
          + ∫ s in Set.Icc 0 T, gX s)
        + (cG ^ 2 * e0 + eη + ∫ s in Set.Icc 0 T, σ s) / (2 * ε) := by
    intro ε hε
    have hid := LevyStochCalc.Ito.FiniteHorizon.integral_inner_map_eq_add_bracket G' hXp hYp
      hMN hT.le le_rfl
    have hb1 := integral_prod _ hMN.integrable_inner
    have hb2 := integral_prod_symm _ hMN.integrable_inner
    have hr := LevyStochCalc.Ito.FiniteHorizon.integrableOn_rate (hXp.map G') hYp hT.le le_rfl
    have hbr := hMN.integrable_inner.integral_prod_right
    simp only at hb1 hb2 hbr
    have hlin : IntegrableOn (fun s => (-β₁ + ε / 2) * gY s + (-β₁ + ε / 2) * gZ s
        + (-β₂ + ε / 2) * gX s + (2 * ε)⁻¹ * σ s) (Set.Icc 0 T) :=
      (((igY.const_mul (-β₁ + ε / 2)).add (igZ.const_mul (-β₁ + ε / 2))).add
        (igX.const_mul (-β₂ + ε / 2))).add (iσ.const_mul (2 * ε)⁻¹)
    have hpm := setIntegral_mono_ae_restrict (hr.add hbr) hlin (by
      filter_upwards [hgood] with s hs
      obtain ⟨hs, hx1, hx2, hy1, hy2, hz1, hz2, hΔb, hΔσ, hΔf, hφs, hψs, hγs⟩ := hs
      simp only [Pi.add_apply]
      have hcoeff : (∫ ω, ⟪alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω,
            Gt' (Y s ω - Y' s ω)⟫ ∂P)
          + (∫ ω, ⟪alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω,
            Gz' (Z s ω - Z' s ω)⟫ ∂P)
          + (∫ ω, ⟪-(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω),
            G' (X s ω - X' s ω)⟫ ∂P)
          ≤ -β₁ * ((∫ ω, ‖Gt' (Y s ω - Y' s ω)‖ ^ 2 ∂P) + ∫ ω, ‖Gz' (Z s ω - Z' s ω)‖ ^ 2 ∂P)
            - β₂ * ∫ ω, ‖G' (X s ω - X' s ω)‖ ^ 2 ∂P := by
        have hm := hH.monotone.coeff s hs (X s) (X' s) (Y s) (Y' s) (Z s) (Z' s) hx1 hx2 hy1
          hy2 hz1 hz2
        refine (le_of_eq ?_).trans hm
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [alongSol, tripleProcess]
        rw [neg_sub, sub_eq_neg_add]
        rfl
      have key := pt_mono hlam hε G' Gt' Gm' Gz' (fun u v => inner_toEuclideanLin_left G u v)
        (fun u v => inner_leftMul_left G u v) (hx1.sub hx2) (hy1.sub hy2) (hz1.sub hz2) hΔb hΔσ
        hΔf hφs hψs hγs (fun ω => rfl) (fun ω => rfl) (fun ω => rfl) hcoeff
      have eσ := hσs s hφs hψs hγs
      simp only [Pi.sub_apply] at key
      rw [hgX, hgY, hgZ, eσ]
      simp only
      have e : ((∫ ω, ‖src.φ s ω - src'.φ s ω‖ ^ 2 ∂P) + (∫ ω, ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 ∂P)
          + ∫ ω, ‖src.γ s ω - src'.γ s ω‖ ^ 2 ∂P) / (2 * ε)
          = (2 * ε)⁻¹ * ((∫ ω, ‖src.φ s ω - src'.φ s ω‖ ^ 2 ∂P)
            + (∫ ω, ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 ∂P) + ∫ ω, ‖src.γ s ω - src'.γ s ω‖ ^ 2 ∂P) :=
        div_eq_inv_mul _ _
      rw [e] at key
      have eG : ∀ v, G' v = Matrix.toEuclideanLin G v := fun v => rfl
      have eGt : ∀ v, Gt' v = Matrix.toEuclideanLin G.transpose v := fun v => rfl
      simp only [eG, eGt] at key
      refine key.trans_eq ?_
      ring)
    simp only [Pi.add_apply] at hpm
    rw [integral_add hr hbr, setIntegral_lincomb4 igY igZ igX iσ] at hpm
    -- the terminal pairing
    have hterm := pt_terminal hlam hε (G'.comp_memLp' (hXT.sub hXT')) hΔgT hδηm hYTδ
      (hH.monotone.terminal (X T) (X' T) hXT hXT')
    -- the initial pairing
    have hinit := two_integral_inner_le (G'.comp_memLp' (hξ.2.sub hξ'.2)) hYp.initial_memLp
      (inv_pos.2 hε)
    simp only [inv_inv] at hinit
    have hξG : ∫ ω, ‖G' (ξ₀ ω - ξ₀' ω)‖ ^ 2 ∂P ≤ cG ^ 2 * e0 := by
      rw [he0]; exact integral_sq_le_of_norm_le (hξ.2.sub hξ'.2) hcG fun ω => hG _
    have hξG' := mul_le_mul_of_nonneg_left hξG (inv_nonneg.2 hε.le)
    have eA : gX T = ∫ ω, ‖Matrix.toEuclideanLin G (X T ω - X' T ω)‖ ^ 2 ∂P := by rw [hgX]
    have ey0 : y 0 = ∫ ω, ‖Y 0 ω - Y' 0 ω‖ ^ 2 ∂P := by rw [hy]
    have e1 : (cG ^ 2 * e0 + eη + ∫ s in Set.Icc 0 T, σ s) / (2 * ε)
        = ε⁻¹ * (cG ^ 2 * e0) / 2 + ε⁻¹ * eη / 2 + (2 * ε)⁻¹ * ∫ s in Set.Icc 0 T, σ s := by
      field_simp
    rw [e1, eA, ey0, heη]
    have eG : ∀ v, G' v = Matrix.toEuclideanLin G v := fun v => rfl
    simp only [eG, Pi.sub_apply, Function.comp_apply] at hterm hinit hpm hid hξG' hb1 hb2
    linarith [hb1, hb2]
  -- the bounds through `G`
  have h7a : gX T ≤ cG ^ 2 * x T := by
    rw [hgX, hx]; exact integral_sq_le_of_norm_le (hXT.sub hXT') hcG fun ω => hG _
  have h7b : (∫ s in Set.Icc 0 T, gX s) ≤ cG ^ 2 * ∫ s in Set.Icc 0 T, x s := by
    refine setIntegral_le_const_mul igX ix ?_
    filter_upwards [hgood] with s hs
    rw [hgX, hx]
    exact integral_sq_le_of_norm_le (hs.2.1.sub hs.2.2.1) hcG fun ω => hG _
  have h7c : (∫ s in Set.Icc 0 T, gY s) ≤ cGt ^ 2 * ∫ s in Set.Icc 0 T, y s := by
    refine setIntegral_le_const_mul igY iy ?_
    filter_upwards [hgood] with s hs
    rw [hgY, hy]
    exact integral_sq_le_of_norm_le (hs.2.2.2.1.sub hs.2.2.2.2.1) hcGt fun ω => hGt _
  have h7d : (∫ s in Set.Icc 0 T, gZ s) ≤ cGz ^ 2 * ∫ s in Set.Icc 0 T, z s := by
    refine setIntegral_le_const_mul igZ iz ?_
    filter_upwards [hgood] with s hs
    rw [hgZ, hz]
    exact integral_sq_le_of_norm_le (hs.2.2.2.2.2.1.sub hs.2.2.2.2.2.2.1) hcGz fun ω => hGz _
  -- the bounds from below
  have h8a : ∀ κ : ℝ, (∀ v : Vec m, ‖v‖ ^ 2 ≤ κ * ‖Matrix.toEuclideanLin G.transpose v‖ ^ 2) →
      ∫ s in Set.Icc 0 T, y s ≤ κ * ∫ s in Set.Icc 0 T, gY s := by
    intro κ hκ
    refine setIntegral_le_const_mul iy igY ?_
    filter_upwards [hgood] with s hs
    rw [hgY, hy]
    exact integral_sq_le_of_sq_le (Gt'.comp_memLp' (hs.2.2.2.1.sub hs.2.2.2.2.1)) fun ω => hκ _
  have h8b : ∀ κ : ℝ, (∀ w : Mat m d, ‖w‖ ^ 2 ≤ κ * ‖Mat.leftMulL G.transpose w‖ ^ 2) →
      ∫ s in Set.Icc 0 T, z s ≤ κ * ∫ s in Set.Icc 0 T, gZ s := by
    intro κ hκ
    refine setIntegral_le_const_mul iz igZ ?_
    filter_upwards [hgood] with s hs
    rw [hgZ, hz]
    exact integral_sq_le_of_sq_le (Gz'.comp_memLp' (hs.2.2.2.2.2.1.sub hs.2.2.2.2.2.2.1))
      fun ω => hκ _
  have h8c : ∀ κ : ℝ, (∀ v : Vec n, ‖v‖ ^ 2 ≤ κ * ‖Matrix.toEuclideanLin G v‖ ^ 2) →
      x T ≤ κ * gX T ∧ ∫ s in Set.Icc 0 T, x s ≤ κ * ∫ s in Set.Icc 0 T, gX s := by
    intro κ hκ
    refine ⟨?_, setIntegral_le_const_mul ix igX ?_⟩
    · rw [hgX, hx]
      exact integral_sq_le_of_sq_le (G'.comp_memLp' (hXT.sub hXT')) fun ω => hκ _
    · filter_upwards [hgood] with s hs
      rw [hgX, hx]
      exact integral_sq_le_of_sq_le (G'.comp_memLp' (hs.2.1.sub hs.2.2.1)) fun ω => hκ _
  -- the integrals in the order of the statement
  have h9a : (∫ s in Set.Icc 0 T, z s)
      = ∫ ω, ∫ s in Set.Icc 0 T, ‖Z s ω - Z' s ω‖ ^ 2 ∂volume ∂P := by
    rw [hz]
    exact (integral_integral_swap (f := fun ω s => ‖Z s ω - Z' s ω‖ ^ 2)
      ((memLp_two_iff_integrable_sq_norm hδZp.1).1 hδZp)).symm
  have h9b : (∫ s in Set.Icc 0 T, σ s) = ∫ ω, ∫ s in Set.Icc 0 T, (‖src.φ s ω - src'.φ s ω‖ ^ 2
      + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂volume ∂P := by
    rw [hσ]
    exact (integral_integral_swap (f := fun ω s => ‖src.φ s ω - src'.φ s ω‖ ^ 2
      + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) iσp).symm
  exact ⟨hF, hFI, hB, hB2, hTm, hstar, h7a, h7b, h7c, h7d, h8a, h8b, h8c, h9a, h9b⟩

end Estimates

section Main

/-- **The final combination.** From the forward bound at `t`, the backward bound at `t` and
`U + ∫ x + y_0 ≤ C D`, the three quantities of the estimate are bounded by a multiple of `D`. -/
lemma final_bound {eF K₁ K₃ C e0 π eη xt yt Iy Iz Ix y0 : ℝ} (heF : 0 ≤ eF) (hK₁ : 0 ≤ K₁)
    (hK₃ : 0 ≤ K₃) (hC : 0 ≤ C) (he0 : 0 ≤ e0) (hπ : 0 ≤ π) (heη : 0 ≤ eη) (hIy : 0 ≤ Iy)
    (hIx : 0 ≤ Ix) (hy0 : 0 ≤ y0)
    (hF : xt ≤ eF * (e0 + K₁ * (Iy + Iz) + 3 * π))
    (hB : yt ≤ y0 + K₃ * (Ix + Iy + Iz) + 3 * π)
    (halg : Iy + Iz + Ix + y0 ≤ C * (e0 + π + eη)) :
    xt + yt + Iz ≤ (eF * (4 + K₁ * C) + C * (2 + K₃) + 3) * (e0 + π + eη) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = e0 + π + eη := ⟨_, rfl⟩
  rw [← hD] at halg ⊢
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hU : Iy + Iz ≤ C * D := by linarith
  have h1 : e0 + K₁ * (Iy + Iz) + 3 * π ≤ (4 + K₁ * C) * D := by
    have := mul_le_mul_of_nonneg_left hU hK₁
    have e : (4 + K₁ * C) * D = 4 * D + K₁ * (C * D) := by ring
    rw [e]
    have : e0 + 3 * π ≤ 4 * D := by rw [hD]; linarith
    linarith
  have h2 : Ix + Iy + Iz ≤ C * D := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hK₃
  have h4 := mul_le_mul_of_nonneg_left h1 heF
  have h5 : π ≤ D := by rw [hD]; linarith
  have e : (eF * (4 + K₁ * C) + C * (2 + K₃) + 3) * D
      = eF * ((4 + K₁ * C) * D) + 2 * (C * D) + K₃ * (C * D) + 3 * D := by ring
  rw [e]
  have h6 : 0 ≤ C * D := mul_nonneg hC hD0
  linarith

set_option maxHeartbeats 4000000 in
-- the proof elaborates many integral identities over long expressions
/-- **The stability estimate of the interpolated family in continuous time** (the analogue for
(1.1) of Proposition 2.1 of arXiv v3, Proposition 2.4 of the journal version), in both cases of
(H.1)(1). -/
theorem cont_stability : PaperSpec.cont_stability := by
  intro n m d hn hm hd T hT G α β₁ β₂ L
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  set Gt' : Vec m →L[ℝ] Vec n := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose) with hGt'
  set Gz' : Mat m d →L[ℝ] Mat n d := Mat.leftMulL G.transpose with hGz'
  obtain ⟨cG, hcG⟩ : ∃ c : ℝ, c = ‖G'‖ := ⟨_, rfl⟩
  obtain ⟨cGt, hcGt⟩ : ∃ c : ℝ, c = ‖Gt'‖ := ⟨_, rfl⟩
  obtain ⟨cGz, hcGz⟩ : ∃ c : ℝ, c = ‖Gz'‖ := ⟨_, rfl⟩
  have hcG0 : 0 ≤ cG := hcG ▸ norm_nonneg _
  have hcGt0 : 0 ≤ cGt := hcGt ▸ norm_nonneg _
  have hcGz0 : 0 ≤ cGz := hcGz ▸ norm_nonneg _
  have hGb : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ cG * ‖v‖ := fun v => hcG ▸ G'.le_opNorm v
  have hGtb : ∀ v, ‖Matrix.toEuclideanLin G.transpose v‖ ≤ cGt * ‖v‖ := fun v =>
    hcGt ▸ Gt'.le_opNorm v
  have hGzb : ∀ w : Mat m d, ‖Mat.leftMulL G.transpose w‖ ≤ cGz * ‖w‖ := fun w =>
    hcGz ▸ Gz'.le_opNorm w
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = 24 * L ^ 2 + 3 * ((β₁ * cGt) ^ 2 + (β₁ * cGz) ^ 2) + 1 :=
    ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 1 + 3 * (β₂ * cG) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K : ℝ, K = 1 + 12 * L ^ 2 + 3 * (β₂ * cG) ^ 2 := ⟨_, rfl⟩
  obtain ⟨cT, hcT⟩ : ∃ c : ℝ, c = 3 * (cG ^ 2 + 4 * L ^ 2 + 1) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have hcT0 : 0 ≤ cT := by rw [hcT]; positivity
  have heF0 : 0 ≤ Real.exp (K₁ * T) := (Real.exp_pos _).le
  have heB0 : 0 ≤ Real.exp ((24 * L ^ 2 + 3 / 2 + 1) * T) := (Real.exp_pos _).le
  -- the common estimates for one space, two solutions and a time
  have hest : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ ξ₀' : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → MemL2At P (S.filtration 0) ξ₀' →
      gen.IsAdapted S.filtration T → gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T →
      gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ (src src' : ContSources Ω n m d),
      src.Admissible P S.filtration T → src'.Admissible P S.filtration T →
      ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z →
      PaperSolutionLambda S G β₁ β₂ lam ξ₀' gen src' X' Y' Z' →
      ∀ C : ℝ, 0 ≤ C →
      (∫ s in Set.Icc 0 T, ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P)
          + (∫ s in Set.Icc 0 T, ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P)
          + (∫ s in Set.Icc 0 T, ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P)
          + ∫ ω, ‖Y 0 ω - Y' 0 ω‖ ^ 2 ∂P
        ≤ C * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + (∫ s in Set.Icc 0 T, ∫ ω, (‖src.φ s ω - src'.φ s ω‖ ^ 2
            + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂P)
          + ∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P) →
      ∀ t ∈ Set.Icc 0 T,
        ∫ ω, ‖X t ω - X' t ω‖ ^ 2 ∂P + ∫ ω, ‖Y t ω - Y' t ω‖ ^ 2 ∂P
          + ∫ ω, ∫ s in Set.Icc 0 T, ‖Z s ω - Z' s ω‖ ^ 2 ∂volume ∂P
        ≤ (Real.exp (K₁ * T) * (4 + K₁ * C) + C * (2 + K₃) + 3)
          * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ∫ s in Set.Icc 0 T, (‖src.φ s ω - src'.φ s ω‖ ^ 2
            + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂volume ∂P
          + ∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P) := by
    intro Ω _ P _ S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src' hsrc hsrc' X X' Y Y'
      Z Z' h h' C hC halg t ht
    obtain ⟨c1, -, -, c4, -, -, -, -, -, -, -, -, -, c9a, c9b⟩ := stability_estimates hT hcG0
      hcGt0 hcGz0 hGb hGtb hGzb hH hξ' hAd hσm hbm hfm hb0 hlam hsrc hsrc' h h' rfl rfl rfl rfl
      rfl rfl rfl rfl rfl hK₁ hK₂ hK₃ hcT
    rw [← c9a, ← c9b]
    have hσ0 : 0 ≤ ∫ s in Set.Icc 0 T, ∫ ω, (‖src.φ s ω - src'.φ s ω‖ ^ 2
        + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂P :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => integral_nonneg fun _ => by positivity
    exact final_bound heF0 hK₁0 hK₃0 hC (integral_nonneg fun _ => sq_nonneg _) hσ0
      (integral_nonneg fun _ => sq_nonneg _)
      (setIntegral_nonneg measurableSet_Icc fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (setIntegral_nonneg measurableSet_Icc fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _) (c1 t ht) (c4 t ht) halg
  -- the estimates with named quantities
  have hq : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ ξ₀' : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → MemL2At P (S.filtration 0) ξ₀' →
      gen.IsAdapted S.filtration T → gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T →
      gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ (src src' : ContSources Ω n m d),
      src.Admissible P S.filtration T → src'.Admissible P S.filtration T →
      ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z →
      PaperSolutionLambda S G β₁ β₂ lam ξ₀' gen src' X' Y' Z' →
      ∀ C : ℝ, (∀ (e0 π eη xT Ix U y0 yT A IG IgX : ℝ),
        0 ≤ e0 → 0 ≤ π → 0 ≤ eη → 0 ≤ xT → 0 ≤ Ix → 0 ≤ U → 0 ≤ y0 → 0 ≤ A → 0 ≤ IG →
        0 ≤ IgX → xT ≤ Real.exp (K₁ * T) * (e0 + K₁ * U + 3 * π) →
        Ix ≤ T * (Real.exp (K₁ * T) * (e0 + K₁ * U + 3 * π)) →
        y0 + U / 2 ≤ Real.exp ((24 * L ^ 2 + 3 / 2 + 1) * T) * (yT + K₂ * Ix + 3 * π) →
        yT ≤ cT * (xT + eη) → A ≤ cG ^ 2 * xT → IgX ≤ cG ^ 2 * Ix →
        IG ≤ (cGt ^ 2 + cGz ^ 2) * U →
        (∀ κ : ℝ, (∀ v : Vec m, ‖v‖ ^ 2 ≤ κ * ‖Matrix.toEuclideanLin G.transpose v‖ ^ 2) →
          (∀ w : Mat m d, ‖w‖ ^ 2 ≤ κ * ‖Mat.leftMulL G.transpose w‖ ^ 2) → U ≤ κ * IG) →
        (∀ κ : ℝ, (∀ v : Vec n, ‖v‖ ^ 2 ≤ κ * ‖Matrix.toEuclideanLin G v‖ ^ 2) →
          xT ≤ κ * A ∧ Ix ≤ κ * IgX) →
        (∀ ε > 0, (lam * α + (1 - lam)) * A + β₁ * IG + β₂ * IgX
          ≤ ε / 2 * (A + y0 + IG + IgX) + (cG ^ 2 * e0 + eη + π) / (2 * ε)) →
        U + Ix + y0 ≤ C * (e0 + π + eη)) →
      (∫ s in Set.Icc 0 T, ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P)
          + (∫ s in Set.Icc 0 T, ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P)
          + (∫ s in Set.Icc 0 T, ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P)
          + ∫ ω, ‖Y 0 ω - Y' 0 ω‖ ^ 2 ∂P
        ≤ C * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + (∫ s in Set.Icc 0 T, ∫ ω, (‖src.φ s ω - src'.φ s ω‖ ^ 2
            + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂P)
          + ∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P) := by
    intro Ω _ P _ S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src' hsrc hsrc' X X' Y Y'
      Z Z' h h' C hC
    obtain ⟨xv, hxv⟩ : ∃ f : ℝ → ℝ, f = fun s => ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P := ⟨_, rfl⟩
    obtain ⟨yv, hyv⟩ : ∃ f : ℝ → ℝ, f = fun s => ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P := ⟨_, rfl⟩
    obtain ⟨zv, hzv⟩ : ∃ f : ℝ → ℝ, f = fun s => ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P := ⟨_, rfl⟩
    obtain ⟨σv, hσv⟩ : ∃ f : ℝ → ℝ, f = fun s => ∫ ω, (‖src.φ s ω - src'.φ s ω‖ ^ 2
        + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2 + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂P := ⟨_, rfl⟩
    obtain ⟨gXv, hgXv⟩ : ∃ f : ℝ → ℝ,
        f = fun s => ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P := ⟨_, rfl⟩
    obtain ⟨gYv, hgYv⟩ : ∃ f : ℝ → ℝ,
        f = fun s => ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P :=
      ⟨_, rfl⟩
    obtain ⟨gZv, hgZv⟩ : ∃ f : ℝ → ℝ,
        f = fun s => ∫ ω, ‖Mat.leftMulL G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P := ⟨_, rfl⟩
    obtain ⟨c1, c2, c3, -, c5, c6, c7a, c7b, c7c, c7d, c8a, c8b, c8c, -, -⟩ :=
      stability_estimates hT hcG0 hcGt0 hcGz0 hGb hGtb hGzb hH hξ' hAd hσm hbm hfm hb0 hlam
        hsrc hsrc' h h' hxv hgXv hyv hgYv hzv hgZv hσv rfl rfl hK₁ hK₂ hK₃ hcT
    have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
    have nx : ∀ s, 0 ≤ xv s := fun s => by rw [hxv]; exact integral_nonneg fun _ => sq_nonneg _
    have ny : ∀ s, 0 ≤ yv s := fun s => by rw [hyv]; exact integral_nonneg fun _ => sq_nonneg _
    have nz : ∀ s, 0 ≤ zv s := fun s => by rw [hzv]; exact integral_nonneg fun _ => sq_nonneg _
    have nσ : ∀ s, 0 ≤ σv s := fun s => by
      rw [hσv]; exact integral_nonneg fun _ => by positivity
    have ngX : ∀ s, 0 ≤ gXv s := fun s => by
      rw [hgXv]; exact integral_nonneg fun _ => sq_nonneg _
    have ngY : ∀ s, 0 ≤ gYv s := fun s => by
      rw [hgYv]; exact integral_nonneg fun _ => sq_nonneg _
    have ngZ : ∀ s, 0 ≤ gZv s := fun s => by
      rw [hgZv]; exact integral_nonneg fun _ => sq_nonneg _
    have I0 : ∀ {f : ℝ → ℝ}, (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in Set.Icc 0 T, f s := fun hf =>
      setIntegral_nonneg measurableSet_Icc fun s _ => hf s
    have hres := hC (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P) (∫ s in Set.Icc 0 T, σv s)
      (∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P) (xv T) (∫ s in Set.Icc 0 T, xv s)
      ((∫ s in Set.Icc 0 T, yv s) + ∫ s in Set.Icc 0 T, zv s) (yv 0) (yv T) (gXv T)
      ((∫ s in Set.Icc 0 T, gYv s) + ∫ s in Set.Icc 0 T, gZv s) (∫ s in Set.Icc 0 T, gXv s)
      (integral_nonneg fun _ => sq_nonneg _) (I0 nσ) (integral_nonneg fun _ => sq_nonneg _)
      (nx T) (I0 nx) (add_nonneg (I0 ny) (I0 nz)) (ny 0) (ngX T) (add_nonneg (I0 ngY) (I0 ngZ))
      (I0 ngX) (c1 T hTI) c2 (by have := I0 ny; linarith) c5 c7a c7b
      (by nlinarith [I0 ny, I0 nz, sq_nonneg cGt, sq_nonneg cGz, mul_nonneg (sq_nonneg cGt) (I0 nz),
        mul_nonneg (sq_nonneg cGz) (I0 ny)])
      (fun κ h1 h2 => by have := c8a κ h1; have := c8b κ h2; linarith)
      (fun κ h1 => c8c κ h1) c6
    rw [hxv, hyv, hzv, hσv] at hres
    simp only at hres
    linarith [hres]
  by_cases hA : 0 < β₁ ∧ G.rank = m
  · -- `0 < β₁` and `G^*` injective
    have hrk : G.transpose.rank = m := by rw [Matrix.rank_transpose]; exact hA.2
    obtain ⟨κ₁, hκ₁0, hκ₁⟩ := exists_sq_le_of_injective Gt' (toEuclideanLin_injective_of_rank hrk)
    obtain ⟨κ₂, hκ₂0, hκ₂⟩ := exists_sq_le_of_injective Gz' (leftMul_injective_of_rank hrk)
    obtain ⟨C₁, hC₁0, hC₁⟩ := alg_case_one (κ := max κ₁ κ₂) hT.le heF0 hK₁0 heB0 hcT0 hK₂0
      (sq_nonneg cG) (le_max_of_le_left hκ₁0) hA.1
    refine ⟨Real.exp (K₁ * T) * (4 + K₁ * C₁) + C₁ * (2 + K₃) + 3, by positivity, ?_⟩
    intro Ω _ P _ S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src' hsrc hsrc' X X' Y
      Y' Z Z' h h'
    have hc := hH.monotone.constants
    refine hest Ω P S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src' hsrc hsrc' X X'
      Y Y' Z Z' h h' C₁ hC₁0 (hq Ω P S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src'
        hsrc hsrc' X X' Y Y' Z Z' h h' C₁ ?_)
    intro e0 π eη xT Ix U y0 yT A IG IgX he0 hπ heη hxT hIx hU hy0 hA0 hIG hIgX hF hFI hB hTm
      hAx hgX hIGU hκ hκ' hstar
    refine hC₁ e0 π eη xT Ix U y0 yT A IG IgX (lam * α + (1 - lam)) β₂ he0 hπ heη hU hA0 hIG
      hIgX (by nlinarith [hlam.1, hlam.2, hc.alpha_nonneg]) hc.beta₂_nonneg hF hFI
      (by linarith) hTm hAx hgX ?_ hstar
    refine hκ (max κ₁ κ₂) (fun v => (hκ₁ v).trans ?_) (fun w => (hκ₂ w).trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  by_cases hB : 0 < α ∧ 0 < β₂ ∧ G.rank = n
  · -- `0 < α`, `0 < β₂` and `G` injective
    obtain ⟨κ, hκ0, hκ⟩ := exists_sq_le_of_injective G' (toEuclideanLin_injective_of_rank hB.2.2)
    have hα₀ : 0 < min α 1 := lt_min hB.1 one_pos
    obtain ⟨C₂, hC₂0, hC₂⟩ := alg_case_two (cY := cGt ^ 2 + cGz ^ 2) heB0 hcT0 hK₂0
      (sq_nonneg cG) (by positivity) hκ0 hα₀ hB.2.1
    refine ⟨Real.exp (K₁ * T) * (4 + K₁ * C₂) + C₂ * (2 + K₃) + 3, by positivity, ?_⟩
    intro Ω _ P _ S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src' hsrc hsrc' X X' Y
      Y' Z Z' h h'
    have hc := hH.monotone.constants
    refine hest Ω P S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src' hsrc hsrc' X X'
      Y Y' Z Z' h h' C₂ hC₂0 (hq Ω P S ξ₀ ξ₀' gen hH hξ' hAd hσm hbm hfm hb0 lam hlam src src'
        hsrc hsrc' X X' Y Y' Z Z' h h' C₂ ?_)
    intro e0 π eη xT Ix U y0 yT A IG IgX he0 hπ heη hxT hIx hU hy0 hA0 hIG hIgX hF hFI hB' hTm
      hAx hgX hIGU hκ₁ hκ₂ hstar
    have hαl : min α 1 ≤ lam * α + (1 - lam) := by
      have h1 : lam * min α 1 ≤ lam * α := mul_le_mul_of_nonneg_left (min_le_left _ _) hlam.1
      have h2 : (1 - lam) * min α 1 ≤ (1 - lam) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [hlam.2])
      nlinarith
    exact hC₂ e0 π eη xT Ix U y0 yT A IG IgX (lam * α + (1 - lam)) β₁ he0 hπ heη hU hy0 hA0
      hIG hIgX hαl hc.beta₁_nonneg hB' hTm (hκ₂ κ hκ).1 (hκ₂ κ hκ).2 hIGU hstar
  · -- the conditions of (H.1)(1) on the constants leave no other case
    refine ⟨0, le_rfl, ?_⟩
    intro Ω _ P _ S ξ₀ ξ₀' gen hH
    exfalso
    have hc := hH.monotone.constants
    rcases lt_or_ge m n with hmn | hnm
    · exact hA ⟨hc.beta₁_pos_of_lt hmn, by rw [hc.rank, min_eq_left hmn.le]⟩
    · rcases hnm.lt_or_eq with hnm' | heq
      · exact hB ⟨hc.alpha_pos_of_gt hnm', hc.beta₂_pos_of_gt hnm',
          by rw [hc.rank, min_eq_right hnm'.le]⟩
      · by_cases hb1 : 0 < β₁
        · exact hA ⟨hb1, by rw [hc.rank, heq, min_self]⟩
        · have hb0 : β₁ = 0 := le_antisymm (not_lt.1 hb1) hc.beta₁_nonneg
          exact hB ⟨by linarith [hc.alpha_add_beta₁_pos], by linarith [hc.beta₁_add_beta₂_pos],
            by rw [hc.rank, heq, min_self]⟩

end Main

end Acceptance

end MVFBSDE
