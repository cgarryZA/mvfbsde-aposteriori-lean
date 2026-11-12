/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The scalar core of the proof of Proposition 2.1

The two cases of the proof of Proposition 2.1 of the paper (arXiv v3; Proposition 2.4 of the
journal version) reduce, once the expectations are numbers, to inequalities between real
numbers. Here `ξ, Dg, Σf, Σb, Σσ` are the data terms (the sum `D` of the right-hand side),
`xN = 𝔼|δX_N|²`, `SX = ∑ 𝔼|δX_i|² τ_N`, `SY`, `SZ` the analogous sums, `y0 = 𝔼|δY_0|²`,
`GXN = 𝔼|G δX_N|²`, `SGX = ∑ 𝔼|G δX_i|² τ_N`, `SGY`, `SGZ` the sums with `G^*`, and
`GY0 = 𝔼|G^* δY_0|²`.
The hypothesis `hA` is the real form of Lemma A.2, `hF` the forward estimate of the proof
(`eq:deltaX_stab`) and `hB` the backward estimate (`eq:deltaYZ_stab`).

* `stab_case_one`: the case `β₁ > 0`, `m ≤ n` (`|G^* ·|` is a norm).
* `stab_case_two`: the case `α, β₂ > 0`, `n ≤ m` (`|G ·|` is a norm).
-/

namespace MVFBSDE

/-- **The first case of the proof of Proposition 2.1** (`β₁ > 0`, `|G^* ·|` a norm). With
`ε₃ = β₁/2` in Lemma A.2, the forward estimate and the backward estimate at `i = 0`, small
`ε₁, ε₂` and a small step, `(β₁c/8)(SY + SZ) ≤ (β₁c/8 + ε₁ gy² KB + Kd) D`. -/
theorem stab_case_one {T τ ξ Dg Sf Sb Sσ SX SY SZ xN y0 GXN SGX SGY SGZ GY0 : ℝ}
    {KF KB gx gy β₁ β₂ mα c CA ε₁ ε₂ : ℝ}
    (hT : 0 ≤ T) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hξ : 0 ≤ ξ) (hDg : 0 ≤ Dg) (hSf : 0 ≤ Sf) (hSb : 0 ≤ Sb) (hSσ : 0 ≤ Sσ)
    (hSX : 0 ≤ SX) (hSY : 0 ≤ SY) (hSZ : 0 ≤ SZ) (hxN : 0 ≤ xN)
    (hGXN : 0 ≤ GXN) (hSGX : 0 ≤ SGX)
    (hKF : 0 ≤ KF) (hKB : 0 ≤ KB) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hmα : 0 ≤ mα) (hCA : 0 ≤ CA) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hA : ∀ e₁ e₂ e₃ : ℝ, 0 < e₁ → 0 < e₂ → 0 < e₃ →
      mα * GXN + β₂ * SGX + β₁ * (SGY + SGZ)
        ≤ e₁ * GY0 + 1 / (4 * e₁) * ξ + e₂ * GXN + 1 / (4 * e₂) * Dg + e₂ * SGX
          + e₃ * (SGY + SGZ) + (1 / (4 * e₂) + τ) * Sf + (1 / (4 * e₃) + τ * gx ^ 2) * Sb
          + 1 / (4 * e₃) * Sσ + CA * τ * (SX + SY + SZ))
    (hGXN' : GXN ≤ gx ^ 2 * xN) (hSGX' : SGX ≤ gx ^ 2 * SX) (hGY0 : GY0 ≤ gy ^ 2 * y0)
    (hSGY : c * SY ≤ SGY) (hSGZ : c * SZ ≤ SGZ)
    (hFx : xN ≤ KF * (ξ + SY + SZ + Sb + Sσ)) (hFs : SX ≤ T * (KF * (ξ + SY + SZ + Sb + Sσ)))
    (hB : y0 ≤ KB * (xN + SX + Dg + Sf))
    (h₁ : ε₁ * gy ^ 2 * KB * ((1 + T) * KF) ≤ β₁ * c / 24)
    (h₂ : ε₂ * gx ^ 2 * ((1 + T) * KF) ≤ β₁ * c / 24)
    (h₃ : CA * τ * ((1 + T) * KF) ≤ β₁ * c / 24) (h₄ : CA * τ ≤ β₁ * c / 4) :
    β₁ * c / 8 * (SY + SZ)
      ≤ (β₁ * c / 8 + ε₁ * gy ^ 2 * KB + (1 / (4 * ε₁) + 1 / (4 * ε₂) + 1 + 1 / (2 * β₁)
          + gx ^ 2)) * (ξ + Dg + Sf + Sb + Sσ) := by
  set Kd := 1 / (4 * ε₁) + 1 / (4 * ε₂) + 1 + 1 / (2 * β₁) + gx ^ 2 with hKd
  set D := ξ + Dg + Sf + Sb + Sσ with hD
  set W := SY + SZ with hW
  set Xh := KF * (ξ + SY + SZ + Sb + Sσ) with hXh
  have hA' := hA ε₁ ε₂ (β₁ / 2) hε₁ hε₂ (by positivity)
  have e3 : 1 / (4 * (β₁ / 2)) = 1 / (2 * β₁) := by field_simp; ring
  rw [e3] at hA'
  -- nonnegativity of the dropped terms
  have d1 : 0 ≤ mα * GXN := mul_nonneg hmα hGXN
  have d2 : 0 ≤ β₂ * SGX := mul_nonneg hβ₂ hSGX
  -- the norm equivalence on the left
  have l1 : β₁ * (c * SY) ≤ β₁ * SGY := mul_le_mul_of_nonneg_left hSGY hβ₁.le
  have l2 : β₁ * (c * SZ) ≤ β₁ * SGZ := mul_le_mul_of_nonneg_left hSGZ hβ₁.le
  -- the terms in `δY_0` and `δX`
  have r1 : ε₁ * GY0 ≤ ε₁ * (gy ^ 2 * y0) := mul_le_mul_of_nonneg_left hGY0 hε₁.le
  have r1' : ε₁ * (gy ^ 2 * y0) ≤ ε₁ * gy ^ 2 * (KB * (xN + SX + Dg + Sf)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hB (by positivity)
  have r2 : ε₂ * GXN ≤ ε₂ * (gx ^ 2 * xN) := mul_le_mul_of_nonneg_left hGXN' hε₂.le
  have r3 : ε₂ * SGX ≤ ε₂ * (gx ^ 2 * SX) := mul_le_mul_of_nonneg_left hSGX' hε₂.le
  -- the data terms
  have q1 : 1 / (4 * ε₁) * ξ ≤ Kd * ξ := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 1 / (4 * ε₂) := by positivity
    have : 0 ≤ 1 / (2 * β₁) := by positivity
    have : 0 ≤ gx ^ 2 := by positivity
    linarith) hξ
  have q2 : 1 / (4 * ε₂) * Dg ≤ Kd * Dg := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 1 / (4 * ε₁) := by positivity
    have : 0 ≤ 1 / (2 * β₁) := by positivity
    have : 0 ≤ gx ^ 2 := by positivity
    linarith) hDg
  have q3 : (1 / (4 * ε₂) + τ) * Sf ≤ Kd * Sf := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 1 / (4 * ε₁) := by positivity
    have : 0 ≤ 1 / (2 * β₁) := by positivity
    have : 0 ≤ gx ^ 2 := by positivity
    linarith) hSf
  have q4 : (1 / (2 * β₁) + τ * gx ^ 2) * Sb ≤ Kd * Sb := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 1 / (4 * ε₁) := by positivity
    have : 0 ≤ 1 / (4 * ε₂) := by positivity
    have : τ * gx ^ 2 ≤ gx ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hτ1 (sq_nonneg gx); rwa [one_mul] at h
    linarith) hSb
  have q5 : 1 / (2 * β₁) * Sσ ≤ Kd * Sσ := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 1 / (4 * ε₁) := by positivity
    have : 0 ≤ 1 / (4 * ε₂) := by positivity
    have : 0 ≤ gx ^ 2 := by positivity
    linarith) hSσ
  -- the `τ²` term
  have t1 : CA * τ * W ≤ β₁ * c / 4 * W := mul_le_mul_of_nonneg_right h₄ (by positivity)
  -- the forward estimate in `xN + SX`
  have hQ : xN + SX ≤ (1 + T) * Xh := by
    have : (1 + T) * Xh = Xh + T * Xh := by ring
    linarith
  have hQ0 : 0 ≤ xN + SX := by positivity
  have hXh : Xh ≤ KF * D + KF * W := by
    have : ξ + SY + SZ + Sb + Sσ ≤ D + W := by simp only [hD, hW]; linarith
    calc Xh = KF * (ξ + SY + SZ + Sb + Sσ) := rfl
      _ ≤ KF * (D + W) := mul_le_mul_of_nonneg_left this hKF
      _ = KF * D + KF * W := by ring
  set q := ε₁ * gy ^ 2 * KB + ε₂ * gx ^ 2 + CA * τ with hq
  have hq0 : 0 ≤ q := by positivity
  have hqQ : q * (xN + SX) ≤ q * ((1 + T) * (KF * D + KF * W)) := by
    apply mul_le_mul_of_nonneg_left _ hq0
    calc xN + SX ≤ (1 + T) * Xh := hQ
      _ ≤ (1 + T) * (KF * D + KF * W) := mul_le_mul_of_nonneg_left hXh (by linarith)
  have hqc : q * ((1 + T) * KF) ≤ β₁ * c / 8 := by
    have : q * ((1 + T) * KF) = ε₁ * gy ^ 2 * KB * ((1 + T) * KF)
        + ε₂ * gx ^ 2 * ((1 + T) * KF) + CA * τ * ((1 + T) * KF) := by ring
    linarith
  have hD0 : 0 ≤ D := by positivity
  have hW0 : 0 ≤ W := by positivity
  have s1 : q * ((1 + T) * KF) * D ≤ β₁ * c / 8 * D := mul_le_mul_of_nonneg_right hqc hD0
  have s2 : q * ((1 + T) * KF) * W ≤ β₁ * c / 8 * W := mul_le_mul_of_nonneg_right hqc hW0
  have hDy : Dg + Sf ≤ D := by simp only [hD]; linarith
  have s3 : ε₁ * gy ^ 2 * KB * (Dg + Sf) ≤ ε₁ * gy ^ 2 * KB * D :=
    mul_le_mul_of_nonneg_left hDy (by positivity)
  have hτSX : CA * τ * SX ≤ CA * τ * (xN + SX) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- combine
  have hmain : β₁ * c / 2 * W
      ≤ q * (xN + SX) + ε₁ * gy ^ 2 * KB * (Dg + Sf) + CA * τ * W + Kd * D := by
    have : β₁ * c / 2 * W = β₁ * (c * SY) + β₁ * (c * SZ) - β₁ / 2 * (c * SY + c * SZ) := by
      simp only [hW]; ring
    have eD : Kd * D = Kd * ξ + Kd * Dg + Kd * Sf + Kd * Sb + Kd * Sσ := by
      simp only [hD]; ring
    have eW : CA * τ * W = CA * τ * SY + CA * τ * SZ := by simp only [hW]; ring
    linarith
  have : q * ((1 + T) * (KF * D + KF * W))
      = q * ((1 + T) * KF) * D + q * ((1 + T) * KF) * W := by ring
  linarith

/-- **The second case of the proof of Proposition 2.1** (`α, β₂ > 0`, `|G ·|` a norm). With
`ε₂ = m₀/2`, `m₀ = min(1, α, β₂)`, in Lemma A.2, the backward estimate, small `ε₁, ε₃` and a small
step, `(m₀c/4)(xN + SX) ≤ (m₀c/4 + Kd) D`. -/
theorem stab_case_two {T τ ξ Dg Sf Sb Sσ SX SY SZ xN y0 GXN SGX SGY SGZ GY0 : ℝ}
    {KB gx gy gz β₁ β₂ mα m₀ c CA ε₁ ε₃ : ℝ}
    (hT : 0 ≤ T) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hξ : 0 ≤ ξ) (hDg : 0 ≤ Dg) (hSf : 0 ≤ Sf) (hSb : 0 ≤ Sb) (hSσ : 0 ≤ Sσ)
    (hSX : 0 ≤ SX) (hSZ : 0 ≤ SZ) (hxN : 0 ≤ xN)
    (hSGY0 : 0 ≤ SGY) (hSGZ0 : 0 ≤ SGZ)
    (hKB : 0 ≤ KB) (hβ₁ : 0 ≤ β₁)
    (hm₀ : 0 < m₀) (hmα : m₀ ≤ mα) (hmβ : m₀ ≤ β₂) (hc : 0 < c) (hCA : 0 ≤ CA)
    (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃)
    (hA : ∀ e₁ e₂ e₃ : ℝ, 0 < e₁ → 0 < e₂ → 0 < e₃ →
      mα * GXN + β₂ * SGX + β₁ * (SGY + SGZ)
        ≤ e₁ * GY0 + 1 / (4 * e₁) * ξ + e₂ * GXN + 1 / (4 * e₂) * Dg + e₂ * SGX
          + e₃ * (SGY + SGZ) + (1 / (4 * e₂) + τ) * Sf + (1 / (4 * e₃) + τ * gx ^ 2) * Sb
          + 1 / (4 * e₃) * Sσ + CA * τ * (SX + SY + SZ))
    (hGXN : c * xN ≤ GXN) (hSGX : c * SX ≤ SGX) (hGY0 : GY0 ≤ gy ^ 2 * y0)
    (hSGY : SGY ≤ gy ^ 2 * SY) (hSGZ : SGZ ≤ gz ^ 2 * SZ)
    (hBy : y0 ≤ KB * (xN + SX + Dg + Sf)) (hBs : SY ≤ T * (KB * (xN + SX + Dg + Sf)))
    (hBz : SZ ≤ KB * (xN + SX + Dg + Sf))
    (h₁ : ε₁ * gy ^ 2 * KB ≤ m₀ * c / 12)
    (h₂ : ε₃ * (gy ^ 2 + gz ^ 2) * ((1 + T) * KB) ≤ m₀ * c / 12)
    (h₃ : CA * τ * ((1 + T) * KB + 1) ≤ m₀ * c / 12) :
    m₀ * c / 4 * (xN + SX)
      ≤ (m₀ * c / 4 + (1 / (4 * ε₁) + 1 / m₀ + 1 + 1 / (2 * ε₃) + gx ^ 2))
        * (ξ + Dg + Sf + Sb + Sσ) := by
  set Kd := 1 / (4 * ε₁) + 1 / m₀ + 1 + 1 / (2 * ε₃) + gx ^ 2 with hKd
  set D := ξ + Dg + Sf + Sb + Sσ with hD
  set Q := xN + SX with hQ
  set B := KB * (Q + Dg + Sf) with hB
  have hA' := hA ε₁ (m₀ / 2) ε₃ hε₁ (by positivity) hε₃
  have e2 : 1 / (4 * (m₀ / 2)) = 1 / (2 * m₀) := by field_simp; ring
  rw [e2] at hA'
  have hc0 : 0 ≤ GXN := le_trans (by positivity) hGXN
  have hc1 : 0 ≤ SGX := le_trans (by positivity) hSGX
  -- the left side
  have l1 : m₀ * GXN ≤ mα * GXN := mul_le_mul_of_nonneg_right hmα hc0
  have l2 : m₀ * SGX ≤ β₂ * SGX := mul_le_mul_of_nonneg_right hmβ hc1
  have l3 : 0 ≤ β₁ * (SGY + SGZ) := by positivity
  have l4 : m₀ / 2 * (c * xN) ≤ m₀ / 2 * GXN := mul_le_mul_of_nonneg_left hGXN (by positivity)
  have l5 : m₀ / 2 * (c * SX) ≤ m₀ / 2 * SGX := mul_le_mul_of_nonneg_left hSGX (by positivity)
  -- the right side
  have r1 : ε₁ * GY0 ≤ ε₁ * gy ^ 2 * B := by
    calc ε₁ * GY0 ≤ ε₁ * (gy ^ 2 * y0) := mul_le_mul_of_nonneg_left hGY0 hε₁.le
      _ ≤ ε₁ * (gy ^ 2 * B) := by gcongr
      _ = ε₁ * gy ^ 2 * B := by ring
  have hB0 : 0 ≤ B := le_trans hSZ hBz
  have r2 : ε₃ * (SGY + SGZ) ≤ ε₃ * (gy ^ 2 + gz ^ 2) * ((1 + T) * B) := by
    have : SGY + SGZ ≤ (gy ^ 2 + gz ^ 2) * ((1 + T) * B) := by
      have a1 : gy ^ 2 * SY ≤ gy ^ 2 * (T * B) := mul_le_mul_of_nonneg_left hBs (by positivity)
      have a2 : gz ^ 2 * SZ ≤ gz ^ 2 * B := mul_le_mul_of_nonneg_left hBz (by positivity)
      have a3 : 0 ≤ gy ^ 2 * B := by positivity
      have a4 : 0 ≤ gz ^ 2 * (T * B) := by positivity
      linarith
    calc ε₃ * (SGY + SGZ) ≤ ε₃ * ((gy ^ 2 + gz ^ 2) * ((1 + T) * B)) :=
          mul_le_mul_of_nonneg_left this hε₃.le
      _ = _ := by ring
  have r3 : CA * τ * (SX + SY + SZ) ≤ CA * τ * ((1 + T) * B + Q) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : SY + SZ ≤ (1 + T) * B := by linarith
    simp only [hQ]; linarith
  -- the data terms
  have k0 : 0 ≤ 1 / (4 * ε₁) := by positivity
  have k1 : 0 ≤ 1 / m₀ := by positivity
  have k2 : 0 ≤ 1 / (2 * ε₃) := by positivity
  have k3 : 0 ≤ gx ^ 2 := by positivity
  have k4 : 1 / (2 * m₀) ≤ 1 / m₀ := by
    rw [div_le_div_iff₀ (by positivity) hm₀]; linarith
  have k5 : 1 / (4 * ε₃) ≤ 1 / (2 * ε₃) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have k6 : τ * gx ^ 2 ≤ gx ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hτ1 (sq_nonneg gx); rwa [one_mul] at h
  have q1 : 1 / (4 * ε₁) * ξ ≤ Kd * ξ := mul_le_mul_of_nonneg_right (by linarith) hξ
  have q2 : 1 / (2 * m₀) * Dg ≤ Kd * Dg := mul_le_mul_of_nonneg_right (by linarith) hDg
  have q3 : (1 / (2 * m₀) + τ) * Sf ≤ Kd * Sf := mul_le_mul_of_nonneg_right (by linarith) hSf
  have q4 : (1 / (4 * ε₃) + τ * gx ^ 2) * Sb ≤ Kd * Sb :=
    mul_le_mul_of_nonneg_right (by linarith) hSb
  have q5 : 1 / (4 * ε₃) * Sσ ≤ Kd * Sσ := mul_le_mul_of_nonneg_right (by linarith) hSσ
  -- the coefficients
  have hBQ : B = KB * Q + KB * (Dg + Sf) := by simp only [hB]; ring
  have hDy : Dg + Sf ≤ D := by simp only [hD]; linarith
  have hQ0 : 0 ≤ Q := by positivity
  have hD0 : 0 ≤ D := by positivity
  set a := ε₁ * gy ^ 2 with ha
  set b := ε₃ * (gy ^ 2 + gz ^ 2) with hb
  set e := CA * τ with he
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have he0 : 0 ≤ e := by positivity
  have c1 : a * B ≤ a * KB * Q + a * KB * D := by
    rw [hBQ]
    have := mul_le_mul_of_nonneg_left hDy (show 0 ≤ a * KB by positivity)
    linarith
  have c2 : b * ((1 + T) * B) ≤ b * ((1 + T) * KB) * Q + b * ((1 + T) * KB) * D := by
    rw [hBQ]
    have := mul_le_mul_of_nonneg_left hDy (show 0 ≤ b * ((1 + T) * KB) by positivity)
    linarith
  have c3 : e * ((1 + T) * B + Q) ≤ e * ((1 + T) * KB + 1) * Q + e * ((1 + T) * KB + 1) * D := by
    rw [hBQ]
    have := mul_le_mul_of_nonneg_left hDy (show 0 ≤ e * ((1 + T) * KB) by positivity)
    have := mul_nonneg he0 hD0
    have := mul_le_mul_of_nonneg_left hDy he0
    linarith
  have s1 := mul_le_mul_of_nonneg_right h₁ hQ0
  have s2 := mul_le_mul_of_nonneg_right h₂ hQ0
  have s3 := mul_le_mul_of_nonneg_right h₃ hQ0
  have s4 := mul_le_mul_of_nonneg_right h₁ hD0
  have s5 := mul_le_mul_of_nonneg_right h₂ hD0
  have s6 := mul_le_mul_of_nonneg_right h₃ hD0
  have hQc : m₀ / 2 * (c * xN) + m₀ / 2 * (c * SX) = m₀ * c / 2 * Q := by
    simp only [hQ]; ring
  have eD : Kd * D = Kd * ξ + Kd * Dg + Kd * Sf + Kd * Sb + Kd * Sσ := by
    simp only [hD]; ring
  linarith

end MVFBSDE
