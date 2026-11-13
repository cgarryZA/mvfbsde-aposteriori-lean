/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.Hybrid
import MVFBSDEContinuous.Examples5.GridError

/-!
# Comparing two squared errors through the distance of their references

Elementary inequalities behind the corrected rate of (5.5) of the paper (arXiv v3,
lines 3478–3492). If `a = 𝔼|u + v|²` and `b = 𝔼|u|²` with `𝔼|v|² ≤ ε²`, then
`a ≤ b + 2ε √b + 4ε²` (the triangle inequality in `L²`, written through the weighted inequality
`(u + v)² ≤ (1 + λ) u² + (1 + 1/λ) v²`, which needs no measurability of `u`); the same holds for
maxima over the grid, and a common term (the control sum) does not change it.

* `meanSq_add_weighted_le`: `𝔼|u + v|² ≤ (1 + λ) 𝔼|u|² + (1 + 1/λ) 𝔼|v|²` for `λ > 0`.
* `le_add_of_weighted`: from the weighted inequalities for every `λ > 0`,
  `a ≤ b + 2ε b^{1/2} + 4ε²`.
* `iSup_add_le_of_weighted`: for maxima over `Fin (n + 1)` with a common added term `S`, both
  `A + S ≤ B + S + r` and `B + S ≤ A + S + r` with `r = 2ε (B + S)^{1/2} + 8ε²`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

lemma sq_add_le_weighted (u v : ℝ) {l : ℝ} (hl : 0 < l) :
    (u + v) ^ 2 ≤ (1 + l) * u ^ 2 + (1 + 1 / l) * v ^ 2 := by
  have hl' : 0 < 1 / l := by positivity
  have e : l * u ^ 2 + 1 / l * v ^ 2 - 2 * u * v = 1 / l * (l * u - v) ^ 2 := by
    field_simp
    ring
  have := mul_nonneg hl'.le (sq_nonneg (l * u - v))
  nlinarith

lemma enorm_sq_eq_ofReal' (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `𝔼|u + v|² ≤ (1 + λ) 𝔼|u|² + (1 + 1/λ) 𝔼|v|²` for `λ > 0`, `v` measurable. -/
lemma meanSq_add_weighted_le (P : Measure Ω) (u v : Ω → ℝ) (hv : AEMeasurable v P) {l : ℝ}
    (hl : 0 < l) :
    meanSq P (fun ω => u ω + v ω) ≤ ENNReal.ofReal (1 + l) * meanSq P u
      + ENNReal.ofReal (1 + 1 / l) * meanSq P v := by
  unfold meanSq
  calc ∫⁻ ω, ‖u ω + v ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (1 + l) * ‖u ω‖ₑ ^ 2
          + ENNReal.ofReal (1 + 1 / l) * ‖v ω‖ₑ ^ 2 ∂P := by
        refine lintegral_mono fun ω => ?_
        simp only [enorm_sq_eq_ofReal']
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_add_le_weighted _ _ hl)
    _ = _ := by
        rw [lintegral_add_right' _ ((hv.enorm.pow_const 2).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The weighted inequality for a pair of components with the same `λ`. -/
lemma meanSq_add_two_weighted_le (P : Measure Ω) (u v u' v' : Ω → ℝ) (hv : AEMeasurable v P)
    (hv' : AEMeasurable v' P) {l : ℝ} (hl : 0 < l) :
    meanSq P (fun ω => u ω + v ω) + meanSq P (fun ω => u' ω + v' ω)
      ≤ ENNReal.ofReal (1 + l) * (meanSq P u + meanSq P u')
        + ENNReal.ofReal (1 + 1 / l) * (meanSq P v + meanSq P v') := by
  calc _ ≤ (ENNReal.ofReal (1 + l) * meanSq P u + ENNReal.ofReal (1 + 1 / l) * meanSq P v)
        + (ENNReal.ofReal (1 + l) * meanSq P u' + ENNReal.ofReal (1 + 1 / l) * meanSq P v') :=
        add_le_add (meanSq_add_weighted_le P u v hv hl) (meanSq_add_weighted_le P u' v' hv' hl)
    _ = _ := by ring

lemma ofReal_rpow_half {β : ℝ} (hβ : 0 ≤ β) :
    ENNReal.ofReal β ^ (1 / 2 : ℝ) = ENNReal.ofReal √β := by
  rw [ENNReal.ofReal_rpow_of_nonneg hβ (by norm_num), ← Real.sqrt_eq_rpow]

/-- From `a ≤ (1 + λ) b + (1 + 1/λ) e` for every `λ > 0`, `b < ∞` and `e ≤ ε²`:
`a ≤ b + 2ε b^{1/2} + 4ε²`. -/
lemma le_add_of_weighted {a b e : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) (hb : b ≠ ⊤)
    (he : e ≤ ENNReal.ofReal (ε ^ 2))
    (h : ∀ l : ℝ, 0 < l → a ≤ ENNReal.ofReal (1 + l) * b + ENNReal.ofReal (1 + 1 / l) * e) :
    a ≤ b + ENNReal.ofReal (2 * ε) * b ^ (1 / 2 : ℝ) + ENNReal.ofReal (4 * ε ^ 2) := by
  obtain ⟨β, hβ0, rfl⟩ : ∃ β : ℝ, 0 ≤ β ∧ b = ENNReal.ofReal β :=
    ⟨b.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hb).symm⟩
  set r := √(β + ε ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = β + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hsb := Real.sq_sqrt hβ0
  have hsb0 := Real.sqrt_nonneg β
  have hrle : r ≤ √β + ε := by nlinarith
  have hl : 0 < ε / r := div_pos hε hr0
  have key : (1 + ε / r) * β + (1 + 1 / (ε / r)) * ε ^ 2 ≤ β + 2 * ε * √β + 4 * ε ^ 2 := by
    have e1 : (1 + 1 / (ε / r)) * ε ^ 2 = ε ^ 2 + ε * r := by
      field_simp
    have e2 : (1 + ε / r) * β = β + ε * (β / r) := by ring
    have hβr : β / r ≤ r := by rw [div_le_iff₀ hr0]; nlinarith
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hβr hε.le, mul_le_mul_of_nonneg_left hrle hε.le]
  refine (h _ hl).trans ?_
  rw [ofReal_rpow_half hβ0]
  calc ENNReal.ofReal (1 + ε / r) * ENNReal.ofReal β + ENNReal.ofReal (1 + 1 / (ε / r)) * e
      ≤ ENNReal.ofReal (1 + ε / r) * ENNReal.ofReal β
          + ENNReal.ofReal (1 + 1 / (ε / r)) * ENNReal.ofReal (ε ^ 2) := by gcongr
    _ = ENNReal.ofReal ((1 + ε / r) * β + (1 + 1 / (ε / r)) * ε ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (β + 2 * ε * √β + 4 * ε ^ 2) := ENNReal.ofReal_le_ofReal key
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hβ0 (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- From `a ≤ B + 2ε B^{1/2} + 4ε²` with `B < ∞`: `a^{1/2} ≤ B^{1/2} + 2ε`. -/
lemma rpow_half_le_of {a B : ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε) (hB : B ≠ ⊤)
    (h : a ≤ B + ENNReal.ofReal (2 * ε) * B ^ (1 / 2 : ℝ) + ENNReal.ofReal (4 * ε ^ 2)) :
    a ^ (1 / 2 : ℝ) ≤ B ^ (1 / 2 : ℝ) + ENNReal.ofReal (2 * ε) := by
  obtain ⟨β, hβ0, rfl⟩ : ∃ β : ℝ, 0 ≤ β ∧ B = ENNReal.ofReal β :=
    ⟨B.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hB).symm⟩
  rw [ofReal_rpow_half hβ0] at h ⊢
  have hsb := Real.sq_sqrt hβ0
  have hsb0 := Real.sqrt_nonneg β
  have h' : a ≤ ENNReal.ofReal ((√β + 2 * ε) ^ 2) := by
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hβ0 (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc a ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((√β + 2 * ε) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h' (by norm_num)
    _ = ENNReal.ofReal (√β + 2 * ε) := by
        rw [ofReal_rpow_half (by positivity), Real.sqrt_sq (by positivity)]
    _ = _ := ENNReal.ofReal_add hsb0 (by positivity)

/-- Two families `a_i`, `b_i` of squared errors on `Fin (n + 1)` that are each within the
weighted distance `e_i ≤ ε²` of the other: with a common added term `S`, the maxima satisfy
`max a + S ≤ max b + S + r` and `max b + S ≤ max a + S + r`, `r = 2ε (max b + S)^{1/2} + 8ε²`. -/
lemma iSup_add_le_of_weighted {n : ℕ} {a b e : Fin (n + 1) → ℝ≥0∞} {S : ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) (he : ∀ i, e i ≤ ENNReal.ofReal (ε ^ 2))
    (hab : ∀ i, ∀ l : ℝ, 0 < l →
      a i ≤ ENNReal.ofReal (1 + l) * b i + ENNReal.ofReal (1 + 1 / l) * e i)
    (hba : ∀ i, ∀ l : ℝ, 0 < l →
      b i ≤ ENNReal.ofReal (1 + l) * a i + ENNReal.ofReal (1 + 1 / l) * e i) :
    (⨆ i, a i) + S ≤ (⨆ i, b i) + S + (ENNReal.ofReal (2 * ε) * ((⨆ i, b i) + S) ^ (1 / 2 : ℝ)
        + ENNReal.ofReal (8 * ε ^ 2)) ∧
      (⨆ i, b i) + S ≤ (⨆ i, a i) + S + (ENNReal.ofReal (2 * ε) * ((⨆ i, b i) + S) ^ (1 / 2 : ℝ)
        + ENNReal.ofReal (8 * ε ^ 2)) := by
  set B := ⨆ i, b i with hBdef
  set A := ⨆ i, a i with hAdef
  set r := ENNReal.ofReal (2 * ε) * (B + S) ^ (1 / 2 : ℝ) + ENNReal.ofReal (8 * ε ^ 2) with hr
  by_cases htop : B + S = ⊤
  · have hr' : r = ⊤ := by
      have h2 : ENNReal.ofReal (2 * ε) ≠ 0 := by simp; linarith
      rw [hr, htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ENNReal.mul_top h2, top_add]
    simp [hr']
  have hB : B ≠ ⊤ := fun h => htop (by rw [h, top_add])
  have hbi : ∀ i, b i ≠ ⊤ := fun i => ne_top_of_le_ne_top hB (le_iSup b i)
  have hε0 := hε.le
  have hhalf : B ^ (1 / 2 : ℝ) ≤ (B + S) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow le_self_add (by norm_num)
  -- each `a i` is below `Q = B + 2ε B^{1/2} + 4ε²`
  set Q := B + ENNReal.ofReal (2 * ε) * B ^ (1 / 2 : ℝ) + ENNReal.ofReal (4 * ε ^ 2) with hQ
  have hai : ∀ i, a i ≤ Q := fun i => by
    refine (le_add_of_weighted hε (hbi i) (he i) (hab i)).trans ?_
    exact add_le_add (add_le_add (le_iSup b i)
      (mul_le_mul_right (ENNReal.rpow_le_rpow (le_iSup b i) (by norm_num)) _)) le_rfl
  have hA : A ≤ Q := iSup_le hai
  have hQtop : Q ≠ ⊤ := by
    simp only [hQ, ne_eq, ENNReal.add_eq_top, hB, ENNReal.ofReal_ne_top, false_or, or_false]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB)
  refine ⟨?_, ?_⟩
  · calc A + S ≤ Q + S := by gcongr
      _ = B + S + (ENNReal.ofReal (2 * ε) * B ^ (1 / 2 : ℝ) + ENNReal.ofReal (4 * ε ^ 2)) := by
          rw [hQ]; ring
      _ ≤ B + S + r := by
          rw [hr]
          gcongr
          norm_num
  · have hbi' : ∀ i, b i ≤ A + ENNReal.ofReal (2 * ε) * B ^ (1 / 2 : ℝ)
        + ENNReal.ofReal (8 * ε ^ 2) := fun i => by
      have hai_top : a i ≠ ⊤ := ne_top_of_le_ne_top hQtop (hai i)
      have h1 := le_add_of_weighted hε hai_top (he i) (hba i)
      have h2 : a i ^ (1 / 2 : ℝ) ≤ B ^ (1 / 2 : ℝ) + ENNReal.ofReal (2 * ε) :=
        rpow_half_le_of hε0 hB (hai i)
      have h3 : a i ≤ A := le_iSup a i
      calc b i ≤ a i + ENNReal.ofReal (2 * ε) * a i ^ (1 / 2 : ℝ) + ENNReal.ofReal (4 * ε ^ 2) :=
            h1
        _ ≤ A + ENNReal.ofReal (2 * ε) * (B ^ (1 / 2 : ℝ) + ENNReal.ofReal (2 * ε))
            + ENNReal.ofReal (4 * ε ^ 2) := by gcongr
        _ = A + ENNReal.ofReal (2 * ε) * B ^ (1 / 2 : ℝ)
            + (ENNReal.ofReal (2 * ε) * ENNReal.ofReal (2 * ε) + ENNReal.ofReal (4 * ε ^ 2)) := by
            ring
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            congr 2
            ring
    calc B + S ≤ A + ENNReal.ofReal (2 * ε) * B ^ (1 / 2 : ℝ) + ENNReal.ofReal (8 * ε ^ 2) + S := by
          exact add_le_add (iSup_le hbi') le_rfl
      _ = A + S + (ENNReal.ofReal (2 * ε) * B ^ (1 / 2 : ℝ) + ENNReal.ofReal (8 * ε ^ 2)) := by
          ring
      _ ≤ A + S + r := by rw [hr]; gcongr

end MVFBSDE
