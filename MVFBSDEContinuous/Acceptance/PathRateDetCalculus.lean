/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two identities for iterated integrals on `[0, 1]`

For `q` continuous on `[0, 1]`, with `Q(r) = ∫_0^r q`:

* `pd_integral_primitive`: `∫_0^x Q(r) dr = ∫_0^x (x - v) q(v) dv` for `x ∈ [0, 1]`;
* `pd_integral_primitive_min`: `∫_0^1 Q(r ∧ u) dr = ∫_0^u (1 - v) q(v) dv` for `u ∈ [0, 1]`.
-/

noncomputable section

open MeasureTheory Set intervalIntegral

namespace MVFBSDE.Acceptance

variable {q : ℝ → ℝ}

lemma pd_intervalIntegrable (hq : ContinuousOn q (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable q volume a b :=
  (hq.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma pd_continuousOn_primitive (hq : ContinuousOn q (Icc 0 1)) :
    ContinuousOn (fun r => ∫ v in (0 : ℝ)..r, q v) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
    (b := 1) (f := q) (by rw [uIcc_of_le zero_le_one]; exact hq.integrableOn_Icc)
  rwa [uIcc_of_le zero_le_one] at h

/-- `∫_0^x (∫_0^r q) dr = ∫_0^x (x - v) q(v) dv` for `q` continuous on `[0, 1]`, `x ∈ [0, 1]`. -/
theorem pd_integral_primitive (hq : ContinuousOn q (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..x, (∫ v in (0 : ℝ)..r, q v) = ∫ v in (0 : ℝ)..x, (x - v) * q v := by
  have hsub : uIcc 0 x ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx
  have hQ : ContinuousOn (fun r => ∫ v in (0 : ℝ)..r, q v) (uIcc 0 x) :=
    (pd_continuousOn_primitive hq).mono hsub
  have hder : ∀ r ∈ Ioo (min 0 x) (max 0 x),
      HasDerivAt (fun r => ∫ v in (0 : ℝ)..r, q v) (q r) r := by
    intro r hr
    rw [min_eq_left hx.1, max_eq_right hx.1] at hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le hx.2⟩
    refine intervalIntegral.integral_hasDerivAt_right
      (pd_intervalIntegrable hq ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hr1))
      ((hq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr1)
      (hq.continuousAt (Icc_mem_nhds hr1.1 hr1.2))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := x)
    (u := fun r => ∫ v in (0 : ℝ)..r, q v) (v := fun r => r - x) (u' := q) (v' := fun _ => 1)
    hQ (by fun_prop) hder (fun r _ => (hasDerivAt_id r).sub_const x)
    ((hq.mono hsub).intervalIntegrable) intervalIntegrable_const
  simp only [mul_one, sub_self, mul_zero, intervalIntegral.integral_same, zero_mul,
    zero_sub] at h
  rw [h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun v _ => ?_
  ring

/-- `∫_0^1 Q(r ∧ u) dr = ∫_0^u (1 - v) q(v) dv` for `q` continuous on `[0, 1]`, `u ∈ [0, 1]`,
with `Q(r) = ∫_0^r q`. -/
theorem pd_integral_primitive_min (hq : ContinuousOn q (Icc 0 1)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(min r u), q v)
      = ∫ v in (0 : ℝ)..u, (1 - v) * q v := by
  set Q : ℝ → ℝ := fun r => ∫ v in (0 : ℝ)..r, q v with hQdef
  have hQc := pd_continuousOn_primitive hq
  have hc : ContinuousOn (fun r => Q (min r u)) (Icc 0 1) := by
    refine hQc.comp (continuous_id.min continuous_const).continuousOn fun r hr =>
      ⟨le_min hr.1 hu.1, (min_le_right _ _).trans hu.2⟩
  have hint : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun r => Q (min r u)) volume a b := fun a b ha hb =>
    (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := u) (hint 0 u h01 hu)
    (hint u 1 hu h11)]
  have e1 : ∫ r in (0 : ℝ)..u, Q (min r u) = ∫ r in (0 : ℝ)..u, Q r :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hu.1] at hr
      simp only [min_eq_left hr.2]
  have e2 : ∫ r in u..1, Q (min r u) = ∫ _ in u..1, Q u :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hu.2] at hr
      simp only [min_eq_right hr.1]
  rw [e1, e2, hQdef, pd_integral_primitive hq hu, intervalIntegral.integral_const, smul_eq_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  · exact ((continuous_const.sub continuous_id).continuousOn.mul
      (hq.mono (uIcc_subset_Icc h01 hu))).intervalIntegrable
  · exact ((hq.mono (uIcc_subset_Icc h01 hu)).intervalIntegrable).const_mul _

end MVFBSDE.Acceptance
