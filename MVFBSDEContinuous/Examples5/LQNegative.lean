/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQSolutionRate
import MVFBSDEContinuous.Examples5.LQGeneralODE

/-!
# A solution of (5.1) with a negative terminal cost

At `x_0 = T = c_α = 1`, `c_x = 16`, `h̄ = 6`, `c_g = -4` (so `c_g = -c_α √(c_x/c_α)`), the function
`η` of (5.2) is the constant `-4` and has no pole, while the mean problem
`p' = -m`, `m' = -(16 p + 6 m)`, `p_0 = 1`, `m_1 = -4 p_1` (arXiv v3, lines 3323–3334) has the
solution `p_t = A e^{2t} + B e^{-8t}`, `m_t = -2A e^{2t} + 8B e^{-8t}` with
`B = 1/(1 - 6e^{-10})`, `A = -6 e^{-10} B`. Then `p_1 = -5 B e^{-8} < 0` and
`m_1 = 20 B e^{-8} > 0`.

* `lqnP`, `lqnM`: the means; `lqnM_one_pos`: `m_1 > 0`.
* `lqnSolution_solves`: the solution of (5.1) of `lqgSolution_solves` with `k = -4`.
* `lqEta_neg_four`: `η ≡ -4`.
-/

noncomputable section

open MeasureTheory Real

namespace MVFBSDE

/-- The constant `B = 1/(1 - 6e^{-10})`. -/
def lqnB : ℝ := 1 / (1 - 6 * exp (-10))

/-- The constant `A = -6 e^{-10} B`. -/
def lqnA : ℝ := -6 * exp (-10) * lqnB

/-- The mean `p_t = A e^{2t} + B e^{-8t}` of the forward component. -/
def lqnP (t : ℝ) : ℝ := lqnA * exp (2 * t) + lqnB * exp (-8 * t)

/-- The mean `m_t = -2A e^{2t} + 8B e^{-8t}` of the backward component. -/
def lqnM (t : ℝ) : ℝ := -2 * lqnA * exp (2 * t) + 8 * lqnB * exp (-8 * t)

lemma six_exp_neg_ten_lt_one : 6 * exp (-10) < 1 := by
  have h := Real.add_one_le_exp 10
  have h2 : exp (-10) * exp 10 = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp (-10) := exp_pos _
  nlinarith

lemma lqnB_pos : 0 < lqnB := div_pos one_pos (by linarith [six_exp_neg_ten_lt_one])

lemma lqnA_add_lqnB : lqnA + lqnB = 1 := by
  have hne : 1 - 6 * exp (-10) ≠ 0 := by linarith [six_exp_neg_ten_lt_one]
  unfold lqnA lqnB
  field_simp
  ring

lemma continuous_lqnP : Continuous lqnP := by unfold lqnP; fun_prop

lemma continuous_lqnM : Continuous lqnM := by unfold lqnM; fun_prop

lemma hasDerivAt_lqnP (t : ℝ) : HasDerivAt lqnP (-lqnM t) t := by
  have h1 := ((hasDerivAt_id t).const_mul 2).exp.const_mul lqnA
  have h2 := ((hasDerivAt_id t).const_mul (-8)).exp.const_mul lqnB
  refine (h1.add h2).congr_deriv ?_
  simp only [lqnM, id]; ring

lemma hasDerivAt_lqnM (t : ℝ) : HasDerivAt lqnM (-(16 * lqnP t + 6 * lqnM t)) t := by
  have h1 := ((hasDerivAt_id t).const_mul 2).exp.const_mul (-2 * lqnA)
  have h2 := ((hasDerivAt_id t).const_mul (-8)).exp.const_mul (8 * lqnB)
  refine (h1.add h2).congr_deriv ?_
  simp only [lqnM, lqnP, id]; ring

lemma lqnM_one : lqnM 1 = -4 * lqnP 1 := by
  have h : exp (2 * 1) = exp (-10) * exp (-8 * 1) * exp 20 := by
    rw [← exp_add, ← exp_add]; norm_num
  have h20 : exp (-10) * exp 20 * exp (-10) = 1 := by
    rw [← exp_add, ← exp_add]; norm_num
  unfold lqnM lqnP lqnA
  rw [h]
  linear_combination (-12 * lqnB * exp (-8 * 1)) * h20

/-- `m_1 = 20 B e^{-8} > 0`. -/
lemma lqnM_one_pos : 0 < lqnM 1 := by
  have h : lqnM 1 = 20 * lqnB * exp (-8) := by
    have h2 : exp (2 * 1) * exp (-10) = exp (-8) := by rw [← exp_add]; norm_num
    unfold lqnM lqnA
    rw [show (-8 : ℝ) * 1 = -8 by norm_num]
    linear_combination (12 * lqnB) * h2
  rw [h]
  exact mul_pos (mul_pos (by norm_num) lqnB_pos) (exp_pos _)

/-- The forward identity `p_t = 1 - ∫_0^t m`. -/
lemma lqnP_eq_integral (t : ℝ) : lqnP t = 1 - ∫ r in (0 : ℝ)..t, lqnM r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_lqnP x)
    (continuous_lqnM.neg.intervalIntegrable 0 t)
  have h0 : lqnP 0 = 1 := by simp [lqnP, lqnA_add_lqnB]
  rw [intervalIntegral.integral_neg, h0] at h
  linarith

/-- The backward identity `m_t = -4 p_1 + ∫_t^1 (16 p + 6 m)`. -/
lemma lqnM_eq_integral (t : ℝ) :
    lqnM t = (-4) * lqnP 1 + ∫ r in t..1, ((-4) ^ 2 * lqnP r + 6 * lqnM r) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_lqnM x)
    ((by have := continuous_lqnP; have := continuous_lqnM; fun_prop :
      Continuous fun x => -(16 * lqnP x + 6 * lqnM x)).intervalIntegrable t 1)
  simp only [intervalIntegral.integral_neg] at h
  rw [lqnM_one] at h
  norm_num
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The triple `X = p + U`, `Y = m - 4U`, `Z = -4σ` solves (5.1) at `x_0 = T = c_α = 1`,
`c_x = 16`, `h̄ = 6`, `c_g = -4`, for `σ ∈ [0, 1]`. -/
theorem lqnSolution_solves (S : BrownianSetting P 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    SolvesMVFBSDE S 1 (lqInit 1) (lqGenerator Ω 1 s 16 6 (-4)) (lqgX S (-4) s lqnP)
      (lqgY S (-4) s lqnM) (lqgZ (-4) s) := by
  have h := lqgSolution_solves S (-4) 6 hs hs1 continuous_lqnP continuous_lqnM
    lqnP_eq_integral lqnM_eq_integral
  rwa [show ((-4 : ℝ)) ^ 2 = 16 by norm_num] at h

/-- The mean of `Y_1` is `m_1 > 0`. -/
lemma integral_lqnY_one (S : BrownianSetting P 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ ω, lqgY S (-4) s lqnM 1 ω 0 ∂P = lqnM 1 :=
  integral_lqgY S (-4) s hs hs1 lqnM ⟨zero_le_one, le_rfl⟩

lemma sqrt_sixteen_div_one : √((16 : ℝ) / 1) = 4 := by
  rw [div_one, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At `c_α = 1`, `c_x = 16`, `c_g = -4`, the function `η` of (5.2) is the constant `-4`. -/
lemma lqEta_neg_four (T t : ℝ) : lqEta 1 16 (-4) T t = -4 := by
  unfold lqEta
  rw [sqrt_sixteen_div_one]
  norm_num

/-- At `c_α = 1`, `c_x = 16`, `c_g = -4` and any `T`, the condition
`0 < c_α r cosh(rT) + c_g sinh(rT)`, `r = √(c_x/c_α)`, for `η` to have no pole holds. -/
lemma lqEta_neg_four_cond (T : ℝ) :
    0 < 1 * √((16 : ℝ) / 1) * cosh (√((16 : ℝ) / 1) * T) + (-4) * sinh (√((16 : ℝ) / 1) * T) := by
  rw [sqrt_sixteen_div_one]
  have : 1 * 4 * cosh (4 * T) + (-4) * sinh (4 * T) = 4 * (cosh (4 * T) - sinh (4 * T)) := by
    ring
  rw [this, cosh_sub_sinh]
  positivity

end MVFBSDE
