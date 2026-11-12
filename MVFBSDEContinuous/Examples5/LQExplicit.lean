/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.Hybrid
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean of the linear MV-FBSDE (5.1) at one set of parameters

At the parameters `x_0 = T = c_α = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2` of (5.1) (arXiv v3,
lines 3264–3283), where `c_g = c_α √(c_x/c_α)`, the function `η` of (5.2) is the constant `2`,
and the means `p_t = 𝔼[X_t]`, `q_t = 𝔼[Y_t]` solve the linear boundary value problem
`p' = -q`, `q' = -(4p + 3q)`, `p_0 = 1`, `q_1 = 2p_1`. Its solution is
`p_t = A e^t + B e^{-4t}`, `q_t = -A e^t + 4B e^{-4t}` with `A = 2/(2 + 3e^5)`,
`B = 3e^5/(2 + 3e^5)`.

* `lqP`, `lqQ`: the functions `p`, `q`; `lqEta_two`: `η ≡ 2`; `lqXi_two`: `ξ_t = q_t - 2p_t` on
  `[0, 1]` when the mean entering `ξ` is `q`.
* `lqPE`: the explicit Euler scheme on `π_N` of the mean equation `p' = -(2p + ξ)`, and
  `lqPE_le`: its error at `t_N = 1` is at least `A τ_N² / 2` for `N ≥ 2`.
-/

noncomputable section

open Real intervalIntegral MeasureTheory

namespace MVFBSDE

/-- The constant `A = 2/(2 + 3e^5)` of the mean of (5.1) at the parameters of this file. -/
def lqA : ℝ := 2 / (2 + 3 * exp 5)

/-- The constant `B = 3e^5/(2 + 3e^5)` of the mean of (5.1) at the parameters of this file. -/
def lqB : ℝ := 3 * exp 5 / (2 + 3 * exp 5)

/-- The mean `p_t = A e^t + B e^{-4t}` of the forward component. -/
def lqP (t : ℝ) : ℝ := lqA * exp t + lqB * exp (-4 * t)

/-- The mean `q_t = -A e^t + 4B e^{-4t}` of the backward component. -/
def lqQ (t : ℝ) : ℝ := -lqA * exp t + 4 * lqB * exp (-4 * t)

lemma lqA_pos : 0 < lqA := div_pos two_pos (by positivity)

lemma lqB_pos : 0 < lqB := div_pos (by positivity) (by positivity)

lemma lqA_add_lqB : lqA + lqB = 1 := by
  unfold lqA lqB
  field_simp

lemma lqA_le_one : lqA ≤ 1 := by linarith [lqA_add_lqB, lqB_pos]

lemma lqB_le_one : lqB ≤ 1 := by linarith [lqA_add_lqB, lqA_pos]

lemma lqP_zero : lqP 0 = 1 := by simp [lqP, lqA_add_lqB]

lemma lqQ_one : lqQ 1 = 2 * lqP 1 := by
  unfold lqQ lqP lqA lqB
  have h5 : exp 5 = exp 1 * exp 4 := by rw [← exp_add]; norm_num
  have h4 : exp (-4 * 1) = (exp 4)⁻¹ := by rw [← exp_neg]; norm_num
  rw [h5, h4]
  have := exp_pos 4
  field_simp
  ring

lemma hasDerivAt_lqP (t : ℝ) : HasDerivAt lqP (-lqQ t) t := by
  have h : HasDerivAt (fun y => lqA * exp y + lqB * exp (-4 * y))
      (lqA * exp t + lqB * (exp (-4 * t) * (-4 * 1))) t :=
    ((hasDerivAt_exp t).const_mul lqA).add (((hasDerivAt_id' t).const_mul (-4)).exp.const_mul lqB)
  exact h.congr_deriv (by unfold lqQ; ring)

lemma hasDerivAt_lqQ (t : ℝ) : HasDerivAt lqQ (-(4 * lqP t + 3 * lqQ t)) t := by
  have h : HasDerivAt (fun y => -lqA * exp y + 4 * lqB * exp (-4 * y))
      (-lqA * exp t + 4 * lqB * (exp (-4 * t) * (-4 * 1))) t :=
    ((hasDerivAt_exp t).const_mul (-lqA)).add
      (((hasDerivAt_id' t).const_mul (-4)).exp.const_mul (4 * lqB))
  exact h.congr_deriv (by unfold lqQ lqP; ring)

lemma continuous_lqP : Continuous lqP := by unfold lqP; fun_prop

lemma continuous_lqQ : Continuous lqQ := by unfold lqQ; fun_prop

lemma lqP_nonneg (t : ℝ) : 0 ≤ lqP t := by
  unfold lqP; have := lqA_pos; have := lqB_pos; positivity

lemma lqP_le {t : ℝ} (ht : t ≤ 1) (ht0 : 0 ≤ t) : lqP t ≤ 3 := by
  unfold lqP
  have h1 : exp t ≤ 3 := (exp_le_exp.2 ht).trans exp_one_lt_three.le
  have h2 : exp (-4 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 lqA_pos.le
  have h4 := mul_le_mul_of_nonneg_left h2 lqB_pos.le
  linarith [lqA_add_lqB, lqB_pos]

lemma abs_lqQ_le {t : ℝ} (ht : t ≤ 1) (ht0 : 0 ≤ t) : |lqQ t| ≤ 4 := by
  unfold lqQ
  have h1 : exp t ≤ 3 := (exp_le_exp.2 ht).trans exp_one_lt_three.le
  have h2 : exp (-4 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [abs_le]
  have h3 := mul_le_mul_of_nonneg_left h1 lqA_pos.le
  have h4 := mul_le_mul_of_nonneg_left h2 lqB_pos.le
  have h5 := mul_nonneg lqA_pos.le (exp_pos t).le
  have h6 := mul_nonneg lqB_pos.le (exp_pos (-4 * t)).le
  constructor <;> nlinarith [lqA_add_lqB, lqA_pos, lqB_pos]

/-- The forward identity `p_t = 1 - ∫_0^t q_s ds`. -/
lemma lqP_eq_integral (t : ℝ) : lqP t = 1 - ∫ s in (0 : ℝ)..t, lqQ s := by
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_lqP x)
    (continuous_lqQ.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, lqP_zero] at h
  linarith

/-- The backward identity `q_t = 2p_1 + ∫_t^1 (4p_s + 3q_s) ds`. -/
lemma lqQ_eq_integral (t : ℝ) : lqQ t = 2 * lqP 1 + ∫ s in t..1, (4 * lqP s + 3 * lqQ s) := by
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_lqQ x)
    ((by have := continuous_lqP; have := continuous_lqQ; fun_prop :
      Continuous fun x => -(4 * lqP x + 3 * lqQ x)).intervalIntegrable t 1)
  simp only [intervalIntegral.integral_neg] at h
  rw [lqQ_one] at h
  linarith

/-! ### The functions `η` and `ξ` of (5.2) -/

lemma sqrt_four_div_one : √((4 : ℝ) / 1) = 2 := by
  rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- At `c_α = 1`, `c_x = 4`, `c_g = 2`, the function `η` of (5.2) is the constant `2`. -/
lemma lqEta_two (T t : ℝ) : lqEta 1 4 2 T t = 2 := by
  unfold lqEta
  rw [sqrt_four_div_one]
  have h := exp_pos (2 * 2 * (T - t))
  field_simp
  ring

/-- At `c_α = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, `T = 1`, the function `ξ` of (5.2) built from a
mean `m` equal to `q` on `[0, 1]` is `ξ_t = q_t - 2p_t` on `[0, 1]`. -/
lemma lqXi_two {m : ℝ → ℝ} (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, m s = lqQ s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : lqXi 1 4 3 2 1 m t = lqQ t - 2 * lqP t := by
  unfold lqXi
  simp only [lqEta_two, intervalIntegral.integral_const, smul_eq_mul, div_one, neg_mul,
    one_mul]
  have hcongr : ∫ s in t..1, m s * exp (-((s - t) * 2))
      = ∫ s in t..1, lqQ s * exp (-((s - t) * 2)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.2] at hs
    simp only [hm s ⟨ht.1.trans hs.1, hs.2⟩]
  rw [hcongr]
  -- `G(s) = -(q_s - 2p_s) e^{-2(s - t)}` has derivative `3 q_s e^{-2(s - t)}`
  have hG : ∀ s ∈ Set.uIcc t 1, HasDerivAt
      (fun s => -(lqQ s - 2 * lqP s) * exp (-((s - t) * 2)))
      (3 * (lqQ s * exp (-((s - t) * 2)))) s := by
    intro s _
    have he : HasDerivAt (fun s => exp (-((s - t) * 2))) (exp (-((s - t) * 2)) * (-2)) s := by
      exact ((((hasDerivAt_id' s).sub_const t).mul_const 2).neg.exp).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    exact ((((hasDerivAt_lqQ s).sub ((hasDerivAt_lqP s).const_mul 2)).neg).mul he).congr_deriv
      (by simp only [Pi.neg_apply, Pi.sub_apply]; ring)
  have hint : IntervalIntegrable (fun s => 3 * (lqQ s * exp (-((s - t) * 2)))) volume t 1 := by
    apply Continuous.intervalIntegrable
    have := continuous_lqQ
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt hG hint
  rw [intervalIntegral.integral_const_mul] at h
  rw [h, lqQ_one]
  simp

/-! ### The Euler scheme of the mean equation -/

/-- The explicit Euler scheme on `π_N` (`τ = 1/N`, `T = 1`) of `p' = -(2p + q - 2p)`, the mean
equation of the forward component along the decoupling field: `P_0 = 1`,
`P_{i+1} = P_i - τ(2P_i + q_{t_i} - 2p_{t_i})`. -/
def lqPE (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => lqPE N i - stepSize 1 N * (2 * lqPE N i + (lqQ (gridTime 1 N i)
      - 2 * lqP (gridTime 1 N i)))

/-- The local error of the Euler step of the mean equation is at least `A τ²/2`:
`p_{t+τ} - p_t + τ q_t ≥ A τ²/2` for `t, τ ≥ 0`. -/
lemma lqP_local_error {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    lqA * τ ^ 2 / 2 ≤ lqP (t + τ) - lqP t + τ * lqQ t := by
  have e : lqP (t + τ) - lqP t + τ * lqQ t =
      lqA * exp t * (exp τ - 1 - τ) + lqB * exp (-4 * t) * (exp (-4 * τ) - 1 + 4 * τ) := by
    unfold lqP lqQ
    rw [show -4 * (t + τ) = -4 * t + -4 * τ by ring, exp_add, exp_add]
    ring
  rw [e]
  have h1 := quadratic_le_exp_of_nonneg hτ
  have h2 := add_one_le_exp (-4 * τ)
  have h3 : 1 ≤ exp t := one_le_exp ht
  have hA := lqA_pos
  have hB := lqB_pos
  have h4 : 0 ≤ lqB * exp (-4 * t) * (exp (-4 * τ) - 1 + 4 * τ) := by
    have := exp_pos (-4 * t)
    apply mul_nonneg (by positivity); linarith
  have h5 : lqA * τ ^ 2 / 2 ≤ lqA * exp t * (exp τ - 1 - τ) := by
    have h6 : τ ^ 2 / 2 ≤ exp τ - 1 - τ := by linarith
    have h7 : 0 ≤ τ ^ 2 / 2 := by positivity
    calc lqA * τ ^ 2 / 2 = lqA * 1 * (τ ^ 2 / 2) := by ring
      _ ≤ lqA * exp t * (exp τ - 1 - τ) := by gcongr
  linarith

lemma gridTime_one_succ (N i : ℕ) : gridTime 1 N (i + 1) = gridTime 1 N i + stepSize 1 N := by
  simp only [gridTime]; push_cast; ring

lemma gridTime_one_nonneg (N i : ℕ) : 0 ≤ gridTime 1 N i := by
  unfold gridTime stepSize; positivity

/-- For `N ≥ 2` the error `p_{t_i} - P_i` of the Euler scheme of the mean equation is
nonnegative, and at least `A τ²/2` for `i ≥ 1`. -/
lemma lqPE_error (N : ℕ) (hN : 2 ≤ N) (i : ℕ) :
    0 ≤ lqP (gridTime 1 N i) - lqPE N i ∧
      (1 ≤ i → lqA * stepSize 1 N ^ 2 / 2 ≤ lqP (gridTime 1 N i) - lqPE N i) := by
  have hτ0 : 0 ≤ stepSize 1 N := by unfold stepSize; positivity
  have hτ : stepSize 1 N ≤ 1 / 2 := by
    unfold stepSize
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < N)) two_pos]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  induction i with
  | zero => simp [lqPE, gridTime, lqP_zero]
  | succ i ih =>
    have hloc := lqP_local_error (gridTime_one_nonneg N i) hτ0
    have e : lqP (gridTime 1 N (i + 1)) - lqPE N (i + 1) =
        (lqP (gridTime 1 N i + stepSize 1 N) - lqP (gridTime 1 N i)
          + stepSize 1 N * lqQ (gridTime 1 N i))
        + (1 - 2 * stepSize 1 N) * (lqP (gridTime 1 N i) - lqPE N i) := by
      rw [gridTime_one_succ]
      simp only [lqPE]
      ring
    have hd : 0 ≤ (1 - 2 * stepSize 1 N) * (lqP (gridTime 1 N i) - lqPE N i) :=
      mul_nonneg (by linarith) ih.1
    have hA : 0 ≤ lqA * stepSize 1 N ^ 2 / 2 := by have := lqA_pos; positivity
    exact ⟨by rw [e]; linarith, fun _ => by rw [e]; linarith⟩

lemma gridTime_one_self {N : ℕ} (hN : 1 ≤ N) : gridTime 1 N N = 1 := by
  simp only [gridTime, stepSize]
  field_simp

end MVFBSDE
