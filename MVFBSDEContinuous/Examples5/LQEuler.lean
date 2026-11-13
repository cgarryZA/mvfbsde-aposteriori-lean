/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQExplicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Deterministic estimates for the Euler scheme of the example of Section 5.1

Elementary facts about the explicit Euler scheme on the uniform grid `t_k = k/M` of `[0, 1]`
used to compare the two sides of (5.5) (arXiv v3, lines 3478–3492) at the parameters of
`LQExplicit`.

* `ouEuler M f`: the Euler scheme of `J' = f - 2J`, `J_0 = 0`; `tendsto_ouEuler`: its value at
  `t_M = 1` tends to `J_1` for continuous `f`.
* `ouNoise M s g`: the recursion `V_{k+1} = (1 - 2/M) V_k + s (g_{k+1} - g_k)`, `V_0 = 0`, and
  `ouNoise_sub_eq`: `V_k - s (g_k - g_0) = -2s Q_k` with `Q` the Euler scheme of `J' = g - 2J`.
* `one_sub_two_div_pow_le`, `le_one_sub_two_div_pow`: `e^{-2}(1 - 4/N) ≤ (1 - 2/N)^N ≤ e^{-2}`.
* `lqPE_error_ge`: the error `p_1 - P_N` of the Euler scheme of the mean equation is at least
  `3 B e^{-4} (1 - (1 - 2/N)^N) / N` for `N ≥ 8`.
* `lqA_le`, `lqP_one_le`, `exp_neg_two_mem`: numerical bounds.
-/

noncomputable section

open Real Filter Topology Set

namespace MVFBSDE

/-! ### The Euler scheme of `J' = f - 2J` -/

/-- The explicit Euler scheme on `t_k = k/M` of `J' = f - 2J`, `J_0 = 0`:
`Q_{k+1} = (1 - 2/M) Q_k + f(t_k)/M`. -/
def ouEuler (M : ℕ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - 2 * stepSize 1 M) * ouEuler M f k + stepSize 1 M * f (gridTime 1 M k)

lemma stepSize_one_pos {M : ℕ} (hM : 1 ≤ M) : 0 < stepSize 1 M := by
  unfold stepSize; have : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

lemma stepSize_one_le {M : ℕ} (hM : 1 ≤ M) : stepSize 1 M ≤ 1 := by
  unfold stepSize
  rw [div_le_one (by exact_mod_cast hM)]; exact_mod_cast hM

lemma gridTime_one_le {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M) : gridTime 1 M k ≤ 1 := by
  unfold gridTime stepSize
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [mul_one_div, div_le_one hM']; exact_mod_cast hk

/-- The local error of one Euler step: if `|J' - J'(a)| ≤ ε` on `[a, a + τ]`, then
`|J(a + τ) - J(a) - τ J'(a)| ≤ ε τ`. -/
lemma abs_local_error_le {J g : ℝ → ℝ} (hJ : ∀ t, HasDerivAt J (g t) t) {a τ ε : ℝ}
    (hτ : 0 ≤ τ) (hε : ∀ r ∈ Icc a (a + τ), |g r - g a| ≤ ε) :
    |J (a + τ) - J a - τ * g a| ≤ ε * τ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => J r - r * g a)
    (f' := fun r => g r - g a) (a := a) (b := a + τ) (C := ε)
    (fun x _ => ((hJ x).sub ((hasDerivAt_id x).mul_const (g a))).hasDerivWithinAt.congr_deriv
      (by simp))
    (fun x hx => by rw [Real.norm_eq_abs]; exact hε x (Ico_subset_Icc_self hx))
    (a + τ) ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  have e : J (a + τ) - (a + τ) * g a - (J a - a * g a) = J (a + τ) - J a - τ * g a := by ring
  rw [e] at h
  simpa using h

/-- The Euler scheme of `J' = f - 2J` converges at `t = 1` for continuous `f`. -/
theorem tendsto_ouEuler {f J : ℝ → ℝ} (hf : Continuous f)
    (hJ : ∀ t, HasDerivAt J (f t - 2 * J t) t) (hJ0 : J 0 = 0) :
    Tendsto (fun M => ouEuler M f M) atTop (𝓝 (J 1)) := by
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun t => (hJ t).continuousAt
  set g := fun t => f t - 2 * J t with hg_def
  have hg : Continuous g := hf.sub (continuous_const.mul hJc)
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := hu (ε / 2) (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨M₀ + 1, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hτ0 := stepSize_one_pos hM1
  have hτ1 := stepSize_one_le hM1
  have hτδ : stepSize 1 M < δ := by
    unfold stepSize
    have hM' : (M₀ : ℝ) + 1 ≤ M := by exact_mod_cast hM
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hδ] at hM₀
    nlinarith
  -- the error after `k ≤ M` steps is at most `k τ ε/2`
  have key : ∀ k, k ≤ M → |J (gridTime 1 M k) - ouEuler M f k| ≤ k * stepSize 1 M * (ε / 2) := by
    intro k
    induction k with
    | zero => intro _; simp [ouEuler, gridTime, hJ0]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have htk0 : 0 ≤ gridTime 1 M k := gridTime_one_nonneg M k
      have htk1 : gridTime 1 M k + stepSize 1 M ≤ 1 := by
        rw [← gridTime_one_succ]; exact gridTime_one_le hM1 hk
      have hloc := abs_local_error_le (J := J) (g := g) hJ hτ0.le (a := gridTime 1 M k)
        (ε := ε / 2) (fun r hr => by
          have := hδu r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (gridTime 1 M k)
            ⟨htk0, by linarith⟩ (by
              rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
          rw [Real.dist_eq] at this; exact this.le)
      have e : J (gridTime 1 M (k + 1)) - ouEuler M f (k + 1) =
          (J (gridTime 1 M k + stepSize 1 M) - J (gridTime 1 M k)
            - stepSize 1 M * g (gridTime 1 M k))
          + (1 - 2 * stepSize 1 M) * (J (gridTime 1 M k) - ouEuler M f k) := by
        rw [gridTime_one_succ]; simp only [ouEuler, hg_def]; ring
      rw [e]
      have hρ : |1 - 2 * stepSize 1 M| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ |J (gridTime 1 M k + stepSize 1 M) - J (gridTime 1 M k)
            - stepSize 1 M * g (gridTime 1 M k)|
            + |(1 - 2 * stepSize 1 M) * (J (gridTime 1 M k) - ouEuler M f k)| := abs_add_le _ _
        _ ≤ ε / 2 * stepSize 1 M + 1 * (k * stepSize 1 M * (ε / 2)) := by
            rw [abs_mul]; gcongr
        _ = ((k + 1 : ℕ) : ℝ) * stepSize 1 M * (ε / 2) := by push_cast; ring
  have h := key M le_rfl
  rw [gridTime_one_self hM1] at h
  have hMτ : (M : ℝ) * stepSize 1 M = 1 := by
    unfold stepSize; field_simp
  rw [hMτ, one_mul] at h
  rw [Real.dist_eq, abs_sub_comm]
  linarith

/-! ### The noise recursion -/

/-- The recursion `V_0 = 0`, `V_{k+1} = (1 - 2/M) V_k + s (g_{k+1} - g_k)`: the centred part of
the Euler scheme of `dX = -2X dt + s dW` driven by the values `g_k` of a path at `t_k`. -/
def ouNoise (M : ℕ) (s : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - 2 * stepSize 1 M) * ouNoise M s g k + s * (g (k + 1) - g k)

/-- For a path `f` with `f 0 = 0` sampled at the grid times,
`V_k - s (f(t_k) - f(0)) = -2s Q_k` with `Q` the Euler scheme of `J' = f - 2J`. -/
lemma ouNoise_sub_eq (M : ℕ) (s : ℝ) {f : ℝ → ℝ} (hf0 : f 0 = 0) (k : ℕ) :
    ouNoise M s (fun j => f (gridTime 1 M j)) k
      - s * (f (gridTime 1 M k) - f (gridTime 1 M 0)) = -2 * s * ouEuler M f k := by
  have h0 : gridTime 1 M 0 = 0 := by simp [gridTime]
  rw [h0, hf0, sub_zero]
  induction k with
  | zero => simp [ouNoise, ouEuler, gridTime, hf0]
  | succ k ih =>
    simp only [ouNoise, ouEuler]
    have : ouNoise M s (fun j => f (gridTime 1 M j)) k
        = s * f (gridTime 1 M k) - 2 * s * ouEuler M f k := by linarith
    rw [this]; ring

/-! ### Bounds on `(1 - 2/N)^N` -/

lemma one_sub_two_mul_stepSize {N : ℕ} : 1 - 2 * stepSize 1 N = 1 - 2 / N := by
  unfold stepSize; ring

lemma one_sub_two_div_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ 1 - 2 / (N : ℝ) := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [sub_nonneg, div_le_one (by linarith)]; exact this

lemma one_sub_two_div_pow_le {N : ℕ} (hN : 2 ≤ N) : (1 - 2 / (N : ℝ)) ^ N ≤ exp (-2) :=
  one_sub_div_pow_le_exp_neg (by exact_mod_cast hN)

lemma le_one_sub_two_div_pow {N : ℕ} (hN : 2 ≤ N) :
    exp (-2) * (1 - 4 / N) ≤ (1 - 2 / (N : ℝ)) ^ N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set x := 2 / (N : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; exact hN'
  -- `e^{-x}(1 - x²) ≤ 1 - x`
  have h1 : exp (-x) * (1 - x ^ 2) ≤ 1 - x := by
    have := add_one_le_exp x
    have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    have hpos := exp_pos (-x)
    have : exp (-x) * (1 + x) ≤ 1 := by nlinarith
    nlinarith
  have h2 : (exp (-x) * (1 - x ^ 2)) ^ N ≤ (1 - x) ^ N :=
    pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (by nlinarith)) h1 N
  have h3 : 1 + (N : ℝ) * (-x ^ 2) ≤ (1 + -x ^ 2) ^ N :=
    one_add_mul_le_pow (by nlinarith) N
  have h4 : exp (-x) ^ N = exp (-2) := by
    rw [← exp_nat_mul, hx]; congr 1; field_simp
  have h5 : (N : ℝ) * x ^ 2 = 4 / N := by rw [hx]; field_simp; ring
  rw [mul_pow, h4] at h2
  have h6 : exp (-2) * (1 - 4 / N) ≤ exp (-2) * (1 - x ^ 2) ^ N := by
    gcongr
    calc 1 - 4 / (N : ℝ) = 1 + N * (-x ^ 2) := by rw [← h5]; ring
      _ ≤ (1 + -x ^ 2) ^ N := h3
      _ = (1 - x ^ 2) ^ N := by ring
  linarith

/-! ### Numerical bounds -/

lemma exp_one_gt : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9

lemma exp_one_lt : exp 1 < 2.7182818286 := exp_one_lt_d9

lemma exp_nat_eq (n : ℕ) : exp n = exp 1 ^ n := by rw [← exp_nat_mul, mul_one]

lemma exp_five_ge : 143 ≤ exp 5 := by
  have h := exp_nat_eq 5
  push_cast at h
  rw [h]
  have := exp_one_gt
  have h27 : (2.7 : ℝ) ≤ exp 1 := by linarith
  calc (143 : ℝ) ≤ 2.7 ^ 5 := by norm_num
    _ ≤ exp 1 ^ 5 := by gcongr

lemma lqA_le : lqA ≤ 1 / 200 := by
  unfold lqA
  have := exp_five_ge
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma lqB_ge : 199 / 200 ≤ lqB := by linarith [lqA_add_lqB, lqA_le]

lemma exp_neg_four_le : exp (-4) ≤ 1 / 50 := by
  have h := exp_nat_eq 4
  push_cast at h
  have h4 : (50 : ℝ) ≤ exp 4 := by
    rw [h]
    have h27 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt]
    calc (50 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := by gcongr
  rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma lqP_one_le : lqP 1 ≤ 1 / 20 := by
  unfold lqP
  have h1 : exp 1 ≤ 3 := exp_one_lt_three.le
  have h4 : exp (-4 * 1) ≤ 1 / 50 := by norm_num; exact exp_neg_four_le
  have hA := lqA_pos; have hB := lqB_pos
  have := mul_le_mul_of_nonneg_left h1 hA.le
  have := mul_le_mul_of_nonneg_left h4 hB.le
  nlinarith [lqA_le, lqB_le_one]

lemma exp_neg_two_mem : 0.135 ≤ exp (-2) ∧ exp (-2) ≤ 0.14 := by
  have h := exp_nat_eq 2
  push_cast at h
  have hlo := exp_one_gt
  have hhi := exp_one_lt
  have h2lo : (7.15 : ℝ) ≤ exp 2 := by rw [h]; nlinarith
  have h2hi : exp 2 ≤ 7.4 := by rw [h]; nlinarith
  have hpos := exp_pos 2
  rw [exp_neg]
  constructor
  · rw [le_inv_comm₀ (by norm_num) hpos]; norm_num; linarith
  · rw [inv_le_comm₀ hpos (by norm_num)]; norm_num; linarith

/-! ### The Euler lag of the mean equation -/

/-- `e^{-y} - 1 + y ≥ 6 y²/16` for `0 ≤ y ≤ 1/2`, written at `y = 4τ`:
`e^{-4τ} - 1 + 4τ ≥ 6τ²` for `0 ≤ τ ≤ 1/8`. -/
lemma exp_neg_four_mul_ge {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 8) :
    6 * τ ^ 2 ≤ exp (-4 * τ) - 1 + 4 * τ := by
  have hx : |(-4 * τ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  rw [abs_le] at h
  rw [abs_of_nonneg hτ0] at h
  have e : exp (-4 * τ) = exp (-(4 * τ)) := by ring_nf
  rw [e]
  have : (4 * τ) ^ 3 * (2 / 9) ≤ 2 * τ ^ 2 := by nlinarith
  nlinarith [h.1]

/-- The local error of the Euler step of the mean equation, with the term of `B`:
`p_{t+τ} - p_t + τ q_t ≥ 6 B e^{-4} τ²` for `t ∈ [0, 1]`, `0 ≤ τ ≤ 1/8`. -/
lemma lqP_local_error_ge {t τ : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 8) :
    6 * lqB * exp (-4) * τ ^ 2 ≤ lqP (t + τ) - lqP t + τ * lqQ t := by
  have e : lqP (t + τ) - lqP t + τ * lqQ t =
      lqA * exp t * (exp τ - 1 - τ) + lqB * exp (-4 * t) * (exp (-4 * τ) - 1 + 4 * τ) := by
    unfold lqP lqQ
    rw [show -4 * (t + τ) = -4 * t + -4 * τ by ring, exp_add, exp_add]
    ring
  rw [e]
  have h1 : 0 ≤ lqA * exp t * (exp τ - 1 - τ) := by
    have := add_one_le_exp τ; have := lqA_pos; have := exp_pos t
    apply mul_nonneg (by positivity); linarith
  have h2 : exp (-4) ≤ exp (-4 * t) := exp_le_exp.2 (by linarith)
  have h3 := exp_neg_four_mul_ge hτ0 hτ
  have hB := lqB_pos
  have h4 : 6 * lqB * exp (-4) * τ ^ 2 ≤ lqB * exp (-4 * t) * (exp (-4 * τ) - 1 + 4 * τ) := by
    calc 6 * lqB * exp (-4) * τ ^ 2 = lqB * exp (-4) * (6 * τ ^ 2) := by ring
      _ ≤ lqB * exp (-4 * t) * (exp (-4 * τ) - 1 + 4 * τ) := by
        gcongr
  linarith

/-- For `N ≥ 8` the Euler error of the mean equation satisfies
`p_{t_k} - P_k ≥ 3 B e^{-4} τ (1 - (1 - 2τ)^k)` for `k ≤ N`. -/
lemma lqPE_error_ge {N : ℕ} (hN : 8 ≤ N) {k : ℕ} (hk : k ≤ N) :
    3 * lqB * exp (-4) * stepSize 1 N * (1 - (1 - 2 * stepSize 1 N) ^ k)
      ≤ lqP (gridTime 1 N k) - lqPE N k := by
  have hN1 : 1 ≤ N := by omega
  have hτ0 := (stepSize_one_pos hN1).le
  have hτ : stepSize 1 N ≤ 1 / 8 := by
    unfold stepSize
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < N)) (by norm_num)]
    have : (8 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hρ : 0 ≤ 1 - 2 * stepSize 1 N := by linarith
  induction k with
  | zero => simp [lqPE, gridTime, lqP_zero]
  | succ k ih =>
    have ih := ih (by omega)
    have htk1 : gridTime 1 N k ≤ 1 := gridTime_one_le hN1 (by omega)
    have hloc := lqP_local_error_ge (gridTime_one_nonneg N k) htk1 hτ0 hτ
    have e : lqP (gridTime 1 N (k + 1)) - lqPE N (k + 1) =
        (lqP (gridTime 1 N k + stepSize 1 N) - lqP (gridTime 1 N k)
          + stepSize 1 N * lqQ (gridTime 1 N k))
        + (1 - 2 * stepSize 1 N) * (lqP (gridTime 1 N k) - lqPE N k) := by
      rw [gridTime_one_succ]
      simp only [lqPE]
      ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left ih hρ
    have e2 : 3 * lqB * exp (-4) * stepSize 1 N * (1 - (1 - 2 * stepSize 1 N) ^ (k + 1))
        = 6 * lqB * exp (-4) * stepSize 1 N ^ 2 + (1 - 2 * stepSize 1 N) *
          (3 * lqB * exp (-4) * stepSize 1 N * (1 - (1 - 2 * stepSize 1 N) ^ k)) := by ring
    rw [e2]
    linarith

end MVFBSDE
