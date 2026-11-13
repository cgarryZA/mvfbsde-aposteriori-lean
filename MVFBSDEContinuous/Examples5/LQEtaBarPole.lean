/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQNegative
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The pole of `η̄` at a negative terminal cost

At `x_0 = T = c_α = 1`, `c_x = 16`, `h̄ = 6`, `c_g = -4` (the parameters of
`Examples5/LQNegative.lean`, where (5.1) has a solution), the function `η̄` of the mean of `Y`
(arXiv v3, lines 3323–3334) is `η̄_t = (16 E_t + 24) / (2 E_t - 12)` with `E_t = e^{10(1-t)}`.

* `lqEtaBarNum`: the numerator of `η̄`, so that `η̄ = lqEtaBarNum / lqEtaBarDen`
  (`lqEtaBar_eq_num_div_den`).
* `lqnPole = 1 - (log 6)/10`; `lqnEtaBar_pole`: it lies in `(0, 1)`, the denominator of `η̄`
  vanishes there and nowhere else, the numerator is `120` there, and `|η̄| → ∞` at it.
* `not_intervalIntegrable_lqnEtaBar`: `η̄` is not integrable on `[0, t]` for any `t ≥ lqnPole`,
  in particular on `[0, 1]`.
* `tendsto_integral_lqnEtaBar`: `∫_0^s η̄ → +∞` as `s` increases to the pole, so the integral
  over `[0, t]`, `t ≥ lqnPole`, has no value as an improper integral either.
* `lqnEtaBar_formula_lt_pole`: for `t ∈ [0, lqnPole)` the expression
  `x_0 η̄_t exp(-(1/c_α) ∫_0^t η̄)` equals the mean `m_t` of the solution.
* `lqEtaBar_defined_of_noPole`: under the no-pole condition of `lqEtaBar_noPole_iff`, the
  denominator of `η̄` does not vanish at `t` and `η̄` is integrable on `[0, t]`, for `t ∈ [0, T]`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set Asymptotics

namespace MVFBSDE

/-- The numerator of `η̄`: `-C (E - 1) - c_g (δ⁺ E - δ⁻)` with `E = e^{(δ⁺-δ⁻)(T-t)}`, in the
notation of `lqEtaBar`. -/
def lqEtaBarNum (cα cx h cg T t : ℝ) : ℝ :=
  let B := 1 / cα
  let C := cx
  let D := -h / (2 * cα)
  let δp := -D + √(D ^ 2 + B * C)
  let δm := -D - √(D ^ 2 + B * C)
  let E := Real.exp ((δp - δm) * (T - t))
  (-C * (E - 1) - cg * (δp * E - δm))

lemma lqEtaBar_eq_num_div_den (cα cx h cg T t : ℝ) :
    lqEtaBar cα cx h cg T t = lqEtaBarNum cα cx h cg T t / lqEtaBarDen cα cx h cg T t := rfl

lemma sqrt_lqn_eq_five : √((-6 / (2 * 1)) ^ 2 + 1 / 1 * 16 : ℝ) = 5 := by
  rw [show ((-6 / (2 * 1)) ^ 2 + 1 / 1 * 16 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma lqnEtaBarNum_eq (t : ℝ) :
    lqEtaBarNum 1 16 6 (-4) 1 t = 16 * exp (10 * (1 - t)) + 24 := by
  simp only [lqEtaBarNum]
  rw [sqrt_lqn_eq_five]
  norm_num
  ring

lemma lqnEtaBarDen_eq (t : ℝ) :
    lqEtaBarDen 1 16 6 (-4) 1 t = 2 * exp (10 * (1 - t)) - 12 := by
  simp only [lqEtaBarDen]
  rw [sqrt_lqn_eq_five]
  norm_num
  ring

/-- The pole `t* = 1 - (log 6)/10` of `η̄` at `x_0 = T = c_α = 1`, `c_x = 16`, `h̄ = 6`,
`c_g = -4`. -/
def lqnPole : ℝ := 1 - Real.log 6 / 10

lemma log_six_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)

lemma log_six_lt_ten : Real.log 6 < 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_le_exp 10]

lemma lqnPole_mem : lqnPole ∈ Ioo 0 1 := by
  unfold lqnPole
  constructor <;> linarith [log_six_pos, log_six_lt_ten]

lemma exp_lqnPole : exp (10 * (1 - lqnPole)) = 6 := by
  rw [lqnPole, show 10 * (1 - (1 - Real.log 6 / 10)) = Real.log 6 by ring,
    Real.exp_log (by norm_num)]

/-- `e^{10(1-t)} > 6` exactly before the pole. -/
lemma six_lt_exp_iff (t : ℝ) : 6 < exp (10 * (1 - t)) ↔ t < lqnPole := by
  rw [← exp_lqnPole, exp_lt_exp]
  constructor <;> intro h <;> linarith

lemma exp_eq_six_iff (t : ℝ) : exp (10 * (1 - t)) = 6 ↔ t = lqnPole := by
  rw [← exp_lqnPole, exp_eq_exp]
  constructor <;> intro h <;> linarith

lemma lqnEtaBarDen_ne_zero {t : ℝ} (ht : t ≠ lqnPole) : lqEtaBarDen 1 16 6 (-4) 1 t ≠ 0 := by
  rw [lqnEtaBarDen_eq]
  intro h0
  exact ht ((exp_eq_six_iff t).1 (by linarith))

lemma continuous_lqnEtaBarDen : Continuous (lqEtaBarDen 1 16 6 (-4) 1) := by
  have : lqEtaBarDen 1 16 6 (-4) 1 = fun t => 2 * exp (10 * (1 - t)) - 12 :=
    funext lqnEtaBarDen_eq
  rw [this]; fun_prop

lemma continuous_lqnEtaBarNum : Continuous (lqEtaBarNum 1 16 6 (-4) 1) := by
  have : lqEtaBarNum 1 16 6 (-4) 1 = fun t => 16 * exp (10 * (1 - t)) + 24 :=
    funext lqnEtaBarNum_eq
  rw [this]; fun_prop

/-- At `x_0 = T = c_α = 1`, `c_x = 16`, `h̄ = 6`, `c_g = -4`, `η̄` has a non-removable pole at
`t* = 1 - (log 6)/10 ∈ (0, 1)`: its denominator vanishes at `t*` and nowhere else, its numerator
is `120` there, and `|η̄_t| → ∞` as `t → t*`, `t ≠ t*`. -/
theorem lqnEtaBar_pole :
    lqnPole ∈ Ioo 0 1 ∧ lqEtaBarDen 1 16 6 (-4) 1 lqnPole = 0 ∧
      lqEtaBarNum 1 16 6 (-4) 1 lqnPole = 120 ∧
      (∀ t, t ≠ lqnPole → lqEtaBarDen 1 16 6 (-4) 1 t ≠ 0) ∧
      Tendsto (fun t => |lqEtaBar 1 16 6 (-4) 1 t|) (𝓝[≠] lqnPole) atTop := by
  refine ⟨lqnPole_mem, by rw [lqnEtaBarDen_eq, exp_lqnPole]; norm_num,
    by rw [lqnEtaBarNum_eq, exp_lqnPole]; norm_num, fun t ht => lqnEtaBarDen_ne_zero ht, ?_⟩
  have hnum : Tendsto (fun t => |lqEtaBarNum 1 16 6 (-4) 1 t|) (𝓝[≠] lqnPole) (𝓝 120) := by
    have h := (continuous_abs.comp continuous_lqnEtaBarNum).tendsto lqnPole
    rw [Function.comp_apply, lqnEtaBarNum_eq, exp_lqnPole] at h
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t => |lqEtaBarDen 1 16 6 (-4) 1 t|) (𝓝[≠] lqnPole) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_abs.comp continuous_lqnEtaBarDen).tendsto lqnPole
      rw [Function.comp_apply, lqnEtaBarDen_eq, exp_lqnPole] at h
      norm_num at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact abs_pos.2 (lqnEtaBarDen_ne_zero ht)
  have := hnum.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hden)
  refine this.congr fun t => ?_
  simp only [Function.comp_apply, lqEtaBar_eq_num_div_den, div_eq_mul_inv, abs_mul, abs_inv]

/-- Near the pole, `η̄` is at least of the order of `(t - t*)⁻¹`. -/
lemma sub_inv_isBigO_lqnEtaBar :
    (fun t => (t - lqnPole)⁻¹) =O[𝓝[≠] lqnPole] lqEtaBar 1 16 6 (-4) 1 := by
  have hd : HasDerivAt (lqEtaBarDen 1 16 6 (-4) 1)
      (2 * (exp (10 * (1 - lqnPole)) * (10 * -1))) lqnPole := by
    have : lqEtaBarDen 1 16 6 (-4) 1 = fun t => 2 * exp (10 * (1 - t)) - 12 :=
      funext lqnEtaBarDen_eq
    rw [this]
    exact ((((hasDerivAt_id lqnPole).const_sub 1).const_mul 10).exp.const_mul 2).sub_const 12
  have h0 : lqEtaBarDen 1 16 6 (-4) 1 lqnPole = 0 := by
    rw [lqnEtaBarDen_eq, exp_lqnPole]; norm_num
  have h1 : lqEtaBarDen 1 16 6 (-4) 1 =O[𝓝[≠] lqnPole] fun t => t - lqnPole := by
    have := hd.isBigO_sub.mono (nhdsWithin_le_nhds (s := {lqnPole}ᶜ))
    simpa only [h0, sub_zero] using this
  have h2 := h1.inv_rev (Eventually.of_forall fun t ht => by
    by_contra hne
    exact lqnEtaBarDen_ne_zero (sub_ne_zero.1 hne) ht)
  refine h2.trans (IsBigO.of_bound (1 / 24) (Eventually.of_forall fun t => ?_))
  rw [lqEtaBar_eq_num_div_den, norm_div, norm_inv]
  simp only [Real.norm_eq_abs]
  rw [lqnEtaBarNum_eq]
  have hE := exp_pos (10 * (1 - t))
  rw [abs_of_pos (by linarith : (0 : ℝ) < 16 * exp (10 * (1 - t)) + 24)]
  have hi := inv_nonneg.2 (abs_nonneg (lqEtaBarDen 1 16 6 (-4) 1 t))
  calc |lqEtaBarDen 1 16 6 (-4) 1 t|⁻¹ = 1 / 24 * (24 * |lqEtaBarDen 1 16 6 (-4) 1 t|⁻¹) := by
        ring
    _ ≤ 1 / 24 * ((16 * exp (10 * (1 - t)) + 24) / |lqEtaBarDen 1 16 6 (-4) 1 t|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) hi

/-- At `x_0 = T = c_α = 1`, `c_x = 16`, `h̄ = 6`, `c_g = -4`, `η̄` is not integrable on `[0, t]`
for any `t ≥ t*`, in particular on `[0, 1]`. -/
theorem not_intervalIntegrable_lqnEtaBar {t : ℝ} (ht : lqnPole ≤ t) :
    ¬ IntervalIntegrable (lqEtaBar 1 16 6 (-4) 1) volume 0 t := by
  have h0 := lqnPole_mem.1
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured sub_inv_isBigO_lqnEtaBar
    (by linarith) (Set.mem_uIcc.2 (Or.inl ⟨h0.le, ht⟩))

/-- An antiderivative of `η̄` before the pole: `F_t = -2t - log(e^{10(1-t)} - 6)`. -/
lemma hasDerivAt_lqnEtaBar_antideriv {t : ℝ} (ht : t < lqnPole) :
    HasDerivAt (fun t => -2 * t - Real.log (exp (10 * (1 - t)) - 6))
      (lqEtaBar 1 16 6 (-4) 1 t) t := by
  have hE6 : 0 < exp (10 * (1 - t)) - 6 := by linarith [(six_lt_exp_iff t).2 ht]
  have hE : HasDerivAt (fun t => exp (10 * (1 - t)) - 6)
      (exp (10 * (1 - t)) * (10 * -1)) t :=
    (((hasDerivAt_id t).const_sub 1).const_mul 10).exp.sub_const 6
  have := ((hasDerivAt_id t).const_mul (-2)).sub (hE.log hE6.ne')
  refine this.congr_deriv ?_
  rw [lqEtaBar_eq_num_div_den, lqnEtaBarNum_eq, lqnEtaBarDen_eq]
  have hden : 2 * exp (10 * (1 - t)) - 12 ≠ 0 := by linarith
  field_simp
  ring

lemma continuousAt_lqnEtaBar {t : ℝ} (ht : t ≠ lqnPole) :
    ContinuousAt (lqEtaBar 1 16 6 (-4) 1) t :=
  (lqEtaBar_hasDerivAt_of_den one_pos (by norm_num) (lqnEtaBarDen_ne_zero ht)).continuousAt

lemma integral_lqnEtaBar_of_lt {s : ℝ} (hs : s < lqnPole) :
    ∫ u in (0 : ℝ)..s, lqEtaBar 1 16 6 (-4) 1 u =
      (-2 * s - Real.log (exp (10 * (1 - s)) - 6)) - (-2 * 0 - Real.log (exp (10 * (1 - 0)) - 6))
      := by
  have h0 := lqnPole_mem.1
  have hsub : ∀ x ∈ uIcc 0 s, x < lqnPole := fun x hx => by
    rcases Set.mem_uIcc.1 hx with h | h <;> linarith [h.2]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_lqnEtaBar_antideriv (hsub x hx)) ?_
  exact ContinuousOn.intervalIntegrable fun x hx =>
    (continuousAt_lqnEtaBar (hsub x hx).ne).continuousWithinAt

/-- At `x_0 = T = c_α = 1`, `c_x = 16`, `h̄ = 6`, `c_g = -4`, `∫_0^s η̄ → +∞` as `s` increases
to the pole `t*`. -/
theorem tendsto_integral_lqnEtaBar :
    Tendsto (fun s => ∫ u in (0 : ℝ)..s, lqEtaBar 1 16 6 (-4) 1 u) (𝓝[<] lqnPole) atTop := by
  have hE : Tendsto (fun s => exp (10 * (1 - s)) - 6) (𝓝[<] lqnPole) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun s : ℝ => exp (10 * (1 - s)) - 6 := by fun_prop
      have := h.tendsto lqnPole
      rw [exp_lqnPole, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.2 ((six_lt_exp_iff s).2 hs)
  have hlog : Tendsto (fun s => -Real.log (exp (10 * (1 - s)) - 6)) (𝓝[<] lqnPole) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hE)
  have hlin : Tendsto (fun s : ℝ => -2 * s) (𝓝[<] lqnPole) (𝓝 (-2 * lqnPole)) :=
    ((continuous_const.mul continuous_id).tendsto lqnPole).mono_left nhdsWithin_le_nhds
  have := tendsto_atTop_add_const_right _ (-(-2 * 0 - Real.log (exp (10 * (1 - 0)) - 6)))
    (hlin.add_atTop hlog)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [integral_lqnEtaBar_of_lt hs]
  ring

/-- Before the pole, the printed expression `x_0 η̄_t exp(-(1/c_α) ∫_0^t η̄)` (with
`x_0 = c_α = 1`) is the mean `m_t` of the solution of `lqnSolution_solves`. -/
theorem lqnEtaBar_formula_lt_pole {t : ℝ} (ht : t < lqnPole) :
    1 * lqEtaBar 1 16 6 (-4) 1 t * exp (-(1 / 1) * ∫ u in (0 : ℝ)..t, lqEtaBar 1 16 6 (-4) 1 u)
      = lqnM t := by
  have hEt : 0 < exp (10 * (1 - t)) - 6 := sub_pos.2 ((six_lt_exp_iff t).2 ht)
  have hE0 : 0 < exp (10 * (1 - 0)) - 6 := by
    have := lqnPole_mem.1
    exact sub_pos.2 ((six_lt_exp_iff 0).2 this)
  rw [integral_lqnEtaBar_of_lt ht, lqEtaBar_eq_num_div_den, lqnEtaBarNum_eq, lqnEtaBarDen_eq]
  have hexp : exp (-(1 / 1) * ((-2 * t - Real.log (exp (10 * (1 - t)) - 6))
      - (-2 * 0 - Real.log (exp (10 * (1 - 0)) - 6))))
      = exp (2 * t) * (exp (10 * (1 - t)) - 6) / (exp (10 * (1 - 0)) - 6) := by
    rw [show -(1 / 1) * ((-2 * t - Real.log (exp (10 * (1 - t)) - 6))
        - (-2 * 0 - Real.log (exp (10 * (1 - 0)) - 6)))
        = 2 * t + Real.log (exp (10 * (1 - t)) - 6) - Real.log (exp (10 * (1 - 0)) - 6) by ring,
      exp_sub, exp_add, exp_log hEt, exp_log hE0, mul_div_assoc]
  rw [hexp]
  have h10 : exp (10 * (1 - t)) = exp 10 * exp (-10 * t) := by rw [← exp_add]; ring_nf
  have h8 : exp (-8 * t) = exp (-10 * t) * exp (2 * t) := by rw [← exp_add]; ring_nf
  have hm : exp (-10) * exp 10 = 1 := by rw [← exp_add]; simp
  have hne : 1 - 6 * exp (-10) ≠ 0 := by linarith [six_exp_neg_ten_lt_one]
  have hden : 2 * exp (10 * (1 - t)) - 12 ≠ 0 := by linarith
  simp only [lqnM, lqnA, lqnB, h8]
  rw [show (10 : ℝ) * (1 - 0) = 10 by norm_num] at hE0 ⊢
  rw [h10] at hden hEt ⊢
  rw [one_mul]
  generalize exp (-10) = c at hm hne ⊢
  generalize exp 10 = e at hm hden hEt hE0 ⊢
  generalize exp (-10 * t) = a at hden hEt ⊢
  generalize exp (2 * t) = b
  have hd6 : e * a - 6 ≠ 0 := hEt.ne'
  have he6 : e - 6 ≠ 0 := hE0.ne'
  trans (8 * e * a + 12) * b / (e - 6)
  · rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden he6) he6]
    ring
  rw [div_eq_iff he6]
  field_simp
  linear_combination (-(48 * a * b + 12 * b)) * hm

/-- Under the no-pole condition of `lqEtaBar_noPole_iff`, for every `t ∈ [0, T]` the
denominator of `η̄` does not vanish at `t` and `η̄` is integrable on `[0, t]`. -/
theorem lqEtaBar_defined_of_noPole {cα cx h cg T : ℝ} (hcα : 0 < cα) (hcx : 0 < cx)
    (hc : 0 < cα * √((h / (2 * cα)) ^ 2 + cx / cα) * cosh (√((h / (2 * cα)) ^ 2 + cx / cα) * T)
      + (cg - h / 2) * sinh (√((h / (2 * cα)) ^ 2 + cx / cα) * T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    lqEtaBarDen cα cx h cg T t ≠ 0 ∧ IntervalIntegrable (lqEtaBar cα cx h cg T) volume 0 t := by
  refine ⟨(lqEtaBarDen_neg_of hcα hcx hc ht).ne, ?_⟩
  have hD : ∀ u ∈ Icc 0 T, lqEtaBarDen cα cx h cg T u ≠ 0 := fun u hu =>
    (lqEtaBarDen_neg_of hcα hcx hc hu).ne
  refine ((continuousOn_lqEtaBar_of_den hcα hcx hD).mono ?_).intervalIntegrable
  rw [uIcc_of_le ht.1]
  exact Icc_subset_Icc le_rfl ht.2

end MVFBSDE
