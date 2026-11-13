/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQSolution
import MVFBSDEContinuous.Examples5.Hybrid
import MVFBSDEContinuous.Examples5.LQRelative
import LevyStochCalc.Brownian.CrossOrthogonalityDirectCross

/-!
# The strong error of the Euler reference `X^MS` of (5.5)

For a solution `(X, Y, Z)` of the linear MV-FBSDE (5.1) (arXiv v3, lines 3264–3283) with
`c_g ≥ 0` whose backward component is decoupled, `Y_t = η_t X_t + ξ_t` almost surely for each
`t ∈ [0, T]`, the Euler scheme `X^MS` of `dX_t = -(1/c_α)(η_t X_t + ξ_t) dt + σ dW_t`
(lines 3488–3492) satisfies `𝔼|X_{t_i} - X^MS_i|² ≤ K τ_N²` on every grid `π_N`, with `K`
independent of `N`.

* `lqEta_nonneg`, `lqEta_le`: `0 ≤ η_t ≤ c_α √(c_x/c_α) + c_g` for `t ≤ T`, and
  `lqEta_lipschitz`: `η` is Lipschitz on `[0, T]`.
* `lqXi_eq`: `ξ_t = (h̄/c_α) e^{G_t/c_α} ∫_t^T m_s e^{-G_s/c_α} ds` with `G_t = ∫_0^t η`;
  `abs_lqXi_le` and `abs_lqXi_sub_le`: `ξ` is bounded, and Lipschitz when `m` is bounded.
* `lq_strong_euler`: the strong bound.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace MVFBSDE

/-! ### The function `η` -/

section Eta

variable {cα cx cg T : ℝ}

/-- The bound `c_α √(c_x/c_α) + c_g` of `η` on `[0, T]` for `c_g ≥ 0`. -/
def lqEtaMax (cα cx cg : ℝ) : ℝ := cα * √(cx / cα) + cg

lemma lqEta_eq_div (cα cx cg T t : ℝ) :
    lqEta cα cx cg T t = cα * √(cx / cα) * ((cα * √(cx / cα) + cg)
        * Real.exp (2 * √(cx / cα) * (T - t)) - (cα * √(cx / cα) - cg))
      / (cα * √(cx / cα) - cg + (cα * √(cx / cα) + cg) * Real.exp (2 * √(cx / cα) * (T - t))) := by
  unfold lqEta
  ring

lemma mobius_sub {a g E E' : ℝ} (hD : a - g + (a + g) * E ≠ 0)
    (hD' : a - g + (a + g) * E' ≠ 0) :
    a * ((a + g) * E - (a - g)) / (a - g + (a + g) * E)
      - a * ((a + g) * E' - (a - g)) / (a - g + (a + g) * E')
      = 2 * a * (a + g) * (a - g) * (E - E')
        / ((a - g + (a + g) * E) * (a - g + (a + g) * E')) := by
  field_simp
  ring

lemma one_le_exp_lqEta {cα cx T t : ℝ} (ht : t ≤ T) :
    1 ≤ Real.exp (2 * √(cx / cα) * (T - t)) :=
  Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (by linarith))

lemma lqEta_den_ge (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ≤ T) :
    2 * (cα * √(cx / cα)) ≤
      cα * √(cx / cα) - cg + (cα * √(cx / cα) + cg) * Real.exp (2 * √(cx / cα) * (T - t)) := by
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  have hE := one_le_exp_lqEta (cx := cx) (cα := cα) ht
  nlinarith

lemma lqEta_nonneg (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ≤ T) :
    0 ≤ lqEta cα cx cg T t := by
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  have hE := one_le_exp_lqEta (cx := cx) (cα := cα) ht
  have hd := lqEta_den_ge hcα hcx hcg ht
  rw [lqEta_eq_div]
  refine div_nonneg (mul_nonneg ha.le ?_) (by linarith)
  nlinarith

lemma lqEta_le (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ≤ T) :
    lqEta cα cx cg T t ≤ lqEtaMax cα cx cg := by
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  have hE := one_le_exp_lqEta (cx := cx) (cα := cα) ht
  have hd := lqEta_den_ge hcα hcx hcg ht
  rw [lqEta_eq_div, div_le_iff₀ (by linarith), lqEtaMax]
  nlinarith [mul_nonneg hcg (mul_nonneg (add_nonneg ha.le hcg) (sub_nonneg.2 hE))]

lemma lqEtaMax_nonneg (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) : 0 ≤ lqEtaMax cα cx cg := by
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  unfold lqEtaMax; linarith

lemma abs_lqEta_le (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ≤ T) :
    |lqEta cα cx cg T t| ≤ lqEtaMax cα cx cg := by
  rw [abs_of_nonneg (lqEta_nonneg hcα hcx hcg ht)]; exact lqEta_le hcα hcx hcg ht

/-- `|e^x - e^y| ≤ e^M |x - y|` for `x, y ≤ M`. -/
lemma abs_exp_sub_exp_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; ring_nf
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hxy)), abs_of_nonneg (sub_nonneg.2 hxy)]
  have hex := Real.exp_pos x
  have h3 : Real.exp x - Real.exp y ≤ Real.exp x * (x - y) := by rw [h2]; nlinarith
  exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (by linarith))

lemma continuousOn_lqEta_Iic (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) :
    ContinuousOn (lqEta cα cx cg T) (Set.Iic T) := by
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  have e : lqEta cα cx cg T = fun t => cα * √(cx / cα) * ((cα * √(cx / cα) + cg)
        * Real.exp (2 * √(cx / cα) * (T - t)) - (cα * √(cx / cα) - cg))
      / (cα * √(cx / cα) - cg + (cα * √(cx / cα) + cg) * Real.exp (2 * √(cx / cα) * (T - t))) :=
    funext fun t => lqEta_eq_div cα cx cg T t
  rw [e]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  have := lqEta_den_ge hcα hcx hcg (T := T) ht
  linarith

/-- `η` is Lipschitz on `[0, T]`. -/
lemma lqEta_lipschitz (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      |lqEta cα cx cg T t - lqEta cα cx cg T r| ≤ L * |t - r| := by
  set k := √(cx / cα)
  set a := cα * k
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have ha : 0 < a := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  refine ⟨(a + cg) * |a - cg| / a * (Real.exp (2 * k * T) * (2 * k)), by positivity,
    fun t ht r hr => ?_⟩
  set E := Real.exp (2 * k * (T - t))
  set E' := Real.exp (2 * k * (T - r))
  have hE := one_le_exp_lqEta (cx := cx) (cα := cα) ht.2
  have hE' := one_le_exp_lqEta (cx := cx) (cα := cα) hr.2
  have hd : 2 * a ≤ a - cg + (a + cg) * E := lqEta_den_ge hcα hcx hcg ht.2
  have hd' : 2 * a ≤ a - cg + (a + cg) * E' := lqEta_den_ge hcα hcx hcg hr.2
  have hD : 0 < a - cg + (a + cg) * E := by linarith
  have hD' : 0 < a - cg + (a + cg) * E' := by linarith
  have key : lqEta cα cx cg T t - lqEta cα cx cg T r
      = 2 * a * (a + cg) * (a - cg) * (E - E')
        / ((a - cg + (a + cg) * E) * (a - cg + (a + cg) * E')) := by
    rw [lqEta_eq_div, lqEta_eq_div]
    exact mobius_sub hD.ne' hD'.ne'
  have hEE : |E - E'| ≤ Real.exp (2 * k * T) * (2 * k * |t - r|) := by
    have h := abs_exp_sub_exp_le (x := 2 * k * (T - t)) (y := 2 * k * (T - r)) (M := 2 * k * T)
      (by nlinarith [ht.1]) (by nlinarith [hr.1])
    have e : 2 * k * (T - t) - 2 * k * (T - r) = 2 * k * (r - t) := by ring
    rwa [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k), abs_sub_comm r t] at h
  rw [key, abs_div, abs_of_pos (mul_pos hD hD'), div_le_iff₀ (mul_pos hD hD')]
  have hprod : 4 * a ^ 2 ≤ (a - cg + (a + cg) * E) * (a - cg + (a + cg) * E') := by nlinarith
  have habs : |2 * a * (a + cg) * (a - cg) * (E - E')|
      = 2 * a * (a + cg) * |a - cg| * |E - E'| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg (by linarith : 0 ≤ a + cg),
      abs_two]
  rw [habs]
  have hL0 : 0 ≤ (a + cg) * |a - cg| / a * (Real.exp (2 * k * T) * (2 * k)) := by positivity
  calc 2 * a * (a + cg) * |a - cg| * |E - E'|
      ≤ 2 * a * (a + cg) * |a - cg| * (Real.exp (2 * k * T) * (2 * k * |t - r|)) := by
        gcongr
    _ = (a + cg) * |a - cg| / a * (Real.exp (2 * k * T) * (2 * k)) * |t - r| * (2 * a ^ 2) := by
        field_simp
    _ ≤ (a + cg) * |a - cg| / a * (Real.exp (2 * k * T) * (2 * k)) * |t - r|
          * ((a - cg + (a + cg) * E) * (a - cg + (a + cg) * E')) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL0 (abs_nonneg _))
        nlinarith

end Eta

/-! ### The function `ξ` -/

section Xi

variable {cα cx h cg T : ℝ}

/-- The primitive `G_t = ∫_0^t η_u du` of `η`. -/
def lqG (cα cx cg T t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, lqEta cα cx cg T u

lemma intervalIntegrable_lqEta (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable (lqEta cα cx cg T) MeasureTheory.volume a b :=
  ((continuousOn_lqEta_Iic hcα hcx hcg).mono fun _ hu =>
    (Set.uIcc_subset_Icc ha hb hu).2).intervalIntegrable

lemma lqG_sub (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    lqG cα cx cg T b - lqG cα cx cg T a = ∫ u in a..b, lqEta cα cx cg T u :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_lqEta hcα hcx hcg ⟨le_rfl, ha.1.trans ha.2⟩ hb)
    (intervalIntegrable_lqEta hcα hcx hcg ⟨le_rfl, ha.1.trans ha.2⟩ ha)

lemma lqG_sub_nonneg (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b) :
    0 ≤ lqG cα cx cg T b - lqG cα cx cg T a := by
  rw [lqG_sub hcα hcx hcg ha hb]
  exact intervalIntegral.integral_nonneg hab fun u hu => lqEta_nonneg hcα hcx hcg (hu.2.trans hb.2)

lemma lqG_sub_le (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b) :
    lqG cα cx cg T b - lqG cα cx cg T a ≤ lqEtaMax cα cx cg * (b - a) := by
  rw [lqG_sub hcα hcx hcg ha hb]
  calc ∫ u in a..b, lqEta cα cx cg T u ≤ ∫ _ in a..b, lqEtaMax cα cx cg :=
        intervalIntegral.integral_mono_on hab (intervalIntegrable_lqEta hcα hcx hcg ha hb)
          intervalIntegrable_const fun u hu => lqEta_le hcα hcx hcg (hu.2.trans hb.2)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma lqG_zero : lqG cα cx cg T 0 = 0 := by simp [lqG]

lemma lqG_mem (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ lqG cα cx cg T t ∧ lqG cα cx cg T t ≤ lqEtaMax cα cx cg * T := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 := lqG_sub_nonneg hcα hcx hcg h0 ht ht.1
  have h2 := lqG_sub_le hcα hcx hcg h0 ht ht.1
  rw [lqG_zero, sub_zero] at h1 h2
  have := lqEtaMax_nonneg hcα hcx hcg
  exact ⟨h1, h2.trans (by nlinarith [ht.2])⟩

lemma continuousOn_lqG (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) (hT : 0 ≤ T) :
    ContinuousOn (lqG cα cx cg T) (Set.Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
    (f := lqEta cα cx cg T) (μ := MeasureTheory.volume)
    (by
      rw [Set.uIcc_of_le hT]
      exact ((continuousOn_lqEta_Iic hcα hcx hcg).mono fun _ hu => hu.2).integrableOn_Icc)
  rwa [Set.uIcc_of_le hT] at h

/-- `ξ_t = (h̄/c_α) e^{G_t/c_α} ∫_t^T m_s e^{-G_s/c_α} ds` on `[0, T]`, with `G_t = ∫_0^t η`. -/
lemma lqXi_eq (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) (m : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    lqXi cα cx h cg T m t = h / cα * Real.exp (lqG cα cx cg T t / cα)
      * ∫ s in t..T, m s * Real.exp (-(lqG cα cx cg T s / cα)) := by
  unfold lqXi
  have hc : ∀ s ∈ Set.uIcc t T, m s * Real.exp (-(1 / cα) * ∫ u in t..s, lqEta cα cx cg T u)
      = Real.exp (lqG cα cx cg T t / cα) * (m s * Real.exp (-(lqG cα cx cg T s / cα))) := by
    intro s hs
    rw [Set.uIcc_of_le ht.2] at hs
    have e := lqG_sub hcα hcx hcg (T := T) ht ⟨ht.1.trans hs.1, hs.2⟩
    rw [← e, mul_left_comm (Real.exp _) (m s), ← Real.exp_add]
    congr 2
    ring
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul]
  ring

variable {m : ℝ → ℝ}

lemma abs_lqXi_integrand_le (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) : |m s * Real.exp (-(lqG cα cx cg T s / cα))| ≤ |m s| := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := (lqG_mem hcα hcx hcg hs).1
  have : 0 ≤ lqG cα cx cg T s / cα := div_nonneg this hcα.le
  linarith

lemma intervalIntegrable_lqXi_integrand (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg)
    (hT : 0 ≤ T) (hm : IntervalIntegrable m MeasureTheory.volume 0 T) :
    IntervalIntegrable (fun s => m s * Real.exp (-(lqG cα cx cg T s / cα)))
      MeasureTheory.volume 0 T := by
  refine hm.mul_continuousOn ?_
  rw [Set.uIcc_of_le hT]
  exact ((continuousOn_lqG hcα hcx hcg hT).div_const cα).neg.rexp

lemma abs_integral_lqXi_le (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg)
    (hm : IntervalIntegrable m MeasureTheory.volume 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |∫ s in t..T, m s * Real.exp (-(lqG cα cx cg T s / cα))| ≤ ∫ s in (0 : ℝ)..T, |m s| := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : Set.uIcc t T ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc ht.1 le_rfl
  have hgi := (intervalIntegrable_lqXi_integrand hcα hcx hcg hT hm).mono_set hsub
  have hmi := hm.abs.mono_set hsub
  calc |∫ s in t..T, m s * Real.exp (-(lqG cα cx cg T s / cα))|
      ≤ ∫ s in t..T, |m s * Real.exp (-(lqG cα cx cg T s / cα))| :=
        intervalIntegral.abs_integral_le_integral_abs ht.2
    _ ≤ ∫ s in t..T, |m s| :=
        intervalIntegral.integral_mono_on ht.2 hgi.abs hmi fun s hs =>
          abs_lqXi_integrand_le hcα hcx hcg ⟨ht.1.trans hs.1, hs.2⟩
    _ ≤ ∫ s in (0 : ℝ)..T, |m s| := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hm.abs.mono_set (by
            rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc le_rfl ht.2))
          hmi
        have : 0 ≤ ∫ s in (0 : ℝ)..t, |m s| :=
          intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _
        linarith

/-- `|ξ_t| ≤ (h̄/c_α) e^{HT/c_α} ∫_0^T |m|` on `[0, T]`. -/
lemma abs_lqXi_le (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg)
    (hm : IntervalIntegrable m MeasureTheory.volume 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |lqXi cα cx h cg T m t| ≤ h / cα * Real.exp (lqEtaMax cα cx cg * T / cα)
      * ∫ s in (0 : ℝ)..T, |m s| := by
  rw [lqXi_eq hcα hcx hcg m ht, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hh hcα.le),
    abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (lqG cα cx cg T t / cα) ≤ Real.exp (lqEtaMax cα cx cg * T / cα) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (lqG_mem hcα hcx hcg ht).2 hcα.le)
  have h2 := abs_integral_lqXi_le hcα hcx hcg hm ht
  have : 0 ≤ h / cα := div_nonneg hh hcα.le
  gcongr

/-- `ξ` is Lipschitz on `[0, T]` when `|m| ≤ B` there. -/
lemma abs_lqXi_sub_le (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg)
    (hm : IntervalIntegrable m MeasureTheory.volume 0 T) {B : ℝ}
    (hB : ∀ s ∈ Set.Icc 0 T, |m s| ≤ B) {t r : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hr : r ∈ Set.Icc 0 T) (htr : t ≤ r) :
    |lqXi cα cx h cg T m r - lqXi cα cx h cg T m t|
      ≤ h / cα * Real.exp (lqEtaMax cα cx cg * T / cα)
        * (lqEtaMax cα cx cg / cα * (∫ s in (0 : ℝ)..T, |m s|) + B) * (r - t) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set g : ℝ → ℝ := fun s => m s * Real.exp (-(lqG cα cx cg T s / cα))
  set M1 := ∫ s in (0 : ℝ)..T, |m s|
  set H := lqEtaMax cα cx cg
  set eM := Real.exp (H * T / cα)
  have hgi := intervalIntegrable_lqXi_integrand hcα hcx hcg hT hm
  have hgtr : IntervalIntegrable g MeasureTheory.volume t r := hgi.mono_set (by
    rw [Set.uIcc_of_le htr, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc ht.1 hr.2)
  have hgrT : IntervalIntegrable g MeasureTheory.volume r T := hgi.mono_set (by
    rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc hr.1 le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hgtr hgrT
  rw [lqXi_eq hcα hcx hcg m ht, lqXi_eq hcα hcx hcg m hr, ← hsplit]
  set Φ := ∫ s in r..T, g s
  set I := ∫ s in t..r, g s
  set et := Real.exp (lqG cα cx cg T t / cα)
  set er := Real.exp (lqG cα cx cg T r / cα)
  have e : h / cα * er * Φ - h / cα * et * (I + Φ) = h / cα * ((er - et) * Φ - et * I) := by ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hh hcα.le)]
  have hΦ : |Φ| ≤ M1 := abs_integral_lqXi_le hcα hcx hcg hm hr
  have hI : |I| ≤ B * (r - t) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r) (f := g)
      (C := B) fun s hs => by
        rw [Set.uIoc_of_le htr] at hs
        have hs' : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2.trans hr.2⟩
        exact (abs_lqXi_integrand_le hcα hcx hcg hs').trans (hB s hs')
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htr)] at this
  have het : et ≤ eM := Real.exp_le_exp.2 (div_le_div_of_nonneg_right (lqG_mem hcα hcx hcg ht).2
    hcα.le)
  have hetr : |er - et| ≤ eM * (H / cα * (r - t)) := by
    have h1 := abs_exp_sub_exp_le
      (div_le_div_of_nonneg_right (lqG_mem hcα hcx hcg hr).2 hcα.le)
      (div_le_div_of_nonneg_right (lqG_mem hcα hcx hcg ht).2 hcα.le)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← sub_div, abs_div, abs_of_pos hcα,
      abs_of_nonneg (lqG_sub_nonneg hcα hcx hcg ht hr htr), div_le_iff₀ hcα]
    have := lqG_sub_le hcα hcx hcg ht hr htr
    field_simp
    linarith
  have hM1 : 0 ≤ M1 := intervalIntegral.integral_nonneg hT fun _ _ => abs_nonneg _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hH : 0 ≤ H := lqEtaMax_nonneg hcα hcx hcg
  have hrt : 0 ≤ r - t := sub_nonneg.2 htr
  have het0 : 0 ≤ et := (Real.exp_pos _).le
  have key : |(er - et) * Φ - et * I| ≤ eM * (H / cα * M1 + B) * (r - t) := by
    calc |(er - et) * Φ - et * I| ≤ |er - et| * |Φ| + et * |I| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg het0]
      _ ≤ eM * (H / cα * (r - t)) * M1 + eM * (B * (r - t)) := by
          gcongr
      _ = eM * (H / cα * M1 + B) * (r - t) := by ring
  calc h / cα * |(er - et) * Φ - et * I| ≤ h / cα * (eM * (H / cα * M1 + B) * (r - t)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg hh hcα.le)
    _ = _ := by ring

/-- `ξ` is continuous on `[0, T]` when `m` is bounded there. -/
lemma continuousOn_lqXi (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg)
    (hm : IntervalIntegrable m MeasureTheory.volume 0 T) {B : ℝ}
    (hB : ∀ s ∈ Set.Icc 0 T, |m s| ≤ B) : ContinuousOn (lqXi cα cx h cg T m) (Set.Icc 0 T) := by
  set L := h / cα * Real.exp (lqEtaMax cα cx cg * T / cα)
        * (lqEtaMax cα cx cg / cα * (∫ s in (0 : ℝ)..T, |m s|) + B)
  have hL : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      dist (lqXi cα cx h cg T m t) (lqXi cα cx h cg T m r) ≤ L.toNNReal * dist t r := by
    intro t ht r hr
    rw [Real.dist_eq, Real.dist_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
    rcases le_total t r with htr | hrt
    · rw [abs_sub_comm, abs_sub_comm t, abs_of_nonneg (sub_nonneg.2 htr)]
      exact abs_lqXi_sub_le hcα hcx hh hcg hm hB ht hr htr
    · rw [abs_of_nonneg (sub_nonneg.2 hrt)]
      exact abs_lqXi_sub_le hcα hcx hh hcg hm hB hr ht hrt
  exact (LipschitzOnWith.of_dist_le_mul hL).continuousOn

end Xi

/-! ### General lemmas -/

section General

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
lemma integral_vec_one_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → Vec 1) :
    (∫ a, f a ∂μ) 0 = ∫ a, f a 0 ∂μ := by
  have e : f = fun a => f a 0 • oneVec 1 := funext fun a => by
    rw [← oneVec_smul, mul_one]; exact eq_oneVec _
  conv_lhs => rw [e]
  rw [integral_smul_const]
  simp

omit [MeasurableSpace Ω] in
lemma enorm_vec_one (v : Vec 1) : ‖v‖ₑ = ‖v 0‖ₑ := by
  conv_lhs => rw [eq_oneVec v]
  exact enorm_oneVec _

/-- An identity that holds almost surely at each time of `A` holds, almost surely, at almost
every time of `A`. -/
lemma ae_ae_restrict_of_forall [SFinite P] {f g : Ω × ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {A : Set ℝ} (hA : MeasurableSet A)
    (h : ∀ r ∈ A, ∀ᵐ ω ∂P, f (ω, r) = g (ω, r)) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict A), f (ω, r) = g (ω, r) := by
  refine Measure.ae_ae_of_ae_prod (μ := P) (ν := (volume : Measure ℝ).restrict A)
    (p := fun z : Ω × ℝ => f z = g z) ?_
  rw [ae_iff, Measure.prod_apply_symm (s := {a | ¬f a = g a})
    (measurableSet_eq_fun hf hg).compl]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  exact (ae_restrict_iff' hA).2 (ae_of_all _ fun r hr => ae_iff.1 (h r hr))

/-- The running integral `(ω, r) ↦ ∫_{(0, r]} F(ω, v) dv` of a jointly measurable `F`. -/
lemma measurable_runIntegral {F : Ω × ℝ → ℝ} (hF : Measurable F) :
    Measurable fun p : Ω × ℝ => ∫ v in Set.Ioc 0 p.2, F (p.1, v) := by
  have hm : Measurable (Function.uncurry fun (p : Ω × ℝ) (v : ℝ) =>
      if 0 < v ∧ v ≤ p.2 then F (p.1, v) else 0) := by
    refine Measurable.ite ?_ (hF.comp (measurable_fst.fst.prodMk measurable_snd))
      measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  convert (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable using 2 with p
  rw [← integral_indicator measurableSet_Ioc]
  congr 1
  funext v
  simp only [Set.indicator, Set.mem_Ioc]

lemma lintegral_enorm_sq_eq_ofReal {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  simp_rw [enorm_sq_eq_ofReal']
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]

/-- `𝔼|q e + J|² = q² 𝔼|e|² + 𝔼|J|²` when `𝔼[e J] = 0`. -/
lemma meanSq_add_of_orth {e J : Ω → ℝ} (he : MemLp e 2 P) (hJ : MemLp J 2 P)
    (h0 : ∫ ω, e ω * J ω ∂P = 0) (q : ℝ) :
    meanSq P (fun ω => q * e ω + J ω) = ENNReal.ofReal (q ^ 2) * meanSq P e + meanSq P J := by
  have hqe : MemLp (fun ω => q * e ω + J ω) 2 P := (he.const_mul q).add hJ
  unfold meanSq
  rw [lintegral_enorm_sq_eq_ofReal hqe, lintegral_enorm_sq_eq_ofReal he,
    lintegral_enorm_sq_eq_ofReal hJ, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _)]
  congr 1
  have e1 : (fun ω => (q * e ω + J ω) ^ 2)
      = fun ω => q ^ 2 * e ω ^ 2 + 2 * q * (e ω * J ω) + J ω ^ 2 := funext fun ω => by ring
  have i1 : Integrable (fun ω => q ^ 2 * e ω ^ 2) P := he.integrable_sq.const_mul (q ^ 2)
  have i2 : Integrable (fun ω => 2 * q * (e ω * J ω)) P :=
    (he.integrable_mul hJ).const_mul (2 * q)
  rw [e1, integral_add (f := fun ω => q ^ 2 * e ω ^ 2 + 2 * q * (e ω * J ω))
    (g := fun ω => J ω ^ 2) (i1.add i2) hJ.integrable_sq, integral_add i1 i2, integral_const_mul,
    integral_const_mul, h0]
  ring

lemma ennreal_sq_add3_le_four (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) :=
  calc (a + b + c) ^ 2 ≤ 2 * ((a + b) ^ 2 + c ^ 2) := ennreal_sq_add_le _ _
    _ ≤ 2 * (2 * (a ^ 2 + b ^ 2) + c ^ 2) := by gcongr; exact ennreal_sq_add_le _ _
    _ = 4 * (a ^ 2 + b ^ 2) + 2 * c ^ 2 := by ring
    _ ≤ 4 * (a ^ 2 + b ^ 2) + 4 * c ^ 2 := by gcongr; norm_num
    _ = 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring

end General

/-! ### Moments of a solution of (5.1) -/

section Moments

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (S : BrownianSetting P 1) {x0 T cα s cx h cg : ℝ} {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}

/-- The coordinate of a process of `ℝ^1` on `[0, T]`, extended by zero, as a function on
`Ω × ℝ`. -/
def ext1 (T : ℝ) (U : ℝ → Ω → Vec 1) (p : Ω × ℝ) : ℝ := extendByZero T U p.2 p.1 0

omit [IsProbabilityMeasure P] in
lemma measurable_ext1 {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›} {U : ℝ → Ω → Vec 1}
    (hU : InM2 P 𝓕 T U) : Measurable (ext1 T U) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable.comp hU.measurable

omit [MeasurableSpace Ω] in
lemma ext1_of_mem {U : ℝ → Ω → Vec 1} {ω : Ω} {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    ext1 T U (ω, r) = U r ω 0 := by
  simp [ext1, extendByZero, Set.indicator_of_mem hr]

omit [IsProbabilityMeasure P] in
lemma measurable_coord_of_inM2 {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›}
    {U : ℝ → Ω → Vec 1} (hU : InM2 P 𝓕 T U) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    StronglyMeasurable[𝓕 r] fun ω => U r ω 0 :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_stronglyMeasurable (hU.adapted r hr)

omit [IsProbabilityMeasure P] in
lemma measurable_coord_of_inM2' {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›}
    {U : ℝ → Ω → Vec 1} (hU : InM2 P 𝓕 T U) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    Measurable fun ω => U r ω 0 :=
  ((measurable_coord_of_inM2 hU hr).mono (𝓕.le r)).measurable

/-- The forward equation of (5.1) in coordinates:
`X_t = x_0 - (1/c_α) ∫_0^t Y_v dv + σ W_t` almost surely, for each `t ∈ [0, T]`. -/
lemma lq_forward_coord
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ∀ᵐ ω ∂P, X t ω 0 = x0 - 1 / cα * (∫ v in Set.Ioc 0 t, ext1 T Y (ω, v)) + s * contW S t ω := by
  filter_upwards [hsol.forward t ht, itoIntegral_oneMat_const S ht s hsol.σ_mem] with ω h1 h2
  have h2' : S.itoIntegral hsol.σ_mem t ω = oneVec (s * contW S t ω) := h2
  have h1' := congrArg (fun v : Vec 1 => v 0) h1
  simp only at h1'
  rw [h1', PiLp.add_apply, PiLp.add_apply, h2', integral_vec_one_apply]
  have hb : ∀ (r : ℝ) (μ : Measure (Triple 1 1 1)),
      ((lqGenerator Ω cα s cx h cg).b ω r (tripleProcess X Y Z r ω) μ) 0 = -(1 / cα * Y r ω 0) :=
    fun r μ => by simp [lqGenerator, tripleProcess]
  simp only [hb, lqInit, oneVec_apply]
  rw [integral_neg, integral_const_mul, integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ioc
      (fun v hv => (ext1_of_mem (U := Y) (ω := ω) ⟨hv.1.le, hv.2.trans ht.2⟩).symm)]
  ring

/-- Almost every path of `Y` is integrable on `[0, T]`. -/
lemma lq_integrableOn_Y
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) (hcα : 0 < cα) :
    ∀ᵐ ω ∂P, IntegrableOn (fun v => ext1 T Y (ω, v)) (Set.Icc 0 T) := by
  filter_upwards [hsol.b_integrable] with ω hω
  have h2 := ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).integrable_comp hω).const_mul
    (-cα)
  refine IntegrableOn.congr_fun h2 (fun v hv => ?_) measurableSet_Icc
  simp only [lqGenerator, tripleProcess, Triple.y_mk, ext1_of_mem hv]
  change -cα * (-((1 / cα) • Y v ω)) 0 = Y v ω 0
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- `𝔼 ∫_0^T |Y_v|² dv`. -/
def lqQY (P : Measure Ω) (T : ℝ) (Y : ℝ → Ω → Vec 1) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ v in Set.Icc 0 T, ‖ext1 T Y (ω, v)‖ₑ ^ 2 ∂volume ∂P

omit [IsProbabilityMeasure P] in
lemma lqQY_lt_top {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›} (hY : InM2 P 𝓕 T Y) :
    lqQY P T Y < ∞ := by
  refine lt_of_eq_of_lt ?_ hY.sq_integrable
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  rw [ext1_of_mem hv, enorm_vec_one]

lemma lqQY_eq_swap {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›} (hY : InM2 P 𝓕 T Y) :
    lqQY P T Y = ∫⁻ v in Set.Icc 0 T, ∫⁻ ω, ‖ext1 T Y (ω, v)‖ₑ ^ 2 ∂P :=
  lintegral_lintegral_swap ((measurable_ext1 hY).enorm.pow_const 2).aemeasurable

/-- The bound `𝔼|X_r|² ≤ 4 (x_0² + c_α⁻² T 𝔼∫_0^T |Y|² + σ² T)` on `[0, T]`. -/
def lqBX (P : Measure Ω) (x0 T cα s : ℝ) (Y : ℝ → Ω → Vec 1) : ℝ≥0∞ :=
  4 * (‖x0‖ₑ ^ 2 + ‖1 / cα‖ₑ ^ 2 * (ENNReal.ofReal T * lqQY P T Y) + ‖s‖ₑ ^ 2 * ENNReal.ofReal T)

omit [IsProbabilityMeasure P] in
lemma lqBX_lt_top {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›} (hY : InM2 P 𝓕 T Y) :
    lqBX P x0 T cα s Y < ∞ := by
  have := lqQY_lt_top hY
  unfold lqBX
  apply ENNReal.mul_lt_top (by norm_num)
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.pow_lt_top enorm_lt_top
  · exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top this)
  · exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) ENNReal.ofReal_lt_top

lemma enorm_setIntegral_Ioc_le {F : ℝ → ℝ} {a b c d : ℝ} (hc : c ≤ a) (hd : b ≤ d) :
    ‖∫ v in Set.Ioc a b, F v‖ₑ ≤ ∫⁻ v in Set.Icc c d, ‖F v‖ₑ :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set (fun _ hv =>
    ⟨hc.trans hv.1.le, hv.2.trans hd⟩))

lemma lq_meanSq_X_le
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) {r : ℝ}
    (hr : r ∈ Set.Icc 0 T) : meanSq P (fun ω => X r ω 0) ≤ lqBX P x0 T cα s Y := by
  have hYm := measurable_ext1 hsol.Y_mem
  set F : Ω → ℝ≥0∞ := fun ω => ∫⁻ v in Set.Icc 0 T, ‖ext1 T Y (ω, v)‖ₑ
  have hF : Measurable F := hYm.enorm.lintegral_prod_right'
  calc meanSq P (fun ω => X r ω 0)
      = ∫⁻ ω, ‖x0 - 1 / cα * (∫ v in Set.Ioc 0 r, ext1 T Y (ω, v)) + s * contW S r ω‖ₑ ^ 2 ∂P :=
        lintegral_congr_ae (by
          filter_upwards [lq_forward_coord S hsol hr] with ω hω
          rw [hω])
    _ ≤ ∫⁻ ω, 4 * (‖x0‖ₑ ^ 2 + (‖1 / cα‖ₑ ^ 2 * F ω ^ 2 + ‖s‖ₑ ^ 2 * ‖contW S r ω‖ₑ ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine le_trans ?_ ((ennreal_sq_add3_le_four ‖x0‖ₑ (‖1 / cα‖ₑ * F ω)
          (‖s‖ₑ * ‖contW S r ω‖ₑ)).trans_eq (by ring))
        gcongr
        refine (enorm_add_le _ _).trans (add_le_add (enorm_sub_le.trans ?_) ?_)
        · rw [enorm_mul]
          gcongr
          exact enorm_setIntegral_Ioc_le le_rfl hr.2
        · rw [enorm_mul]
    _ = 4 * (‖x0‖ₑ ^ 2 + (‖1 / cα‖ₑ ^ 2 * ∫⁻ ω, F ω ^ 2 ∂P
          + ‖s‖ₑ ^ 2 * ∫⁻ ω, ‖contW S r ω‖ₑ ^ 2 ∂P)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
          lintegral_add_left ((hF.pow_const 2).const_mul _), lintegral_const_mul _ (hF.pow_const 2),
          lintegral_const_mul _ ((measurable_contW' S r).enorm.pow_const 2)]
        simp
    _ ≤ lqBX P x0 T cα s Y := by
        unfold lqBX
        rw [lintegral_contW_sq S hr.1, add_assoc (‖x0‖ₑ ^ 2)]
        gcongr
        · refine (lintegral_mono fun ω => ?_).trans_eq (lintegral_const_mul _
            (hYm.enorm.pow_const 2).lintegral_prod_right')
          have h := lintegral_sq_le (volume.restrict (Set.Icc (0 : ℝ) T))
            (f := fun v => ‖ext1 T Y (ω, v)‖ₑ)
            (hYm.comp measurable_prodMk_left).enorm.aemeasurable
          rwa [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero] at h
        · exact hr.2

omit [IsProbabilityMeasure P] in
lemma lqBX_ofReal_toReal {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›}
    (hY : InM2 P 𝓕 T Y) :
    ENNReal.ofReal (lqBX P x0 T cα s Y).toReal = lqBX P x0 T cα s Y :=
  ENNReal.ofReal_toReal (lqBX_lt_top hY).ne

lemma lq_mean_sq_le
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) {r : ℝ}
    (hr : r ∈ Set.Icc 0 T) : ‖∫ ω, Y r ω 0 ∂P‖ₑ ^ 2 ≤ meanSq P (fun ω => Y r ω 0) := by
  calc ‖∫ ω, Y r ω 0 ∂P‖ₑ ^ 2 ≤ (∫⁻ ω, ‖Y r ω 0‖ₑ ∂P) ^ 2 :=
        pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2
    _ ≤ P Set.univ * ∫⁻ ω, ‖Y r ω 0‖ₑ ^ 2 ∂P :=
        lintegral_sq_le P (measurable_coord_of_inM2' hsol.Y_mem hr).enorm.aemeasurable
    _ = meanSq P (fun ω => Y r ω 0) := by simp [meanSq]

omit [IsProbabilityMeasure P] in
lemma meanSq_coord_eq_ext1 {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    meanSq P (fun ω => Y r ω 0) = ∫⁻ ω, ‖ext1 T Y (ω, r)‖ₑ ^ 2 ∂P := by
  simp only [meanSq, ext1_of_mem hr]

/-- The mean `m(r) = 𝔼[Y_r]` is integrable on `[0, T]`. -/
lemma lq_mean_intervalIntegrable
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) (hT : 0 ≤ T) :
    IntervalIntegrable (fun r => ∫ ω, Y r ω 0 ∂P) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hYm := measurable_ext1 hsol.Y_mem
  have hme : StronglyMeasurable fun r => ∫ ω, ext1 T Y (ω, r) ∂P :=
    StronglyMeasurable.integral_prod_left (f := fun ω r => ext1 T Y (ω, r)) hYm.stronglyMeasurable
  refine ⟨hme.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (ae_of_all _ fun r hr => ?_)), ?_⟩
  · simp only [ext1_of_mem hr]
  · change ∫⁻ r in Set.Icc 0 T, ‖∫ ω, Y r ω 0 ∂P‖ₑ < ∞
    calc ∫⁻ r in Set.Icc 0 T, ‖∫ ω, Y r ω 0 ∂P‖ₑ
        ≤ ∫⁻ r in Set.Icc 0 T, (1 + ∫⁻ ω, ‖ext1 T Y (ω, r)‖ₑ ^ 2 ∂P) := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
          refine (ennreal_le_one_add_sq _).trans (add_le_add le_rfl ?_)
          rw [← meanSq_coord_eq_ext1 hr]
          exact lq_mean_sq_le S hsol hr
      _ = ENNReal.ofReal T + lqQY P T Y := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
            sub_zero, one_mul, lqQY_eq_swap hsol.Y_mem]
      _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, lqQY_lt_top hsol.Y_mem⟩

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma measurable_lqEta' : Measurable (lqEta cα cx cg T) := by
  unfold lqEta; fun_prop

/-- The bound `(h̄/c_α) e^{HT/c_α} ∫_0^T |m|` of `ξ` on `[0, T]`. -/
def lqBXi (cα cx h cg T : ℝ) (m : ℝ → ℝ) : ℝ :=
  h / cα * Real.exp (lqEtaMax cα cx cg * T / cα) * ∫ s in (0 : ℝ)..T, |m s|

/-- The bound `2 (H² 𝔼|X|² + B_ξ²)` of `𝔼|Y_r|²` along the decoupling field. -/
def lqBY (P : Measure Ω) (x0 T cα s cx h cg : ℝ) (Y : ℝ → Ω → Vec 1) : ℝ≥0∞ :=
  2 * (ENNReal.ofReal (lqEtaMax cα cx cg ^ 2) * lqBX P x0 T cα s Y
    + ENNReal.ofReal (lqBXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) ^ 2))

omit [IsProbabilityMeasure P] in
lemma lqBY_lt_top {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›} (hY : InM2 P 𝓕 T Y) :
    lqBY P x0 T cα s cx h cg Y < ∞ := by
  unfold lqBY
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lqBX_lt_top hY), ENNReal.ofReal_lt_top⟩)

section Decoupled

variable (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
  (hdec : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
    + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t)
include hsol hdec

lemma lq_meanSq_Y_le (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg) {r : ℝ}
    (hr : r ∈ Set.Icc 0 T) : meanSq P (fun ω => Y r ω 0) ≤ lqBY P x0 T cα s cx h cg Y := by
  have hT : 0 ≤ T := hr.1.trans hr.2
  set η := lqEta cα cx cg T r
  set ξ := lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) r
  set H := lqEtaMax cα cx cg
  set Bξ := lqBXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P)
  have hη : ‖η‖ₑ ^ 2 ≤ ENNReal.ofReal (H ^ 2) := by
    rw [enorm_sq_eq_ofReal']
    have := abs_le.1 (abs_lqEta_le hcα hcx hcg hr.2)
    exact ENNReal.ofReal_le_ofReal (sq_le_sq' this.1 this.2)
  have hξ : ‖ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (Bξ ^ 2) := by
    rw [enorm_sq_eq_ofReal']
    have hb : |ξ| ≤ Bξ := abs_lqXi_le hcα hcx hh hcg (lq_mean_intervalIntegrable S hsol hT) hr
    have := abs_le.1 hb
    exact ENNReal.ofReal_le_ofReal (sq_le_sq' this.1 this.2)
  have hXm := measurable_coord_of_inM2' hsol.X_mem hr
  calc meanSq P (fun ω => Y r ω 0) = ∫⁻ ω, ‖η * X r ω 0 + ξ‖ₑ ^ 2 ∂P :=
        lintegral_congr_ae (by filter_upwards [hdec r hr] with ω hω; rw [hω])
    _ ≤ ∫⁻ ω, 2 * (ENNReal.ofReal (H ^ 2) * ‖X r ω 0‖ₑ ^ 2 + ENNReal.ofReal (Bξ ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine le_trans ?_ (ennreal_sq_add_le ‖η * X r ω 0‖ₑ ‖ξ‖ₑ |>.trans ?_)
        · gcongr; exact enorm_add_le _ _
        · rw [enorm_mul, mul_pow]
          gcongr
    _ = 2 * (ENNReal.ofReal (H ^ 2) * meanSq P (fun ω => X r ω 0) + ENNReal.ofReal (Bξ ^ 2)) := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_left ((hXm.enorm.pow_const 2).const_mul _),
          lintegral_const_mul _ (hXm.enorm.pow_const 2), lintegral_const, measure_univ, mul_one]
        rfl
    _ ≤ lqBY P x0 T cα s cx h cg Y := by
        unfold lqBY
        gcongr
        exact lq_meanSq_X_le S hsol hr

lemma lq_abs_mean_le (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg) {r : ℝ}
    (hr : r ∈ Set.Icc 0 T) :
    |∫ ω, Y r ω 0 ∂P| ≤ √(lqBY P x0 T cα s cx h cg Y).toReal := by
  have h1 := (lq_mean_sq_le S hsol hr).trans (lq_meanSq_Y_le S hsol hdec hcα hcx hh hcg hr)
  rw [enorm_sq_eq_ofReal', ENNReal.ofReal_le_iff_le_toReal (lqBY_lt_top hsol.Y_mem).ne] at h1
  exact Real.abs_le_sqrt h1

/-- Along the decoupling field, `|ξ_r - ξ_t| ≤ L_ξ (r - t)` on `[0, T]`. -/
lemma lq_xi_lipschitz (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg)
    (hT : 0 ≤ T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T, t ≤ r →
      |lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) r
        - lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) t| ≤ L * (r - t) := by
  have hm := lq_mean_intervalIntegrable S hsol hT
  have hB := fun r hr => lq_abs_mean_le S hsol hdec hcα hcx hh hcg (r := r) hr
  refine ⟨_, ?_, fun t ht r hr htr => abs_lqXi_sub_le hcα hcx hh hcg hm hB ht hr htr⟩
  have := lqEtaMax_nonneg hcα hcx hcg
  have : 0 ≤ ∫ s in (0 : ℝ)..T, |∫ ω, Y s ω 0 ∂P| :=
    intervalIntegral.integral_nonneg hT fun _ _ => abs_nonneg _
  positivity

/-- At almost every time of `[a, b] ⊆ [0, T]`, almost surely, `Y_r = η_r X_r + ξ_r`. -/
lemma lq_ae_ae_decouple (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg)
    (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Set.Icc 0 T)), ext1 T Y (ω, r)
      = lqEta cα cx cg T r * ext1 T X (ω, r) + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) r := by
  set ξ := lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P)
  have hξ : ContinuousOn ξ (Set.Icc 0 T) :=
    continuousOn_lqXi hcα hcx hh hcg (lq_mean_intervalIntegrable S hsol hT)
      fun r hr => lq_abs_mean_le S hsol hdec hcα hcx hh hcg hr
  set ξc : ℝ → ℝ := fun r => ξ (Set.projIcc 0 T hT r)
  have hξc : Continuous ξc := hξ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun r => (Set.projIcc 0 T hT r).2
  have hg : Measurable fun p : Ω × ℝ => lqEta cα cx cg T p.2 * ext1 T X p + ξc p.2 :=
    ((measurable_lqEta'.comp measurable_snd).mul (measurable_ext1 hsol.X_mem)).add
      (hξc.measurable.comp measurable_snd)
  have hmain := ae_ae_restrict_of_forall (P := P) (measurable_ext1 hsol.Y_mem) hg
    (A := Set.Icc 0 T) measurableSet_Icc
    (fun r hr => by
      filter_upwards [hdec r hr] with ω hω
      simp only [ext1_of_mem hr, ξc, Set.projIcc_of_mem hT hr]
      exact hω)
  filter_upwards [hmain] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with r h1 h2
  rw [h1]
  simp only [ξc, Set.projIcc_of_mem hT h2]

end Decoupled

/-- At almost every time of `[0, T]`, almost surely,
`X_r = x_0 - (1/c_α) ∫_0^r Y_v dv + σ W_r`. -/
lemma lq_ae_ae_forward
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Set.Icc 0 T)), ext1 T X (ω, r)
      = x0 - 1 / cα * (∫ v in Set.Ioc 0 r, ext1 T Y (ω, v)) + s * contW S r ω := by
  have hmain := ae_ae_restrict_of_forall (P := P) (measurable_ext1 hsol.X_mem)
    ((measurable_const.sub (measurable_const.mul (measurable_runIntegral
      (measurable_ext1 hsol.Y_mem)))).add (measurable_const.mul
        (measurable_uncurry_contW S))) (A := Set.Icc 0 T) measurableSet_Icc
    (fun r hr => by
      filter_upwards [lq_forward_coord S hsol hr] with ω hω
      simp only [ext1_of_mem hr]
      exact hω)
  exact hmain

end Moments

/-! ### The Euler reference on a grid -/

section Grid

open LevyStochCalc.Brownian

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (S : BrownianSetting P 1) {x0 T cα s cx h cg : ℝ} {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}

/-- The grid values `W_{t_j}` of the scalar Brownian motion. -/
def lqGridW (S : BrownianSetting P 1) (T : ℝ) (N : ℕ)
    (j : Fin (N + 1)) (ω : Ω) : ℝ :=
  S.gridW T N j ω 0

/-- The Euler reference `X^MS` of (5.5) for the mean `m(r) = 𝔼[Y_r]`. -/
def lqEU (P : Measure Ω) [IsProbabilityMeasure P] (S : BrownianSetting P 1)
    (x0 T cα s cx h cg : ℝ) (Y : ℝ → Ω → Vec 1)
    (N : ℕ) : Fin (N + 1) → Ω → ℝ :=
  lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N (lqGridW S T N)

lemma lqEU_succ (N : ℕ) (i : Fin N) (ω : Ω) :
    lqEU P S x0 T cα s cx h cg Y N i.succ ω = lqEU P S x0 T cα s cx h cg Y N i.castSucc ω
      + -(1 / cα) * (lqEta cα cx cg T (gridTime T N i.castSucc)
          * lqEU P S x0 T cα s cx h cg Y N i.castSucc ω
        + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N i.castSucc)) * stepSize T N
      + s * ((S.motion.W 0).W (gridTime T N i.succ) ω
        - (S.motion.W 0).W (gridTime T N i.castSucc) ω) := by
  simp only [lqEU, lqXMS, Fin.induction_succ, eulerStep, lqDrift]
  rfl

lemma gridTime_castSucc_le_succ (hT : 0 ≤ T) {N : ℕ} (i : Fin N) :
    gridTime T N i.castSucc ≤ gridTime T N i.succ := by
  have := gridTime_succ_sub (T := T) i
  have : 0 ≤ stepSize T N := div_nonneg hT (Nat.cast_nonneg _)
  linarith

lemma lqEU_adapted (hT : 0 ≤ T) (N : ℕ) (j : Fin (N + 1)) :
    Measurable[S.filtration (gridTime T N j)] (lqEU P S x0 T cα s cx h cg Y N j) ∧
      MemLp (lqEU P S x0 T cα s cx h cg Y N j) 2 P := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp only [lqEU, lqXMS, Fin.induction_zero]
    · exact measurable_const
    · exact memLp_const x0
  | succ i ih =>
    have hle := S.filtration.mono (gridTime_castSucc_le_succ hT i)
    have h1 := ih.1.mono hle le_rfl
    have h2 : Measurable[S.filtration (gridTime T N i.succ)]
        ((S.motion.W 0).W (gridTime T N i.castSucc)) :=
      ((S.isBrownianFiltration 0).measurable _).mono hle le_rfl
    have h3 : Measurable[S.filtration (gridTime T N i.succ)]
        ((S.motion.W 0).W (gridTime T N i.succ)) := (S.isBrownianFiltration 0).measurable _
    have e : lqEU P S x0 T cα s cx h cg Y N i.succ = fun ω =>
        lqEU P S x0 T cα s cx h cg Y N i.castSucc ω
        + -(1 / cα) * (lqEta cα cx cg T (gridTime T N i.castSucc)
          * lqEU P S x0 T cα s cx h cg Y N i.castSucc ω
          + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N i.castSucc)) * stepSize T N
        + s * ((S.motion.W 0).W (gridTime T N i.succ) ω
          - (S.motion.W 0).W (gridTime T N i.castSucc) ω) :=
      funext fun ω => lqEU_succ S N i ω
    rw [e]
    refine ⟨?_, ?_⟩
    · exact (h1.add ((((h1.const_mul _).add_const _).const_mul _).mul_const _)).add
        ((h3.sub h2).const_mul _)
    · exact (ih.2.add ((((ih.2.const_mul _).add (memLp_const _)).const_mul _).mul_const _)).add
        (((Martingale.brownianMotion_memLp_2 _ _).sub
          (Martingale.brownianMotion_memLp_2 _ _)).const_mul _)

/-- The error `e_j = X_{t_j} - X^MS_j`. -/
def lqErr (P : Measure Ω) [IsProbabilityMeasure P] (S : BrownianSetting P 1) (x0 T cα s cx h cg : ℝ)
    (X Y : ℝ → Ω → Vec 1) (N : ℕ) (j : Fin (N + 1)) (ω : Ω) : ℝ :=
  X (gridTime T N j) ω 0 - lqEU P S x0 T cα s cx h cg Y N j ω

lemma lqErr_adapted
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) (hT : 0 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    StronglyMeasurable[S.filtration (gridTime T N j)] (lqErr P S x0 T cα s cx h cg X Y N j) := by
  have hj := MVFBSDE.gridTime_mem_Icc hT hN (Nat.lt_succ_iff.1 j.2)
  exact (measurable_coord_of_inM2 hsol.X_mem hj).sub (lqEU_adapted S hT N j).1.stronglyMeasurable

lemma lqErr_memLp
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) (hT : 0 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    MemLp (lqErr P S x0 T cα s cx h cg X Y N j) 2 P := by
  have hj := MVFBSDE.gridTime_mem_Icc hT hN (Nat.lt_succ_iff.1 j.2)
  have hX : MemLp (fun ω => X (gridTime T N j) ω 0) 2 P :=
    memLp_two_of_lintegral (measurable_coord_of_inM2' hsol.X_mem hj).aestronglyMeasurable
      ((lq_meanSq_X_le S hsol hj).trans_lt (lqBX_lt_top hsol.Y_mem))
  exact hX.sub (lqEU_adapted S hT N j).2

/-! #### The Brownian local term -/

/-- The increment `W_r - W_t` of the continuous version, as a function on `Ω × ℝ`. -/
def lqIncr (S : BrownianSetting P 1) (t : ℝ) (p : Ω × ℝ) : ℝ :=
  contW S p.2 p.1 - contW S t p.1

lemma measurable_lqIncr (t : ℝ) : Measurable (lqIncr S t) :=
  (measurable_uncurry_contW S).sub ((measurable_contW' S t).comp measurable_fst)

lemma lintegral_lqIncr_sq {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    ∫⁻ ω, ‖lqIncr S t (ω, r)‖ₑ ^ 2 ∂P = ENNReal.ofReal (r - t) := by
  rcases htr.eq_or_lt with rfl | hlt
  · simp [lqIncr]
  have e : (fun ω => ‖lqIncr S t (ω, r)‖ₑ ^ 2) =ᵐ[P]
      fun ω => ‖(S.motion.W 0).W r ω - (S.motion.W 0).W t ω‖ₑ ^ 2 := by
    filter_upwards [contW_ae_eq S r, contW_ae_eq S t] with ω h1 h2
    simp only [lqIncr, h1, h2]
  rw [lintegral_congr_ae e, lintegral_enorm_sq_eq_ofReal (S.memLp_increment 0 t r),
    S.integral_increment_sq 0 ht hlt]

/-- The Brownian local term `J_i = -(σ η_{t_i}/c_α) ∫_{t_i}^{t_{i+1}} (W_r - W_{t_i}) dr`. -/
def lqNoise (S : BrownianSetting P 1) (T cα s cx cg : ℝ) (N : ℕ)
    (i : Fin N) (ω : Ω) : ℝ :=
  -(s * lqEta cα cx cg T (gridTime T N i.castSucc) / cα)
    * ∫ r in Set.Ioc (gridTime T N i.castSucc) (gridTime T N i.succ),
      lqIncr S (gridTime T N i.castSucc) (ω, r)

lemma measurable_lqNoise (N : ℕ) (i : Fin N) : Measurable (lqNoise S T cα s cx cg N i) :=
  measurable_const.mul ((measurable_lqIncr S _).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict _)).measurable

lemma meanSq_lqNoise_le (hT : 0 ≤ T) (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {N : ℕ}
    (hN : 1 ≤ N) (i : Fin N) :
    meanSq P (lqNoise S T cα s cx cg N i)
      ≤ ENNReal.ofReal ((|s| * lqEtaMax cα cx cg / cα) ^ 2)
        * ENNReal.ofReal (stepSize T N) ^ 3 := by
  set t := gridTime T N i.castSucc
  set t' := gridTime T N i.succ
  set τ := stepSize T N
  have htt : t' - t = τ := gridTime_succ_sub i
  have ht0 : 0 ≤ t := gridTime_nonneg hT N _
  set c0 := -(s * lqEta cα cx cg T t / cα)
  have hti : t ∈ Set.Icc 0 T := MVFBSDE.gridTime_mem_Icc hT hN
    (by simp only [Fin.val_castSucc]; omega)
  have hc0 : ‖c0‖ₑ ^ 2 ≤ ENNReal.ofReal ((|s| * lqEtaMax cα cx cg / cα) ^ 2) := by
    rw [enorm_sq_eq_ofReal']
    refine ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)
    rw [abs_of_nonneg (by have := lqEtaMax_nonneg hcα hcx hcg; positivity :
      0 ≤ |s| * lqEtaMax cα cx cg / cα), abs_neg, abs_div, abs_mul, abs_of_pos hcα]
    gcongr
    exact abs_lqEta_le hcα hcx hcg hti.2
  have hm := measurable_lqIncr S t
  calc meanSq P (lqNoise S T cα s cx cg N i)
      ≤ ∫⁻ ω, ‖c0‖ₑ ^ 2
          * (ENNReal.ofReal τ * ∫⁻ r in Set.Ioc t t', ‖lqIncr S t (ω, r)‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [lqNoise, enorm_mul, mul_pow]
        gcongr
        refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
        have h := lintegral_sq_le (volume.restrict (Set.Ioc t t'))
          (f := fun r => ‖lqIncr S t (ω, r)‖ₑ) (hm.comp measurable_prodMk_left).enorm.aemeasurable
        rwa [Measure.restrict_apply_univ, Real.volume_Ioc, htt] at h
    _ = ‖c0‖ₑ ^ 2 * (ENNReal.ofReal τ
          * ∫⁻ r in Set.Ioc t t', ∫⁻ ω, ‖lqIncr S t (ω, r)‖ₑ ^ 2 ∂P) := by
        rw [lintegral_const_mul _ ((hm.enorm.pow_const 2).lintegral_prod_right'.const_mul _),
          lintegral_const_mul _ (hm.enorm.pow_const 2).lintegral_prod_right',
          lintegral_lintegral_swap (hm.enorm.pow_const 2).aemeasurable]
    _ ≤ ‖c0‖ₑ ^ 2 * (ENNReal.ofReal τ * ∫⁻ _ in Set.Ioc t t', ENNReal.ofReal τ) := by
        refine mul_le_mul_right (mul_le_mul_right
          (setLIntegral_mono measurable_const fun r hr => ?_) _) _
        rw [lintegral_lqIncr_sq S ht0 hr.1.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [hr.2])
    _ ≤ _ := by
        rw [setLIntegral_const, Real.volume_Ioc, htt]
        calc ‖c0‖ₑ ^ 2 * (ENNReal.ofReal τ * (ENNReal.ofReal τ * ENNReal.ofReal τ))
            ≤ ENNReal.ofReal ((|s| * lqEtaMax cα cx cg / cα) ^ 2)
              * (ENNReal.ofReal τ * (ENNReal.ofReal τ * ENNReal.ofReal τ)) := by gcongr
          _ = _ := by ring

/-- The error `e_i` is orthogonal to the Brownian local term `J_i`: `𝔼[e_i J_i] = 0`. -/
lemma integral_lqErr_mul_lqNoise
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) (hT : 0 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ∫ ω, lqErr P S x0 T cα s cx h cg X Y N i.castSucc ω * lqNoise S T cα s cx cg N i ω ∂P = 0 := by
  set t := gridTime T N i.castSucc
  set t' := gridTime T N i.succ
  set e := lqErr P S x0 T cα s cx h cg X Y N i.castSucc
  set D := lqIncr S t
  set c0 := -(s * lqEta cα cx cg T t / cα)
  have ht0 : 0 ≤ t := gridTime_nonneg hT N _
  have ht'T : t' ≤ T := (MVFBSDE.gridTime_mem_Icc hT hN
    (by simp only [Fin.val_succ]; omega)).2
  have he := lqErr_memLp S hsol hT hN i.castSucc
  have hes := lqErr_adapted S hsol hT hN i.castSucc
  have hem : Measurable e := hes.measurable.mono (S.filtration.le _) le_rfl
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc t t')) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hDm := measurable_lqIncr S t
  have hD2 : Integrable (fun p => D p ^ 2) (P.prod (volume.restrict (Set.Ioc t t'))) := by
    refine ⟨(hDm.pow_const 2).aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖D p ^ 2‖ₑ ∂(P.prod (volume.restrict (Set.Ioc t t'))) < ∞
    simp_rw [enorm_pow]
    rw [lintegral_prod_symm _ (hDm.enorm.pow_const 2).aemeasurable]
    refine (setLIntegral_mono measurable_const (fun r hr => (lintegral_lqIncr_sq S ht0
      hr.1.le).trans_le (ENNReal.ofReal_le_ofReal (by linarith [hr.2])))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioc]; exact
      ENNReal.ofReal_lt_top)
  have he2 : Integrable (fun p : Ω × ℝ => e p.1 ^ 2) (P.prod (volume.restrict (Set.Ioc t t'))) :=
    he.integrable_sq.comp_fst _
  have hint : Integrable (fun p : Ω × ℝ => e p.1 * D p)
      (P.prod (volume.restrict (Set.Ioc t t'))) := by
    refine (he2.add hD2).mono' ((hem.comp measurable_fst).mul hDm).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    have := two_mul_le_add_sq |e p.1| |D p|
    simp only [sq_abs] at this
    nlinarith [mul_nonneg (abs_nonneg (e p.1)) (abs_nonneg (D p))]
  have hinner : ∀ r ∈ Set.Ioc t t', ∫ ω, e ω * D (ω, r) ∂P = 0 := fun r hr => by
    rw [integral_congr_ae (g := fun ω => e ω * ((S.motion.W 0).W r ω - (S.motion.W 0).W t ω))
      (by filter_upwards [contW_ae_eq S r, contW_ae_eq S t] with ω h1 h2
          simp only [D, lqIncr, h1, h2])]
    exact LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.integral_mul_increment_eq_zero
      (S.motion.W 0) (S.isBrownianFiltration 0) ht0 hr.1 hes hem
  calc ∫ ω, e ω * lqNoise S T cα s cx cg N i ω ∂P
      = ∫ ω, c0 * (∫ r in Set.Ioc t t', e ω * D (ω, r)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [lqNoise, integral_const_mul]
        ring
    _ = c0 * ∫ r in Set.Ioc t t', ∫ ω, e ω * D (ω, r) ∂P := by
        rw [integral_const_mul, integral_integral_swap hint]
    _ = 0 := by rw [setIntegral_eq_zero_of_forall_eq_zero hinner, mul_zero]

/-! #### The drift local term -/

lemma setIntegral_Ioc_sub {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Icc 0 T)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ v in Set.Ioc 0 b, F v) - ∫ v in Set.Ioc 0 a, F v = ∫ v in Set.Ioc a b, F v := by
  have hi : ∀ c, 0 ≤ c → c ≤ T → IntervalIntegrable F volume 0 c := fun c hc hcT =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc).2
      (hF.mono_set (Set.Icc_subset_Icc le_rfl hcT))
  rw [← intervalIntegral.integral_of_le (ha.trans hab), ← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_interval_sub_left (hi b (ha.trans hab) hb) (hi a ha (hab.trans hb))]

/-- `𝔼(∫_a^b |U_r| dr)² ≤ (b - a)² B` when `𝔼|U_r|² ≤ B` on `[a, b] ⊆ [0, T]`. -/
lemma lintegral_sq_cell_le {𝓕 : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›}
    {U : ℝ → Ω → Vec 1} (hU : InM2 P 𝓕 T U) {B : ℝ≥0∞}
    (hB : ∀ r ∈ Set.Icc 0 T, meanSq P (fun ω => U r ω 0) ≤ B) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ T) :
    ∫⁻ ω, (∫⁻ r in Set.Icc a b, ‖ext1 T U (ω, r)‖ₑ) ^ 2 ∂P
      ≤ ENNReal.ofReal (b - a) * (ENNReal.ofReal (b - a) * B) := by
  have hm := measurable_ext1 hU
  calc ∫⁻ ω, (∫⁻ r in Set.Icc a b, ‖ext1 T U (ω, r)‖ₑ) ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (b - a) * (∫⁻ r in Set.Icc a b, ‖ext1 T U (ω, r)‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        have h := lintegral_sq_le (volume.restrict (Set.Icc a b))
          (f := fun r => ‖ext1 T U (ω, r)‖ₑ) (hm.comp measurable_prodMk_left).enorm.aemeasurable
        rwa [Measure.restrict_apply_univ, Real.volume_Icc] at h
    _ = ENNReal.ofReal (b - a) * ∫⁻ r in Set.Icc a b, ∫⁻ ω, ‖ext1 T U (ω, r)‖ₑ ^ 2 ∂P := by
        rw [lintegral_const_mul _ (hm.enorm.pow_const 2).lintegral_prod_right',
          lintegral_lintegral_swap (hm.enorm.pow_const 2).aemeasurable]
    _ ≤ ENNReal.ofReal (b - a) * ∫⁻ _ in Set.Icc a b, B := by
        refine mul_le_mul_right (setLIntegral_mono measurable_const fun r hr => ?_) _
        have hr' : r ∈ Set.Icc 0 T := ⟨ha.trans hr.1, hr.2.trans hb⟩
        simpa only [meanSq, ext1_of_mem hr'] using hB r hr'
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, mul_comm B]

/-- The drift local term `S_i = e_{i+1} - (1 - τ η_{t_i}/c_α) e_i - J_i`. -/
def lqRes (P : Measure Ω) [IsProbabilityMeasure P] (S : BrownianSetting P 1)
    (x0 T cα s cx h cg : ℝ) (X Y : ℝ → Ω → Vec 1) (N : ℕ) (i : Fin N) (ω : Ω) : ℝ :=
  lqErr P S x0 T cα s cx h cg X Y N i.succ ω
    - (1 - stepSize T N * lqEta cα cx cg T (gridTime T N i.castSucc) / cα)
      * lqErr P S x0 T cα s cx h cg X Y N i.castSucc ω
    - lqNoise S T cα s cx cg N i ω

section Decoupled

variable (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
  (hdec : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
    + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t)
include hsol hdec

/-- The pathwise bound of the drift local term. -/
lemma lqRes_enorm_le (hT : 0 ≤ T) (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ∀ᵐ ω ∂P, ‖lqRes P S x0 T cα s cx h cg X Y N i ω‖ₑ ≤ ‖1 / cα‖ₑ
      * ∫⁻ r in Set.Icc (gridTime T N i.castSucc) (gridTime T N i.succ),
        (‖lqEta cα cx cg T r - lqEta cα cx cg T (gridTime T N i.castSucc)‖ₑ * ‖ext1 T X (ω, r)‖ₑ
          + ‖lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) r
            - lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N i.castSucc)‖ₑ
          + ‖lqEta cα cx cg T (gridTime T N i.castSucc) / cα‖ₑ
            * ∫⁻ v in Set.Icc (gridTime T N i.castSucc) (gridTime T N i.succ),
              ‖ext1 T Y (ω, v)‖ₑ) := by
  set t := gridTime T N i.castSucc
  set t' := gridTime T N i.succ
  set τ := stepSize T N
  set η := lqEta cα cx cg T
  set ξ := lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P)
  have htt : t' - t = τ := gridTime_succ_sub i
  have ht : t ∈ Set.Icc 0 T := MVFBSDE.gridTime_mem_Icc hT hN
    (by simp only [Fin.val_castSucc]; omega)
  have ht' : t' ∈ Set.Icc 0 T := MVFBSDE.gridTime_mem_Icc hT hN
    (by simp only [Fin.val_succ]; omega)
  have htt' : t ≤ t' := gridTime_castSucc_le_succ hT i
  have hsub : Set.Icc t t' ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht.1 ht'.2
  filter_upwards [lq_forward_coord S hsol ht, lq_forward_coord S hsol ht', contW_ae_eq S t,
    contW_ae_eq S t', lq_integrableOn_Y S hsol hcα,
    lq_ae_ae_decouple S hsol hdec hcα hcx hh hcg hT, lq_ae_ae_forward S hsol]
    with ω hXt hXt' hWt hWt' hYi hdd hff
  set y : ℝ → ℝ := fun v => ext1 T Y (ω, v)
  set F : ℝ → ℝ := fun r => y r - η t * X t ω 0 - ξ t - s * η t * lqIncr S t (ω, r)
  have hYc : IntegrableOn y (Set.Ioc t t') := hYi.mono_set (Set.Ioc_subset_Icc_self.trans hsub)
  have hWc : IntegrableOn (fun r => lqIncr S t (ω, r)) (Set.Ioc t t') := by
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    exact ((continuous_contW S ω).sub (continuous_const (y := contW S t ω))).integrableOn_Icc
  have hvol : volume.real (Set.Ioc t t') = τ := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; exact htt
  have hfin : volume (Set.Ioc t t') ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hIF : ∫ r in Set.Ioc t t', F r = (∫ r in Set.Ioc t t', y r) - τ * (η t * X t ω 0 + ξ t)
      - s * η t * ∫ r in Set.Ioc t t', lqIncr S t (ω, r) := by
    have h1 : ∫ r in Set.Ioc t t', F r = (∫ r in Set.Ioc t t', (y r - s * η t * lqIncr S t (ω, r)))
        - ∫ _ in Set.Ioc t t', (η t * X t ω 0 + ξ t) := by
      have := integral_sub (μ := volume.restrict (Set.Ioc t t'))
        (f := fun r => y r - s * η t * lqIncr S t (ω, r)) (g := fun _ => η t * X t ω 0 + ξ t)
        (hYc.sub (hWc.const_mul _)) (integrableOn_const hfin)
      rw [← this]
      congr 1; funext r; simp only [F]; ring
    have h2 := integral_sub (μ := volume.restrict (Set.Ioc t t')) (f := y)
        (g := fun r => s * η t * lqIncr S t (ω, r)) hYc (hWc.const_mul _)
    rw [h1, h2, integral_const_mul, setIntegral_const, hvol, smul_eq_mul]
    ring
  have hdiff := setIntegral_Ioc_sub (T := T) hYi ht.1 htt' ht'.2
  have hres : lqRes P S x0 T cα s cx h cg X Y N i ω = -(1 / cα) * ∫ r in Set.Ioc t t', F r := by
    rw [hIF]
    simp only [lqRes, lqErr, lqNoise, lqEU_succ, lqIncr]
    rw [← hWt, ← hWt', hXt, hXt']
    rw [← hdiff]
    field_simp
    ring
  rw [hres, enorm_mul, enorm_neg]
  refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_mono_set Set.Ioc_subset_Icc_self).trans (lintegral_mono_ae ?_))) _
  have hdd' := ae_restrict_of_ae_restrict_of_subset hsub hdd
  have hff' := ae_restrict_of_ae_restrict_of_subset hsub hff
  filter_upwards [hdd', hff', ae_restrict_mem measurableSet_Icc] with r hr1 hr2 hr
  have hr0 : r ∈ Set.Icc 0 T := hsub hr
  have hXt0 : X t ω 0 = ext1 T X (ω, t) := (ext1_of_mem ht).symm
  have hdr := setIntegral_Ioc_sub (T := T) hYi ht.1 hr.1 hr0.2
  have hFr : F r = (η r - η t) * ext1 T X (ω, r) + (ξ r - ξ t)
      - η t / cα * ∫ v in Set.Ioc t r, ext1 T Y (ω, v) := by
    simp only [F, y, lqIncr]
    rw [hr1, ← hdr, hXt, hr2]
    field_simp
    ring
  rw [hFr]
  refine enorm_sub_le.trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
  · rw [enorm_mul]
  · rw [enorm_mul]
    exact mul_le_mul_right (enorm_setIntegral_Ioc_le le_rfl hr.2) _

/-- The constant `D` of the bound `𝔼|S_i|² ≤ D τ⁴` of the drift local term. -/
def lqDS (P : Measure Ω) (x0 T cα s cx h cg : ℝ) (Y : ℝ → Ω → Vec 1) (Lη Lξ : ℝ) : ℝ≥0∞ :=
  ‖1 / cα‖ₑ ^ 2 * (4 * (ENNReal.ofReal Lη ^ 2 * lqBX P x0 T cα s Y + ENNReal.ofReal Lξ ^ 2
    + ENNReal.ofReal (lqEtaMax cα cx cg / cα) ^ 2 * lqBY P x0 T cα s cx h cg Y))

lemma meanSq_lqRes_le (hT : 0 ≤ T) (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h) (hcg : 0 ≤ cg)
    {Lη Lξ : ℝ} (hLη0 : 0 ≤ Lη) (hLξ0 : 0 ≤ Lξ)
    (hLη : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      |lqEta cα cx cg T t - lqEta cα cx cg T r| ≤ Lη * |t - r|)
    (hLξ : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T, t ≤ r →
      |lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) r
        - lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) t| ≤ Lξ * (r - t))
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    meanSq P (lqRes P S x0 T cα s cx h cg X Y N i)
      ≤ lqDS P x0 T cα s cx h cg Y Lη Lξ * ENNReal.ofReal (stepSize T N) ^ 4 := by
  set t := gridTime T N i.castSucc
  set t' := gridTime T N i.succ
  set τ := stepSize T N
  set η := lqEta cα cx cg T
  set ξ := lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P)
  set H := lqEtaMax cα cx cg
  have htt : t' - t = τ := gridTime_succ_sub i
  have ht : t ∈ Set.Icc 0 T := MVFBSDE.gridTime_mem_Icc hT hN
    (by simp only [Fin.val_castSucc]; omega)
  have ht' : t' ∈ Set.Icc 0 T := MVFBSDE.gridTime_mem_Icc hT hN
    (by simp only [Fin.val_succ]; omega)
  have hsub : Set.Icc t t' ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht.1 ht'.2
  have hτ : 0 ≤ τ := by linarith [gridTime_castSucc_le_succ hT i]
  have hXm := measurable_ext1 hsol.X_mem
  have hYm := measurable_ext1 hsol.Y_mem
  set X1 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Set.Icc t t', ‖ext1 T X (ω, r)‖ₑ
  set Y1 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Set.Icc t t', ‖ext1 T Y (ω, r)‖ₑ
  have hX1 : Measurable X1 := hXm.enorm.lintegral_prod_right'
  have hY1 : Measurable Y1 := hYm.enorm.lintegral_prod_right'
  set a := ENNReal.ofReal Lη * ENNReal.ofReal τ
  set b := ENNReal.ofReal Lξ * ENNReal.ofReal τ
  set c := ENNReal.ofReal (H / cα)
  have hpt : ∀ᵐ ω ∂P, ‖lqRes P S x0 T cα s cx h cg X Y N i ω‖ₑ
      ≤ ‖1 / cα‖ₑ * (a * X1 ω + b * ENNReal.ofReal τ + c * Y1 ω * ENNReal.ofReal τ) := by
    filter_upwards [lqRes_enorm_le S hsol hdec hT hcα hcx hh hcg hN i] with ω hω
    refine hω.trans (mul_le_mul_right ?_ _)
    have hg : Measurable fun r => a * ‖ext1 T X (ω, r)‖ₑ + b + c * Y1 ω :=
      (((hXm.comp measurable_prodMk_left).enorm.const_mul a).add measurable_const).add
        measurable_const
    calc _ ≤ ∫⁻ r in Set.Icc t t', (a * ‖ext1 T X (ω, r)‖ₑ + b + c * Y1 ω) := by
          refine setLIntegral_mono hg fun r hr => ?_
          have hr0 := hsub hr
          have h1 : ‖η r - η t‖ₑ ≤ a := by
            rw [Real.enorm_eq_ofReal_abs]
            refine (ENNReal.ofReal_le_ofReal ((hLη r hr0 t ht).trans ?_)).trans_eq
              (ENNReal.ofReal_mul hLη0)
            rw [abs_of_nonneg (by linarith [hr.1])]
            exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) hLη0
          have h2 : ‖ξ r - ξ t‖ₑ ≤ b := by
            rw [Real.enorm_eq_ofReal_abs]
            refine (ENNReal.ofReal_le_ofReal ((hLξ t ht r hr0 hr.1).trans ?_)).trans_eq
              (ENNReal.ofReal_mul hLξ0)
            exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) hLξ0
          have h3 : ‖η t / cα‖ₑ ≤ c := by
            rw [Real.enorm_eq_ofReal_abs, abs_div, abs_of_pos hcα]
            exact ENNReal.ofReal_le_ofReal
              (div_le_div_of_nonneg_right (abs_lqEta_le hcα hcx hcg ht.2) hcα.le)
          gcongr
      _ = a * X1 ω + b * ENNReal.ofReal τ + c * Y1 ω * ENNReal.ofReal τ := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top), setLIntegral_const,
            setLIntegral_const, Real.volume_Icc, htt]
  have hEX := lintegral_sq_cell_le hsol.X_mem (fun r hr => lq_meanSq_X_le S hsol hr) ht.1 ht'.2
  have hEY := lintegral_sq_cell_le hsol.Y_mem
    (fun r hr => lq_meanSq_Y_le S hsol hdec hcα hcx hh hcg hr) ht.1 ht'.2
  rw [htt] at hEX hEY
  calc meanSq P (lqRes P S x0 T cα s cx h cg X Y N i)
      ≤ ∫⁻ ω, ‖1 / cα‖ₑ ^ 2 * (4 * (a ^ 2 * X1 ω ^ 2 + (b * ENNReal.ofReal τ) ^ 2
          + (c * ENNReal.ofReal τ) ^ 2 * Y1 ω ^ 2)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with ω hω
        calc ‖lqRes P S x0 T cα s cx h cg X Y N i ω‖ₑ ^ 2
            ≤ (‖1 / cα‖ₑ
                * (a * X1 ω + b * ENNReal.ofReal τ + c * Y1 ω * ENNReal.ofReal τ)) ^ 2 := by
              gcongr
          _ ≤ ‖1 / cα‖ₑ ^ 2 * (4 * ((a * X1 ω) ^ 2 + (b * ENNReal.ofReal τ) ^ 2
                + (c * Y1 ω * ENNReal.ofReal τ) ^ 2)) := by
              rw [mul_pow]; gcongr; exact ennreal_sq_add3_le_four _ _ _
          _ = _ := by ring
    _ = ‖1 / cα‖ₑ ^ 2 * (4 * (a ^ 2 * ∫⁻ ω, X1 ω ^ 2 ∂P + (b * ENNReal.ofReal τ) ^ 2
          + (c * ENNReal.ofReal τ) ^ 2 * ∫⁻ ω, Y1 ω ^ 2 ∂P)) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_right _ ((hY1.pow_const 2).const_mul _),
          lintegral_add_right _ measurable_const, lintegral_const_mul _ (hX1.pow_const 2),
          lintegral_const_mul _ (hY1.pow_const 2), lintegral_const, measure_univ, mul_one]
    _ ≤ ‖1 / cα‖ₑ ^ 2 * (4 * (a ^ 2 * (ENNReal.ofReal τ * (ENNReal.ofReal τ
          * lqBX P x0 T cα s Y)) + (b * ENNReal.ofReal τ) ^ 2 + (c * ENNReal.ofReal τ) ^ 2
          * (ENNReal.ofReal τ * (ENNReal.ofReal τ * lqBY P x0 T cα s cx h cg Y)))) := by
        gcongr
    _ = _ := by unfold lqDS; ring

/-- The one-step recursion `𝔼 e_{i+1}² ≤ e^{(1 + 2H/c_α) τ} 𝔼 e_i² + F τ³` of the Euler error. -/
lemma meanSq_lqErr_succ_le (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h)
    (hcg : 0 ≤ cg) {Lη Lξ : ℝ} (hLη0 : 0 ≤ Lη) (hLξ0 : 0 ≤ Lξ)
    (hLη : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      |lqEta cα cx cg T t - lqEta cα cx cg T r| ≤ Lη * |t - r|)
    (hLξ : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T, t ≤ r →
      |lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) r
        - lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) t| ≤ Lξ * (r - t))
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    meanSq P (lqErr P S x0 T cα s cx h cg X Y N i.succ)
      ≤ ENNReal.ofReal (Real.exp ((1 + 2 * (lqEtaMax cα cx cg / cα)) * stepSize T N))
          * meanSq P (lqErr P S x0 T cα s cx h cg X Y N i.castSucc)
        + ENNReal.ofReal (1 + T) * (ENNReal.ofReal ((|s| * lqEtaMax cα cx cg / cα) ^ 2)
          + lqDS P x0 T cα s cx h cg Y Lη Lξ) * ENNReal.ofReal (stepSize T N) ^ 3 := by
  set τ := stepSize T N
  set H := lqEtaMax cα cx cg
  set A := H / cα
  set η := lqEta cα cx cg T (gridTime T N i.castSucc)
  set q := 1 - τ * η / cα
  set e := lqErr P S x0 T cα s cx h cg X Y N i.castSucc
  set e' := lqErr P S x0 T cα s cx h cg X Y N i.succ
  set J := lqNoise S T cα s cx cg N i
  set R := lqRes P S x0 T cα s cx h cg X Y N i
  have hτ : 0 < τ := div_pos hT (by exact_mod_cast hN)
  have hτT : τ ≤ T := div_le_self hT.le (by exact_mod_cast hN)
  have ht : gridTime T N i.castSucc ∈ Set.Icc 0 T :=
    MVFBSDE.gridTime_mem_Icc hT.le hN (by simp only [Fin.val_castSucc]; omega)
  have he := lqErr_memLp S hsol hT.le hN i.castSucc
  have he' := lqErr_memLp S hsol hT.le hN i.succ
  have hJb := meanSq_lqNoise_le S hT.le hcα hcx hcg hN i (cx := cx) (s := s)
  have hJ : MemLp J 2 P := memLp_two_of_lintegral (measurable_lqNoise S N i).aestronglyMeasurable
    (hJb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)))
  have hR : AEMeasurable R P :=
    (he'.1.aemeasurable.sub (he.1.aemeasurable.const_mul _)).sub hJ.1.aemeasurable
  have horth := integral_lqErr_mul_lqNoise S hsol hT.le hN i
  have hRb := meanSq_lqRes_le S hsol hdec hT.le hcα hcx hh hcg hLη0 hLξ0 hLη hLξ hN i
  have hη0 : 0 ≤ η := lqEta_nonneg hcα hcx hcg ht.2
  have hηH : η ≤ H := lqEta_le hcα hcx hcg ht.2
  have hq : q ^ 2 ≤ (1 + A * τ) ^ 2 := by
    have h1 : τ * η / cα ≤ A * τ := by
      rw [div_le_iff₀ hcα]; simp only [A]; field_simp; nlinarith
    have h2 : 0 ≤ τ * η / cα := by positivity
    exact sq_le_sq' (by simp only [q]; linarith) (by simp only [q]; nlinarith)
  have hρ : (1 + τ) * q ^ 2 ≤ Real.exp ((1 + 2 * A) * τ) := by
    have hA : 0 ≤ A := div_nonneg (lqEtaMax_nonneg hcα hcx hcg) hcα.le
    have h1 : 1 + τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
    have h2 : 1 + A * τ ≤ Real.exp (A * τ) := by linarith [Real.add_one_le_exp (A * τ)]
    have h3 : (1 + A * τ) ^ 2 ≤ Real.exp (A * τ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [show (1 + 2 * A) * τ = τ + A * τ + A * τ by ring, Real.exp_add, Real.exp_add]
    calc (1 + τ) * q ^ 2 ≤ Real.exp τ * Real.exp (A * τ) ^ 2 :=
          mul_le_mul h1 (hq.trans h3) (sq_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have e1 : e' = fun ω => (q * e ω + J ω) + R ω := funext fun ω => by simp only [R, lqRes]; ring
  calc meanSq P e' = meanSq P (fun ω => (q * e ω + J ω) + R ω) := by rw [e1]
    _ ≤ ENNReal.ofReal (1 + τ) * meanSq P (fun ω => q * e ω + J ω)
          + ENNReal.ofReal (1 + 1 / τ) * meanSq P R := meanSq_add_weighted_le P _ _ hR hτ
    _ = ENNReal.ofReal ((1 + τ) * q ^ 2) * meanSq P e + ENNReal.ofReal (1 + τ) * meanSq P J
          + ENNReal.ofReal (1 + 1 / τ) * meanSq P R := by
        rw [meanSq_add_of_orth he hJ horth, ENNReal.ofReal_mul (by linarith)]; ring
    _ ≤ ENNReal.ofReal (Real.exp ((1 + 2 * A) * τ)) * meanSq P e
          + ENNReal.ofReal (1 + T) * (ENNReal.ofReal ((|s| * H / cα) ^ 2) * ENNReal.ofReal τ ^ 3)
          + ENNReal.ofReal (1 + 1 / τ) * (lqDS P x0 T cα s cx h cg Y Lη Lξ
            * ENNReal.ofReal τ ^ 4) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp ((1 + 2 * A) * τ)) * meanSq P e
          + ENNReal.ofReal (1 + T) * (ENNReal.ofReal ((|s| * H / cα) ^ 2) * ENNReal.ofReal τ ^ 3)
          + ENNReal.ofReal ((1 + 1 / τ) * τ) * (lqDS P x0 T cα s cx h cg Y Lη Lξ
            * ENNReal.ofReal τ ^ 3) := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ ENNReal.ofReal (Real.exp ((1 + 2 * A) * τ)) * meanSq P e
          + ENNReal.ofReal (1 + T) * (ENNReal.ofReal ((|s| * H / cα) ^ 2) * ENNReal.ofReal τ ^ 3)
          + ENNReal.ofReal (1 + T) * (lqDS P x0 T cα s cx h cg Y Lη Lξ
            * ENNReal.ofReal τ ^ 3) := by
        gcongr
        rw [add_mul, one_div, inv_mul_cancel₀ hτ.ne', one_mul]
        linarith
    _ = _ := by ring

omit hdec in
lemma meanSq_lqErr_zero (hT : 0 ≤ T) (N : ℕ) :
    meanSq P (lqErr P S x0 T cα s cx h cg X Y N 0) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hg : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [lq_forward_coord S hsol h0, contW_ae_eq S 0, (S.motion.W 0).initial_zero]
    with ω h1 h2 h3
  simp only [lqErr, hg, h1, h2, h3, lqEU, lqXMS, Fin.induction_zero, Set.Ioc_self,
    Measure.restrict_empty, integral_zero_measure]
  simp

/-- **The strong error of `X^MS`.** For a solution of (5.1) with `c_g ≥ 0` along whose paths
`Y_t = η_t X_t + ξ_t` almost surely at each time, there is `K > 0` such that
`𝔼|X_{t_i} - X^MS_i|² + 𝔼|Y_{t_i} - η_{t_i} X^MS_i - ξ_{t_i}|² ≤ (K/N)²` for all `N ≥ 1` and
`i ≤ N`. -/
theorem lq_strong_euler (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 ≤ h)
    (hcg : 0 ≤ cg) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ i : Fin (N + 1),
      meanSq P (fun ω => X (gridTime T N i) ω 0
          - lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N
            (fun i ω => S.gridW T N i ω 0) i ω)
        + meanSq P (fun ω => Y (gridTime T N i) ω 0
          - (lqEta cα cx cg T (gridTime T N i) * lqXMS cα s x0 cx h cg T
              (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0) i ω
            + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N i)))
        ≤ ENNReal.ofReal ((K / N) ^ 2) := by
  obtain ⟨Lη, hLη0, hLη⟩ := lqEta_lipschitz hcα hcx hcg (T := T)
  obtain ⟨Lξ, hLξ0, hLξ⟩ := lq_xi_lipschitz S hsol hdec hcα hcx hh hcg hT.le
  set H := lqEtaMax cα cx cg
  set A := H / cα
  set F := ENNReal.ofReal (1 + T) * (ENNReal.ofReal ((|s| * H / cα) ^ 2)
    + lqDS P x0 T cα s cx h cg Y Lη Lξ)
  have hF : F ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ?_⟩)
    unfold lqDS
    have hBX := lqBX_lt_top (x0 := x0) (cα := cα) (s := s) hsol.Y_mem
    have hBY := lqBY_lt_top (x0 := x0) (cα := cα) (s := s) (cx := cx) (h := h) (cg := cg)
      hsol.Y_mem
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hBX.ne, ENNReal.pow_ne_top
          ENNReal.ofReal_ne_top⟩, ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            hBY.ne⟩))
  set Fr := F.toReal
  have hFr : ENNReal.ofReal Fr = F := ENNReal.ofReal_toReal hF
  have hFr0 : 0 ≤ Fr := ENNReal.toReal_nonneg
  have hH0 : 0 ≤ H := lqEtaMax_nonneg hcα hcx hcg
  set E := Real.exp ((1 + 2 * A) * T)
  set C0 := (1 + H ^ 2) * E * Fr * T ^ 3
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨1 + √C0, by positivity, fun N hN j => ?_⟩
  set τ := stepSize T N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hτ0 : 0 ≤ τ := div_nonneg hT.le hN0.le
  set ρ := Real.exp ((1 + 2 * A) * τ)
  have hρ1 : 1 ≤ ρ := Real.one_le_exp (mul_nonneg (by positivity) hτ0)
  -- the discrete Gronwall inequality
  have hv : ∀ k : Fin (N + 1), meanSq P (lqErr P S x0 T cα s cx h cg X Y N k)
      ≤ (k : ℕ) * ENNReal.ofReal (ρ ^ (k : ℕ)) * (F * ENNReal.ofReal τ ^ 3) := by
    intro k
    induction k using Fin.induction with
    | zero => rw [meanSq_lqErr_zero S hsol hT.le N]; exact bot_le
    | succ i ih =>
      refine (meanSq_lqErr_succ_le S hsol hdec hT hcα hcx hh hcg hLη0 hLξ0 hLη hLξ hN i).trans ?_
      have h1 : ENNReal.ofReal ρ * ((i.castSucc : ℕ) * ENNReal.ofReal (ρ ^ (i.castSucc : ℕ))
          * (F * ENNReal.ofReal τ ^ 3)) = (i : ℕ) * ENNReal.ofReal (ρ ^ ((i : ℕ) + 1))
            * (F * ENNReal.ofReal τ ^ 3) := by
        rw [Fin.val_castSucc, pow_succ ρ, ENNReal.ofReal_mul (by positivity)]; ring
      have h2 : F * ENNReal.ofReal τ ^ 3
          ≤ ENNReal.ofReal (ρ ^ ((i : ℕ) + 1)) * (F * ENNReal.ofReal τ ^ 3) :=
        le_mul_of_one_le_left bot_le (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ1))
      calc ENNReal.ofReal ρ * meanSq P (lqErr P S x0 T cα s cx h cg X Y N i.castSucc)
            + F * ENNReal.ofReal τ ^ 3
          ≤ ENNReal.ofReal ρ * ((i.castSucc : ℕ) * ENNReal.ofReal (ρ ^ (i.castSucc : ℕ))
            * (F * ENNReal.ofReal τ ^ 3)) + F * ENNReal.ofReal τ ^ 3 := by gcongr
        _ ≤ (i : ℕ) * ENNReal.ofReal (ρ ^ ((i : ℕ) + 1)) * (F * ENNReal.ofReal τ ^ 3)
            + ENNReal.ofReal (ρ ^ ((i : ℕ) + 1)) * (F * ENNReal.ofReal τ ^ 3) := by
          rw [h1]; gcongr
        _ = ((i.succ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ (i.succ : ℕ))
            * (F * ENNReal.ofReal τ ^ 3) := by
          rw [Fin.val_succ, Nat.cast_succ]; ring
  have hj := MVFBSDE.gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 j.2)
  have hρN : ρ ^ (j : ℕ) ≤ E := by
    calc ρ ^ (j : ℕ) ≤ ρ ^ N := pow_le_pow_right₀ hρ1 (Nat.lt_succ_iff.1 j.2)
      _ = E := by
        rw [← Real.exp_nat_mul]; congr 1
        simp only [τ, stepSize]; field_simp
  have hej : meanSq P (lqErr P S x0 T cα s cx h cg X Y N j)
      ≤ (N : ℝ≥0∞) * ENNReal.ofReal E * (F * ENNReal.ofReal τ ^ 3) :=
    (hv j).trans (by
      gcongr
      · exact_mod_cast Nat.lt_succ_iff.1 j.2)
  -- the `Y` part along the decoupling field
  have hYj : meanSq P (fun ω => Y (gridTime T N j) ω 0
      - (lqEta cα cx cg T (gridTime T N j) * lqXMS cα s x0 cx h cg T
          (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0) j ω
        + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N j)))
      ≤ ENNReal.ofReal (H ^ 2) * meanSq P (lqErr P S x0 T cα s cx h cg X Y N j) := by
    calc _ = ∫⁻ ω, ‖lqEta cα cx cg T (gridTime T N j)‖ₑ ^ 2
          * ‖lqErr P S x0 T cα s cx h cg X Y N j ω‖ₑ ^ 2 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hdec _ hj] with ω hω
          rw [hω, ← mul_pow, ← enorm_mul]
          congr 2
          simp only [lqErr, lqEU]
          rw [show lqGridW S T N = fun i ω => S.gridW T N i ω 0 from rfl]
          ring
      _ = ‖lqEta cα cx cg T (gridTime T N j)‖ₑ ^ 2
          * meanSq P (lqErr P S x0 T cα s cx h cg X Y N j) :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)
      _ ≤ _ := by
          gcongr
          rw [enorm_sq_eq_ofReal']
          have := abs_le.1 (abs_lqEta_le hcα hcx hcg hj.2)
          exact ENNReal.ofReal_le_ofReal (sq_le_sq' this.1 this.2)
  have hXj : meanSq P (fun ω => X (gridTime T N j) ω 0
      - lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N
        (fun i ω => S.gridW T N i ω 0) j ω) = meanSq P (lqErr P S x0 T cα s cx h cg X Y N j) :=
    rfl
  rw [hXj]
  calc meanSq P (lqErr P S x0 T cα s cx h cg X Y N j)
        + meanSq P (fun ω => Y (gridTime T N j) ω 0
          - (lqEta cα cx cg T (gridTime T N j) * lqXMS cα s x0 cx h cg T
              (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0) j ω
            + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N j)))
      ≤ (1 + ENNReal.ofReal (H ^ 2)) * meanSq P (lqErr P S x0 T cα s cx h cg X Y N j) := by
        rw [add_mul, one_mul]; gcongr
    _ ≤ (1 + ENNReal.ofReal (H ^ 2)) * ((N : ℝ≥0∞) * ENNReal.ofReal E
          * (F * ENNReal.ofReal τ ^ 3)) := by gcongr
    _ = ENNReal.ofReal ((1 + H ^ 2) * N * E * Fr * τ ^ 3) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow hτ0, hFr]
        ring
    _ ≤ ENNReal.ofReal (((1 + √C0) / N) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (1 + H ^ 2) * N * E * Fr * τ ^ 3 = C0 / (N : ℝ) ^ 2 := by
          simp only [C0, τ, stepSize]; field_simp
        rw [e, div_pow]
        gcongr
        have := Real.sq_sqrt hC0
        nlinarith [Real.sqrt_nonneg C0]

end Decoupled

end Grid

end MVFBSDE
