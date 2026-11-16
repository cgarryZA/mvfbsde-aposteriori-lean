/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5RateOutput
import MVFBSDEContinuous.PaperSpec.Section5OutputRobust

/-!
# The rate of (5.5) fails for outputs on an open set of samples, for every choice of minimiser

A refutation of `PaperSpec.lq_true_error_output_ae`, the rate `O(N^{-2})` of (5.5) of Section 5.1
(arXiv v3, lines 3478–3492) for the outputs of the hybrid algorithm, almost surely in the samples
and for some choice of the least-squares minimisers. The parameters are `x_0 = T = c_α = 1`,
`σ = 1/100`, `c_x = 4`, `h̄ = 3`, `c_g = 2` (so `η ≡ 2`), with `K = 3` indicator functions on the
computational interval `[0, 2]` of the paper, `Λ = 3` samples, one Picard iteration and the
initial guess `1/K` of line 3418.

* `rate_fails_near`: for `N ≥ 1000`, every approximation of the class (5.3) whose decoupling field
  is within `5τ` of `-5/2` (at `x_0` for `i = 0`, everywhere for `i ≥ 1`) has the right side of
  (5.5) above the left side by `0.9 τ`. The forward scheme is that of the constant field `-5/2`
  up to a perturbation bounded by `5τ`, which enters both sides of (5.5) at `t_N` through the
  common term `𝔼[(X_1 - X^MS_N) R]` (`meanSq_sub_add_le`); the Euler lag of the mean of `X^MS`
  gives the margin (`margin_near`).
* `picard_backward`, `picard_fields`: along sample paths within `τ/600` of the designed paths
  `posDes` (one path in each cell at every `t_i`, `1 ≤ i < N`, the two outer paths exchanging
  their cells at every step), each cell of every regression with `i ≥ 1` holds one sample point,
  so every least-squares minimiser has the same weights there (`argmin_three_single`); at `i = 0`
  the three points are `x_0` and only the weight of its cell enters the scheme
  (`argmin_three_all`). These weights are within `5τ` of `-5/2`.
* `lq_true_error_output_open`: for every `C` there is an `N` such that every realisation of the
  increments within `1/(6N²)` of `dWdes` and every choice of minimisers violate the bound.
* `lq_true_error_output_ae_false`: the refutation; the open set has positive probability under
  the Gaussian law `PaperSpec.sampleLaw` of the increments.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Fields close to a constant -/

omit [MeasurableSpace Ω] in
/-- The forward component of the hybrid scheme with `c_α = x_0 = T = 1` stays within `ε t_i` of
`1 + (5/2) t_i + σ(w_i - w_0)` when `|ŷ_i + 5/2| ≤ ε` wherever the scheme evaluates `ŷ_i`. -/
lemma hybridX_near (s ε : ℝ) (N : ℕ) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ (i : Fin N) (x : ℝ), ((i : ℕ) ≠ 0 ∨ x = 1) → |yh i x + 5 / 2| ≤ ε)
    (w : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) (ω : Ω) :
    |hybridX 1 s 1 1 N yh w i ω - (1 + 5 / 2 * gridTime 1 N i + s * (w i ω - w 0 ω))|
      ≤ ε * gridTime 1 N i := by
  induction i using Fin.induction with
  | zero => simp [hybridX, gridTime]
  | succ i ih =>
    have h0 : (i : ℕ) = 0 → hybridX 1 s 1 1 N yh w i.castSucc ω = 1 := fun h => by
      have : i.castSucc = 0 := Fin.ext (by simp [h])
      rw [this]; simp [hybridX]
    have hb : |yh i (hybridX 1 s 1 1 N yh w i.castSucc ω) + 5 / 2| ≤ ε := by
      by_cases h : (i : ℕ) = 0
      · exact hy i _ (Or.inr (h0 h))
      · exact hy i _ (Or.inl h)
    have e : hybridX 1 s 1 1 N yh w i.succ ω - (1 + 5 / 2 * gridTime 1 N i.succ
        + s * (w i.succ ω - w 0 ω)) = (hybridX 1 s 1 1 N yh w i.castSucc ω
          - (1 + 5 / 2 * gridTime 1 N i.castSucc + s * (w i.castSucc ω - w 0 ω)))
          - (yh i (hybridX 1 s 1 1 N yh w i.castSucc ω) + 5 / 2) * stepSize 1 N := by
      simp only [hybridX, Fin.induction_succ, gridTime, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    have hτ : 0 ≤ stepSize 1 N := by unfold stepSize; positivity
    have ht : gridTime 1 N i.succ = gridTime 1 N i.castSucc + stepSize 1 N := by
      simp only [gridTime, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    rw [e, ht]
    calc _ ≤ |hybridX 1 s 1 1 N yh w i.castSucc ω
          - (1 + 5 / 2 * gridTime 1 N i.castSucc + s * (w i.castSucc ω - w 0 ω))|
          + |(yh i (hybridX 1 s 1 1 N yh w i.castSucc ω) + 5 / 2) * stepSize 1 N| := abs_sub _ _
      _ ≤ ε * gridTime 1 N i.castSucc + ε * stepSize 1 N := by
          rw [abs_mul, abs_of_nonneg hτ]
          exact add_le_add ih (mul_le_mul_of_nonneg_right hb hτ)
      _ = _ := by ring

/-! ### Second moments of perturbed variables -/

omit [IsProbabilityMeasure P] in
lemma meanSq_eq_lintegral (F : Ω → ℝ) :
    meanSq P F = ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P := by
  unfold meanSq
  simp only [enorm_sq_eq_ofReal]

/-- `𝔼|F - R|² ≤ (1 + θ) 𝔼|F|² + (1 + 1/θ) Δ²` when `|R| ≤ Δ`. -/
lemma meanSq_sub_le (F R : Ω → ℝ) {θ Δ : ℝ} (hθ : 0 < θ) (hR : ∀ ω, |R ω| ≤ Δ) :
    meanSq P (fun ω => F ω - R ω)
      ≤ ENNReal.ofReal (1 + θ) * meanSq P F + ENNReal.ofReal ((1 + 1 / θ) * Δ ^ 2) := by
  rw [meanSq_eq_lintegral, meanSq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ ω, ENNReal.ofReal ((F ω - R ω) ^ 2) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (1 + θ) * ENNReal.ofReal (F ω ^ 2)
          + ENNReal.ofReal ((1 + 1 / θ) * Δ ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : R ω ^ 2 ≤ Δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR ω) 2
        have h2 : 0 ≤ (θ * F ω - R ω) ^ 2 := sq_nonneg _
        have h3 : (F ω - R ω) ^ 2 ≤ (1 + θ) * F ω ^ 2 + (1 + 1 / θ) * R ω ^ 2 := by
          have e : (1 + θ) * F ω ^ 2 + (1 + 1 / θ) * R ω ^ 2 - (F ω - R ω) ^ 2
              = (θ * F ω + R ω) ^ 2 / θ := by field_simp; ring
          have : 0 ≤ (θ * F ω + R ω) ^ 2 / θ := by positivity
          linarith
        have h4 : (1 + 1 / θ) * R ω ^ 2 ≤ (1 + 1 / θ) * Δ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- `(1 - θ) 𝔼|F|² ≤ 𝔼|F - R|² + (1/θ - 1) Δ²` when `|R| ≤ Δ`, `0 < θ ≤ 1`. -/
lemma meanSq_sub_ge (F R : Ω → ℝ) {θ Δ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : ∀ ω, |R ω| ≤ Δ) :
    ENNReal.ofReal (1 - θ) * meanSq P F
      ≤ meanSq P (fun ω => F ω - R ω) + ENNReal.ofReal ((1 / θ - 1) * Δ ^ 2) := by
  have hc : 0 ≤ 1 / θ - 1 := by rw [sub_nonneg, le_div_iff₀ hθ]; linarith
  rw [meanSq_eq_lintegral, meanSq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ ω, ENNReal.ofReal (1 - θ) * ENNReal.ofReal (F ω ^ 2) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal ((F ω - R ω) ^ 2) + ENNReal.ofReal ((1 / θ - 1) * Δ ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (sq_nonneg _)
          (mul_nonneg hc (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : R ω ^ 2 ≤ Δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR ω) 2
        have h3 : (1 - θ) * F ω ^ 2 ≤ (F ω - R ω) ^ 2 + (1 / θ - 1) * R ω ^ 2 := by
          have e : (F ω - R ω) ^ 2 + (1 / θ - 1) * R ω ^ 2 - (1 - θ) * F ω ^ 2
              = (θ * F ω - R ω) ^ 2 / θ := by field_simp; ring
          have : 0 ≤ (θ * F ω - R ω) ^ 2 / θ := by positivity
          linarith
        have h4 : (1 / θ - 1) * R ω ^ 2 ≤ (1 / θ - 1) * Δ ^ 2 := mul_le_mul_of_nonneg_left h1 hc
        linarith
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- The comparison of `𝔼|A - R|²` with `𝔼|B - R|²` for a common perturbation `|R| ≤ Δ` and
`A - B = d + E`: `𝔼|A - R|² + 𝔼|B|² ≤ 𝔼|B - R|² + 𝔼|A|² + 2Δ|d| + Δc + (Δ/c) 𝔼|E|²`. -/
lemma meanSq_sub_add_le (A B E R : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hE : Measurable E) {Δ c d : ℝ} (hΔ : 0 ≤ Δ) (hc : 0 < c) (hR : ∀ ω, |R ω| ≤ Δ)
    (hAB : ∀ ω, A ω - B ω = d + E ω) :
    meanSq P (fun ω => A ω - R ω) + meanSq P B ≤ meanSq P (fun ω => B ω - R ω)
      + (meanSq P A + ENNReal.ofReal (2 * Δ * |d| + Δ * c)
        + ENNReal.ofReal (Δ / c) * meanSq P E) := by
  simp only [meanSq_eq_lintegral]
  have hmA := (hA.pow_const 2).ennreal_ofReal
  have hmE := (hE.pow_const 2).ennreal_ofReal
  have hsplit : ∫⁻ ω, (ENNReal.ofReal (A ω ^ 2) + ENNReal.ofReal (2 * Δ * |d| + Δ * c)
      + ENNReal.ofReal (Δ / c) * ENNReal.ofReal (E ω ^ 2)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (A ω ^ 2) ∂P + ENNReal.ofReal (2 * Δ * |d| + Δ * c)
        + ∫⁻ ω, ENNReal.ofReal (Δ / c) * ENNReal.ofReal (E ω ^ 2) ∂P := by
    rw [lintegral_add_right _ (hmE.const_mul _), lintegral_add_right _ measurable_const,
      lintegral_const, measure_univ, mul_one]
  rw [lintegral_const_mul _ hmE] at hsplit
  rw [← hsplit, ← lintegral_add_right _ (hB.pow_const 2).ennreal_ofReal,
    ← lintegral_add_right _ (show Measurable fun ω => ENNReal.ofReal (A ω ^ 2)
      + ENNReal.ofReal (2 * Δ * |d| + Δ * c) + ENNReal.ofReal (Δ / c) * ENNReal.ofReal (E ω ^ 2)
      from (hmA.add measurable_const).add (hmE.const_mul _))]
  refine lintegral_mono fun ω => ?_
  have hd : 0 ≤ 2 * Δ * |d| + Δ * c := by positivity
  have hcE : 0 ≤ Δ / c * E ω ^ 2 := by positivity
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (sq_nonneg _) hd, ← ENNReal.ofReal_add (by positivity) hcE,
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hRA : |R ω * (A ω - B ω)| ≤ Δ * (|d| + |E ω|) := by
    rw [abs_mul, hAB ω]
    exact mul_le_mul (hR ω) (abs_add_le _ _) (abs_nonneg _) hΔ
  have hEc : 2 * |E ω| ≤ c + E ω ^ 2 / c := by
    have e : c + E ω ^ 2 / c - 2 * |E ω| = (c - |E ω|) ^ 2 / c := by
      field_simp; rw [← sq_abs (E ω)]; ring
    have : 0 ≤ (c - |E ω|) ^ 2 / c := by positivity
    linarith
  have e1 : (A ω - R ω) ^ 2 + B ω ^ 2 = (B ω - R ω) ^ 2 + A ω ^ 2 - 2 * (R ω * (A ω - B ω)) := by
    ring
  have h2 := neg_abs_le (R ω * (A ω - B ω))
  have e2 : Δ * (c + E ω ^ 2 / c) = Δ * c + Δ / c * E ω ^ 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hEc hΔ]

/-! ### Moments of the Ornstein–Uhlenbeck part for a general `σ` -/

variable (S : BrownianSetting P 1)

/-- `𝔼|U_t - σ W_t|² ≤ 4σ²` for `t ∈ [0, 1]`, `σ ≥ 0`. -/
lemma lintegral_lqU_sub_le_sq (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, ‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (4 * s ^ 2) := by
  calc ∫⁻ ω, ‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (4 * s ^ 2) * lqK S ω ^ 2 ∂P := by
        refine lintegral_mono fun ω => ?_
        have e : lqU S s t ω - s * contW S t ω = (-(2 * s)) * lqJ S t ω := by unfold lqU; ring
        rw [e, enorm_mul, mul_pow]
        have h2 : ‖-(2 * s)‖ₑ ^ 2 = ENNReal.ofReal (4 * s ^ 2) := by
          rw [enorm_sq_eq_ofReal]; congr 1; ring
        rw [h2]
        gcongr
        exact enorm_lqJ_le S ht ω
    _ = ENNReal.ofReal (4 * s ^ 2) * lqKappa S :=
        lintegral_const_mul _ ((measurable_lqK S).pow_const 2)
    _ ≤ ENNReal.ofReal (4 * s ^ 2) * 1 := by gcongr; exact lqKappa_le_one S
    _ = _ := mul_one _

/-- `𝔼|U_t|² ≤ 10σ²` for `t ∈ [0, 1]`, `σ ≥ 0`. -/
lemma meanSq_lqU_le (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    meanSq P (lqU S s t) ≤ ENNReal.ofReal (10 * s ^ 2) := by
  have hb : ∀ ω, ‖lqU S s t ω‖ₑ ^ 2 ≤
      2 * (‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 + ENNReal.ofReal (s ^ 2) * ‖contW S t ω‖ₑ ^ 2) :=
    fun ω => by
    have e2 : ‖s * contW S t ω‖ₑ ^ 2 = ENNReal.ofReal (s ^ 2) * ‖contW S t ω‖ₑ ^ 2 := by
      rw [enorm_mul, mul_pow, enorm_sq_eq_ofReal]
    refine le_trans ?_ ((ennreal_sq_add_le ‖lqU S s t ω - s * contW S t ω‖ₑ
      ‖s * contW S t ω‖ₑ).trans_eq (by rw [e2]))
    gcongr
    calc ‖lqU S s t ω‖ₑ = ‖(lqU S s t ω - s * contW S t ω) + s * contW S t ω‖ₑ := by ring_nf
      _ ≤ _ := enorm_add_le _ _
  unfold meanSq
  refine (lintegral_mono hb).trans ?_
  have hm : Measurable fun ω => ‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 :=
    ((measurable_lqU S s t).sub (measurable_const.mul (measurable_contW' S t))).enorm.pow_const 2
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_contW_sq S ht.1]
  calc 2 * (∫⁻ ω, ‖lqU S s t ω - s * contW S t ω‖ₑ ^ 2 ∂P
        + ENNReal.ofReal (s ^ 2) * ENNReal.ofReal t)
      ≤ 2 * (ENNReal.ofReal (4 * s ^ 2) + ENNReal.ofReal (s ^ 2) * ENNReal.ofReal 1) := by
        gcongr
        · exact lintegral_lqU_sub_le_sq S s ht
        · exact ht.2
    _ = ENNReal.ofReal (10 * s ^ 2) := by
        rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- `𝔼|U_t - σ(w_i - w_0)|² ≤ 4σ²` at a grid time `t = t_i`. -/
lemma meanSq_lqU_sub_gridW_le' (s : ℝ) {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    meanSq P (fun ω => lqU S s (gridTime 1 N i) ω
      - s * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) ≤ ENNReal.ofReal (4 * s ^ 2) := by
  refine le_trans (le_of_eq ?_) (lintegral_lqU_sub_le_sq S s (gridTime_mem_Icc hN i))
  refine lintegral_congr_ae ?_
  filter_upwards [gridW_zero_ae S 1 N, contW_ae_eq S (gridTime 1 N i)] with ω h0 hc
  rw [h0, gridW_zero_apply, ← hc, sub_zero]

lemma memLp_lqU_sub_gridW' {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (N + 1)) :
    MemLp (fun ω => lqU S s (gridTime 1 N i) ω
      - s * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) 2 P :=
  (memLp_lqU S hs hs1 (gridTime_mem_Icc hN i)).sub
    (((memLp_W S _).sub (memLp_W S _)).const_mul _)

lemma integral_lqU_sub_gridW' {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (N + 1)) :
    ∫ ω, (lqU S s (gridTime 1 N i) ω
      - s * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) ∂P = 0 := by
  have h1 := (memLp_lqU S (P := P) hs hs1 (gridTime_mem_Icc hN i)).integrable one_le_two
  have h2 : Integrable (fun ω => S.gridW 1 N i ω 0) P := (memLp_W S _).integrable one_le_two
  have h3 : Integrable (fun ω => S.gridW 1 N 0 ω 0) P := (memLp_W S _).integrable one_le_two
  have h4 : Integrable (fun ω => s * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) P :=
    (h2.sub h3).const_mul _
  rw [integral_sub h1 h4, integral_lqU S _ (gridTime_mem_Icc hN i),
    integral_const_mul, integral_sub h2 h3]
  simp only [gridW_zero_apply]
  rw [integral_W S (gridTime_one_nonneg _ _), integral_W S (gridTime_one_nonneg _ _)]
  ring

/-! ### The left side of (5.5) at `t_i`, `i < N` -/

lemma lqP_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) : lqP t ≤ 1 + 1 / 50 := by
  unfold lqP
  have h1 : exp t ≤ exp 1 := exp_le_exp.2 ht
  have h2 := exp_one_lt
  have h5 : lqA * exp t ≤ 1 / 200 * 2.7182818286 := by
    calc lqA * exp t ≤ 1 / 200 * exp t := by gcongr; exact lqA_le
      _ ≤ 1 / 200 * 2.7182818286 := by gcongr; linarith
  have h6 : exp (-4 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h6 lqB_pos.le
  linarith [lqB_le_one]

lemma ofReal_mul_add_add (k a b c : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal k * (ENNReal.ofReal a + ENNReal.ofReal b) + ENNReal.ofReal c
      = ENNReal.ofReal (k * (a + b) + c) := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_mul hk,
    ← ENNReal.ofReal_add (by positivity) hc]

variable {S} in
/-- The field bound of the forward scheme, at the parameters of this file. -/
lemma abs_hybridX_sub_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 ≤ ε) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ (i : Fin N) (x : ℝ), ((i : ℕ) ≠ 0 ∨ x = 1) → |yh i x + 5 / 2| ≤ ε)
    (i : Fin (N + 1)) (ω : Ω) :
    |hybridX 1 (1 / 100) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) i ω
      - (1 + 5 / 2 * gridTime 1 N i
        + 1 / 100 * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0))| ≤ ε :=
  (hybridX_near _ ε N hy _ i ω).trans (by
    have := (gridTime_mem_Icc hN i).2
    nlinarith)

/-- At a grid time `t_j`, `j < N`, `N ≥ 1000`, for a field within `5τ` of `-5/2`, the error of
the hybrid scheme at `σ = 1/100` is at most `56`. -/
lemma errAt_castSucc_le_near {N : ℕ} (hN : 1000 ≤ N) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ (i : Fin N) (x : ℝ), ((i : ℕ) ≠ 0 ∨ x = 1) → |yh i x + 5 / 2| ≤ 5 * stepSize 1 N)
    (j : Fin N) :
    meanSq P (fun ω => lqX S (1 / 100) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (hybridX 1 (1 / 100) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) j.castSucc ω))
      + meanSq P (fun ω => lqY S (1 / 100) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (hybridY 1 (1 / 100) 1 2 1 N yh (fun i ω => S.gridW 1 N i ω 0) j.castSucc ω))
      ≤ ENNReal.ofReal 56 := by
  have hN1 : 1 ≤ N := by omega
  set ε := 5 * stepSize 1 N with hε_def
  have hτ0 : 0 < stepSize 1 N := stepSize_one_pos hN1
  have hτ : stepSize 1 N ≤ 1 / 1000 := by
    rw [stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hε0 : 0 ≤ ε := by positivity
  set t := gridTime 1 N (Fin.castSucc j : Fin (N + 1)) with ht_def
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := gridTime_mem_Icc hN1 _
  set w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0 with hw
  set Xh := hybridX 1 (1 / 100) 1 1 N yh w with hXh
  set R : Ω → ℝ := fun ω => Xh j.castSucc ω
    - (1 + 5 / 2 * t + 1 / 100 * (w j.castSucc ω - w 0 ω)) with hR
  have hRb : ∀ ω, |R ω| ≤ ε := fun ω => abs_hybridX_sub_le hN1 hε0 hy _ ω
  set G : Ω → ℝ := fun ω => lqU S (1 / 100) t ω
    - 1 / 100 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0) with hG
  set R2 : Ω → ℝ := fun ω => yh j (Xh j.castSucc ω) + 5 / 2 with hR2
  have hR2b : ∀ ω, |R2 ω| ≤ ε := fun ω => by
    by_cases h : (j : ℕ) = 0
    · refine hy j _ (Or.inr ?_)
      have : j.castSucc = (0 : Fin (N + 1)) := Fin.ext (by simp [h])
      rw [hXh, this]; simp [hybridX]
    · exact hy j _ (Or.inl h)
  have eX : (fun ω => lqX S (1 / 100) t ω - oneVec (Xh j.castSucc ω))
      = fun ω => oneVec (((lqP t - 1 - 5 / 2 * t) + G ω) - R ω) := by
    funext ω
    rw [lqX, ← oneVec_sub]
    congr 1
    simp only [hR, hG, hw]
    ring
  have eY : (fun ω => lqY S (1 / 100) t ω
      - oneVec (hybridY 1 (1 / 100) 1 2 1 N yh w j.castSucc ω))
      = fun ω => oneVec (((lqQ t + 5 / 2) + 2 * lqU S (1 / 100) t ω) - R2 ω) := by
    funext ω
    simp only [hybridY, Fin.lastCases_castSucc, lqY, ← oneVec_sub]
    congr 1
    simp only [hR2, hXh]
    ring
  rw [eX, eY, meanSq_oneVec, meanSq_oneVec]
  have hU := memLp_lqU S (P := P) (s := 1 / 100) (by norm_num) (by norm_num) ht
  have hU0 := integral_lqU S (P := P) (1 / 100) ht
  have h2U : MemLp (fun ω => 2 * lqU S (1 / 100) t ω) 2 P := hU.const_mul 2
  have h2U0 : ∫ ω, 2 * lqU S (1 / 100) t ω ∂P = 0 := by rw [integral_const_mul, hU0, mul_zero]
  have hθ : (0 : ℝ) < 1 / 100 := by norm_num
  have h1 := meanSq_sub_le (P := P) (fun ω => (lqP t - 1 - 5 / 2 * t) + G ω) R hθ hRb
  have h2 := meanSq_sub_le (P := P) (fun ω => (lqQ t + 5 / 2) + 2 * lqU S (1 / 100) t ω) R2 hθ
    hR2b
  rw [meanSq_add_centered _ (memLp_lqU_sub_gridW' S (by norm_num) (by norm_num) hN1 _)
    (integral_lqU_sub_gridW' S (by norm_num) (by norm_num) hN1 _)] at h1
  rw [meanSq_add_centered _ h2U h2U0, meanSq_two_mul] at h2
  have hGb : meanSq P G ≤ ENNReal.ofReal (4 * (1 / 100) ^ 2) :=
    meanSq_lqU_sub_gridW_le' S (1 / 100) hN1 _
  have hUb : 4 * meanSq P (lqU S (1 / 100) t) ≤ ENNReal.ofReal (40 * (1 / 100) ^ 2) := by
    calc 4 * meanSq P (lqU S (1 / 100) t) ≤ 4 * ENNReal.ofReal (10 * (1 / 100) ^ 2) := by
          gcongr; exact meanSq_lqU_le S _ ht
      _ = _ := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hp := lqP_nonneg t
  have hp3 := lqP_le_one_add ht.1 ht.2
  have hq := abs_lqQ_le ht.2 ht.1
  rw [abs_le] at hq
  have ha : (lqP t - 1 - 5 / 2 * t) ^ 2 ≤ 12.25 := by nlinarith [ht.1, ht.2]
  have hb : (lqQ t + 5 / 2) ^ 2 ≤ 42.25 := by nlinarith
  have hε2 : ε ^ 2 ≤ 1 / 40000 := by
    have : ε ≤ 1 / 200 := by rw [hε_def]; linarith
    nlinarith
  calc _ ≤ (ENNReal.ofReal (1 + 1 / 100) * (ENNReal.ofReal ((lqP t - 1 - 5 / 2 * t) ^ 2)
          + ENNReal.ofReal (4 * (1 / 100) ^ 2)) + ENNReal.ofReal ((1 + 1 / (1 / 100)) * ε ^ 2))
        + (ENNReal.ofReal (1 + 1 / 100) * (ENNReal.ofReal ((lqQ t + 5 / 2) ^ 2)
          + ENNReal.ofReal (40 * (1 / 100) ^ 2))
          + ENNReal.ofReal ((1 + 1 / (1 / 100)) * ε ^ 2)) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = ENNReal.ofReal ((1 + 1 / 100) * ((lqP t - 1 - 5 / 2 * t) ^ 2 + 4 * (1 / 100) ^ 2)
          + (1 + 1 / (1 / 100)) * ε ^ 2 + ((1 + 1 / 100) * ((lqQ t + 5 / 2) ^ 2
          + 40 * (1 / 100) ^ 2) + (1 + 1 / (1 / 100)) * ε ^ 2)) := by
        rw [ofReal_mul_add_add _ _ _ _ (by norm_num) (sq_nonneg _) (by norm_num) (by positivity),
          ofReal_mul_add_add _ _ _ _ (by norm_num) (sq_nonneg _) (by norm_num) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal 56 := ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### The two sides of (5.5) at `t_N` -/

/-- `ouVar σ N ≤ σ²(1/(4(1 - 1/N)) + e^{-2})` for `N ≥ 2`. -/
lemma ouVar_le {N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    ouVar s N ≤ s ^ 2 * (1 / (4 * (1 - 1 / (N : ℝ))) + exp (-2)) := by
  unfold ouVar
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 ≤ (1 - 2 / (N : ℝ)) ^ N := pow_nonneg (one_sub_two_div_nonneg hN) N
  have hx1 : (1 - 2 / (N : ℝ)) ^ N ≤ exp (-2) := one_sub_two_div_pow_le hN
  have hd0 : 0 < 4 * (1 - 1 / (N : ℝ)) := by
    have : 1 / (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h3 : (1 - ((1 - 2 / (N : ℝ)) ^ N) ^ 2) / (4 * (1 - 1 / (N : ℝ)))
      ≤ 1 / (4 * (1 - 1 / (N : ℝ))) := by
    gcongr; nlinarith
  have := sq_nonneg s
  gcongr

/-- The numerical margin at `t_N`: for `N ≥ 1000` and `σ = 1/100`, with `x = (P_N - 7/2)² + ν_N`
and its counterpart `y` for the solution plus the perturbation terms, `x - y ≥ 0.18 τ`. -/
lemma margin_near {N : ℕ} (hN : 1000 ≤ N) :
    0.18 * stepSize 1 N ≤ ((lqPE N N - 7 / 2) ^ 2 + ouVar (1 / 100) N)
      - ((lqP 1 - 7 / 2) ^ 2 + ouVarLim (1 / 100)
        + (2 * (5 * stepSize 1 N) * |lqP 1 - lqPE N N| + 5 * stepSize 1 N * (1 / 100))
        + 5 * stepSize 1 N / (1 / 100) * (2 * (ouVarLim (1 / 100) + ouVar (1 / 100) N))) := by
  have hN8 : 8 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set K := stepSize 1 N with hK
  have hK0 : 0 < K := stepSize_one_pos (by omega)
  have hK1 : K ≤ 1 / 1000 := by
    rw [hK, stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) hN'
  obtain ⟨hu1, hu2⟩ := exp_neg_two_mem
  set u := exp (-2) with hu
  have h4 : exp (-4) = u ^ 2 := by rw [hu, sq, ← exp_add]; norm_num
  have hp1 := lqP_one_le
  have hp0 := lqP_nonneg 1
  have hB := lqB_ge
  have hd := lqPE_error_ge hN8 (le_refl N)
  rw [gridTime_one_self (by omega), h4] at hd
  have hρ : (1 - 2 * stepSize 1 N) ^ N ≤ u := by
    rw [one_sub_two_mul_stepSize]; exact one_sub_two_div_pow_le hN2
  set d := lqP 1 - lqPE N N with hd_def
  have hd0 : 3 * lqB * u ^ 2 * K * (1 - u) ≤ d := by
    refine le_trans ?_ hd
    have : 0 ≤ 3 * lqB * u ^ 2 * K := by have := lqB_pos; positivity
    nlinarith
  have hdpos : 0 ≤ d :=
    le_trans (mul_nonneg (by have := lqB_pos; positivity) (by linarith)) hd0
  have hPN : lqPE N N = lqP 1 - d := by rw [hd_def]; ring
  have hv := ouVar_ge hN2 (1 / 100)
  have hv' := ouVar_le hN2 (1 / 100)
  have h4N : 4 / (N : ℝ) = 4 * K := by rw [hK, stepSize_one_eq]; ring
  rw [h4N] at hv
  have h1N : 1 / (4 * (1 - 1 / (N : ℝ))) ≤ 0.2503 := by
    have : 1 / (N : ℝ) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hN'
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  set v := ouVar (1 / 100) N
  have hvu : v ≤ (1 / 100) ^ 2 * 0.3903 := by nlinarith
  have hlim : ouVarLim (1 / 100) = (1 / 100) ^ 2 * ((1 - u ^ 2) / 4 + u) := rfl
  have hlimu : ouVarLim (1 / 100) ≤ (1 / 100) ^ 2 * 0.39 := by rw [hlim]; nlinarith
  have hvl : -(1 / 100) ^ 2 * u * 4 * K ≤ v - ouVarLim (1 / 100) := by rw [hlim]; linarith
  have hc1 : 0.0156 ≤ u ^ 2 * (1 - u) := by nlinarith
  have hdK : 0.0465 * K ≤ d := by
    have : 0.0465 ≤ 3 * lqB * (u ^ 2 * (1 - u)) := by nlinarith
    nlinarith
  rw [hPN, abs_of_nonneg hdpos]
  have e1 : (lqP 1 - d - 7 / 2) ^ 2 - (lqP 1 - 7 / 2) ^ 2 = d * (7 - 2 * lqP 1) + d ^ 2 := by ring
  have hdd : d * 6.89 ≤ d * (7 - 2 * lqP 1 - 10 * K) := by
    apply mul_le_mul_of_nonneg_left _ hdpos; linarith
  have hd2 : 6.89 * (0.0465 * K) ≤ d * 6.89 := by linarith
  have hKv : 5 * K / (1 / 100) * (2 * (ouVarLim (1 / 100) + v)) ≤ 1000 * K * 0.00007803 := by
    have e : 5 * K / (1 / 100) * (2 * (ouVarLim (1 / 100) + v))
        = 1000 * K * (ouVarLim (1 / 100) + v) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have huK : (1 / 100) ^ 2 * u * 4 * K ≤ (1 / 100) ^ 2 * 0.14 * 4 * K := by
    have := mul_le_mul_of_nonneg_right hu2 hK0.le
    linarith
  have hsq := sq_nonneg d
  have e2 : d * (7 - 2 * lqP 1 - 10 * K) = d * (7 - 2 * lqP 1) - 2 * (5 * K) * d := by ring
  linarith

lemma toReal_le_of_add_le {a b : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : b ≠ ⊤)
    (h : a + ENNReal.ofReal x ≤ b + ENNReal.ofReal y) : a ≠ ⊤ ∧ a.toReal + x ≤ b.toReal + y := by
  have hR : b + ENNReal.ofReal y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hR (le_trans le_self_add h)
  refine ⟨ha, ?_⟩
  have := ENNReal.toReal_mono hR h
  rwa [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_add hb ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] at this

variable {S} in
/-- The two sides of (5.5) at `t_N` for a field within `5τ` of `-5/2`, `N ≥ 1000`, `σ = 1/100`:
the right side is at least a real `R ≥ 58.8`, and the left side at most `R - 0.9 τ`. -/
lemma terminal_near {N : ℕ} (hN : 1000 ≤ N) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ (i : Fin N) (x : ℝ), ((i : ℕ) ≠ 0 ∨ x = 1) → |yh i x + 5 / 2| ≤ 5 * stepSize 1 N) :
    let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
    let Xh := hybridX 1 (1 / 100) 1 1 N yh w
    let Yh := hybridY 1 (1 / 100) 1 2 1 N yh w
    let m : ℝ → ℝ := fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P
    let XMS := lqXMS 1 (1 / 100) 1 4 3 2 1 m N w
    let LN := meanSq P (fun ω => lqX S (1 / 100) (gridTime 1 N (Fin.last N)) ω
        - oneVec (Xh (Fin.last N) ω))
      + meanSq P (fun ω => lqY S (1 / 100) (gridTime 1 N (Fin.last N)) ω
        - oneVec (Yh (Fin.last N) ω))
    let RN := meanSq P (fun ω => XMS (Fin.last N) ω - Xh (Fin.last N) ω)
      + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N)) * XMS (Fin.last N) ω
        + lqXi 1 4 3 2 1 m (gridTime 1 N (Fin.last N)) - Yh (Fin.last N) ω)
    ∃ Rr : ℝ, ENNReal.ofReal Rr ≤ RN ∧ 58.8 ≤ Rr
      ∧ LN ≤ ENNReal.ofReal (Rr - 0.9 * stepSize 1 N) := by
  intro w Xh Yh m XMS LN RN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  set ε := 5 * stepSize 1 N with hε_def
  have hτ0 : 0 < stepSize 1 N := stepSize_one_pos hN1
  have hτ : stepSize 1 N ≤ 1 / 1000 := by
    rw [stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hε0 : 0 ≤ ε := by positivity
  have h1 : gridTime 1 N (Fin.last N : ℕ) = 1 := by
    rw [Fin.val_last]; exact gridTime_one_self hN1
  have hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, m r = lqQ r :=
    fun r hr => integral_lqY S (by norm_num) (by norm_num) hr
  set R : Ω → ℝ := fun ω => Xh (Fin.last N) ω
    - (1 + 5 / 2 * gridTime 1 N (Fin.last N) + 1 / 100 * (w (Fin.last N) ω - w 0 ω)) with hR
  have hRb : ∀ ω, |R ω| ≤ ε := fun ω => abs_hybridX_sub_le hN1 hε0 hy _ ω
  set G : Ω → ℝ := fun ω => lqU S (1 / 100) 1 ω
    - 1 / 100 * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω) with hG
  set H : Ω → ℝ := ouD S N (1 / 100) with hH
  set A : Ω → ℝ := fun ω => (lqP 1 - 7 / 2) + G ω with hA
  set B : Ω → ℝ := fun ω => (lqPE N N - 7 / 2) + H ω with hB
  have hw : ∀ ω, w (Fin.last N) ω = (S.motion.W 0).W 1 ω ∧ w 0 ω = (S.motion.W 0).W 0 ω :=
    fun ω => by
    simp only [w, gridW_zero_apply, Fin.val_last, Fin.val_zero]
    rw [gridTime_one_self hN1]
    simp [gridTime]
  have hXMS : ∀ ω, XMS (Fin.last N) ω = lqPE N N + ouV S N (1 / 100) N ω := fun ω =>
    (lqXMS_eq_add S (1 / 100) hN1 hm (Fin.last N) ω).trans (by rw [Fin.val_last])
  have hwg : ∀ ω, wg S N N ω = (S.motion.W 0).W 1 ω ∧ wg S N 0 ω = (S.motion.W 0).W 0 ω :=
    fun ω => by
    simp only [wg]; rw [gridTime_one_self hN1]; simp [gridTime]
  -- the left side
  have eLX : (fun ω => lqX S (1 / 100) (gridTime 1 N (Fin.last N)) ω
      - oneVec (Xh (Fin.last N) ω)) = fun ω => oneVec (A ω - R ω) := by
    funext ω
    rw [lqX, ← oneVec_sub]
    congr 1
    simp only [hA, hG, hR, h1, (hw ω).1, (hw ω).2]
    ring
  have eLY : (fun ω => lqY S (1 / 100) (gridTime 1 N (Fin.last N)) ω
      - oneVec (Yh (Fin.last N) ω)) = fun ω => oneVec (2 * (A ω - R ω)) := by
    funext ω
    simp only [Yh, hybridY, Fin.lastCases_last, lqY, ← oneVec_sub]
    congr 1
    simp only [hA, hG, hR, h1, (hw ω).1, (hw ω).2, lqQ_one]
    ring
  have hLN : LN = 5 * meanSq P (fun ω => A ω - R ω) := by
    simp only [LN]
    rw [eLX, eLY, meanSq_oneVec, meanSq_oneVec, meanSq_two_mul]
    ring
  -- the right side
  have eR1 : (fun ω => XMS (Fin.last N) ω - Xh (Fin.last N) ω) = fun ω => B ω - R ω := by
    funext ω
    simp only [hXMS, hB, hH, hR, ouD, (hwg ω).1, (hwg ω).2, h1, (hw ω).1, (hw ω).2]
    ring
  have eR2 : (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N)) * XMS (Fin.last N) ω
      + lqXi 1 4 3 2 1 m (gridTime 1 N (Fin.last N)) - Yh (Fin.last N) ω)
      = fun ω => 2 * (B ω - R ω) := by
    funext ω
    rw [lqEta_two, lqXi_two hm (gridTime_mem_Icc hN1 _)]
    simp only [h1, lqQ_one, Yh, hybridY, Fin.lastCases_last]
    have := congrFun eR1 ω
    linear_combination 2 * this
  have hRN : RN = 5 * meanSq P (fun ω => B ω - R ω) := by
    simp only [RN]
    rw [eR1, eR2, meanSq_two_mul]
    ring
  -- second moments
  have hGm : MemLp G 2 P := (memLp_lqU S (by norm_num) (by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)).sub (((memLp_W S _).sub (memLp_W S _)).const_mul _)
  have hG0 : ∫ ω, G ω ∂P = 0 := by
    have h2 : Integrable (fun ω => (S.motion.W 0).W 1 ω) P := (memLp_W S _).integrable one_le_two
    have h3 : Integrable (fun ω => (S.motion.W 0).W 0 ω) P := (memLp_W S _).integrable one_le_two
    have h1' := (memLp_lqU S (P := P) (s := 1 / 100) (by norm_num) (by norm_num)
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)).integrable one_le_two
    have h4 : Integrable (fun ω => 1 / 100 * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω)) P :=
      (h2.sub h3).const_mul _
    rw [hG, integral_sub h1' h4, integral_lqU S _ (by simp), integral_const_mul,
      integral_sub h2 h3, integral_W S zero_le_one, integral_W S le_rfl]
    ring
  have hGb : meanSq P G ≤ ENNReal.ofReal (ouVarLim (1 / 100)) := meanSq_lqU_sub_W_le S _
  have hGmeas : Measurable G := (measurable_lqU S _ 1).sub (measurable_const.mul
    (((S.motion.W 0).measurable_eval _).sub ((S.motion.W 0).measurable_eval _)))
  have hHmeas : Measurable H := measurable_ouD S N _
  have hHe : meanSq P H = ENNReal.ofReal (ouVar (1 / 100) N) := by
    rw [hH, meanSq_eq_ofReal (memLp_ouD S N _), integral_ouD_sq S hN2]
  have hν : 0 ≤ ouVarLim (1 / 100) := by
    unfold ouVarLim
    have := exp_neg_two_mem
    nlinarith [this.1, this.2]
  have hv0 : 0 ≤ ouVar (1 / 100) N := by
    rw [← integral_ouD_sq S (P := P) hN2]; exact integral_nonneg fun _ => sq_nonneg _
  have hAm : meanSq P A
      ≤ ENNReal.ofReal ((lqP 1 - 7 / 2) ^ 2) + ENNReal.ofReal (ouVarLim (1 / 100)) := by
    rw [hA, meanSq_add_centered _ hGm hG0]; gcongr
  have hBe : meanSq P B
      = ENNReal.ofReal ((lqPE N N - 7 / 2) ^ 2) + ENNReal.ofReal (ouVar (1 / 100) N) := by
    rw [hB, meanSq_add_centered _ (memLp_ouD S N _) (integral_ouD S N _), hHe]
  have hGH : meanSq P (fun ω => G ω - H ω)
      ≤ ENNReal.ofReal (2 * (ouVarLim (1 / 100) + ouVar (1 / 100) N)) := by
    calc meanSq P (fun ω => G ω - H ω) ≤ ∫⁻ ω, 2 * (‖G ω‖ₑ ^ 2 + ‖H ω‖ₑ ^ 2) ∂P := by
          unfold meanSq
          refine lintegral_mono fun ω => ?_
          refine le_trans ?_ (ennreal_sq_add_le _ _)
          gcongr
          change ‖G ω - H ω‖ₑ ≤ _
          rw [sub_eq_add_neg, ← enorm_neg (H ω)]
          exact enorm_add_le _ _
      _ = 2 * (meanSq P G + meanSq P H) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left
            (hGmeas.enorm.pow_const 2)]
          rfl
      _ ≤ _ := by
          rw [hHe]
          calc 2 * (meanSq P G + ENNReal.ofReal (ouVar (1 / 100) N))
              ≤ 2 * (ENNReal.ofReal (ouVarLim (1 / 100)) + ENNReal.ofReal (ouVar (1 / 100) N)) := by
                gcongr
            _ = _ := by
                rw [← ENNReal.ofReal_add hν hv0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
                  ← ENNReal.ofReal_mul (by norm_num)]
  -- the comparison
  have hAmeas : Measurable A := measurable_const.add hGmeas
  have hBmeas : Measurable B := measurable_const.add hHmeas
  have key := meanSq_sub_add_le (P := P) A B (fun ω => G ω - H ω) R hAmeas hBmeas
    (hGmeas.sub hHmeas) hε0 (show (0 : ℝ) < 1 / 100 by norm_num)
    (d := lqP 1 - lqPE N N) hRb (fun ω => by simp only [hA, hB]; ring)
  set x := (lqPE N N - 7 / 2) ^ 2 + ouVar (1 / 100) N with hx
  set y := (lqP 1 - 7 / 2) ^ 2 + ouVarLim (1 / 100)
    + (2 * ε * |lqP 1 - lqPE N N| + ε * (1 / 100))
    + ε / (1 / 100) * (2 * (ouVarLim (1 / 100) + ouVar (1 / 100) N)) with hy_def
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hBx : meanSq P B = ENNReal.ofReal x := by
    rw [hBe, ← ENNReal.ofReal_add (sq_nonneg _) hv0]
  have key2 : meanSq P (fun ω => A ω - R ω) + ENNReal.ofReal x
      ≤ meanSq P (fun ω => B ω - R ω) + ENNReal.ofReal y := by
    rw [← hBx]
    refine key.trans ?_
    gcongr
    calc meanSq P A + ENNReal.ofReal (2 * ε * |lqP 1 - lqPE N N| + ε * (1 / 100))
          + ENNReal.ofReal (ε / (1 / 100)) * meanSq P (fun ω => G ω - H ω)
        ≤ (ENNReal.ofReal ((lqP 1 - 7 / 2) ^ 2) + ENNReal.ofReal (ouVarLim (1 / 100)))
          + ENNReal.ofReal (2 * ε * |lqP 1 - lqPE N N| + ε * (1 / 100))
          + ENNReal.ofReal (ε / (1 / 100))
            * ENNReal.ofReal (2 * (ouVarLim (1 / 100) + ouVar (1 / 100) N)) := by
          gcongr
      _ = ENNReal.ofReal y := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) hν,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hbfin : meanSq P (fun ω => B ω - R ω) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (meanSq_sub_le (P := P) B R one_pos hRb)
    rw [hBx]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩
  obtain ⟨hafin, hab⟩ := toReal_le_of_add_le hx0 hy0 hbfin key2
  have hlow := meanSq_sub_ge (P := P) B R (show (0 : ℝ) < 1 / 100 by norm_num) (by norm_num) hRb
  rw [hBx, ← ENNReal.ofReal_mul (by norm_num)] at hlow
  have hlow' : (1 - 1 / 100) * x ≤ (meanSq P (fun ω => B ω - R ω)).toReal
      + (1 / (1 / 100) - 1) * ε ^ 2 := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hbfin, ENNReal.ofReal_ne_top⟩) hlow
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hbfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h
  have hmar := margin_near hN
  have hpE : lqPE N N ≤ lqP 1 := by
    have := (lqPE_error N hN2 N).1
    rw [gridTime_one_self hN1] at this
    linarith
  have hp1 := lqP_one_le
  have hx1 : 11.9025 ≤ x := by
    have : (3.45 : ℝ) ≤ 7 / 2 - lqPE N N := by linarith
    nlinarith
  have hε2 : ε ^ 2 ≤ 1 / 40000 := by
    have : ε ≤ 1 / 200 := by rw [hε_def]; linarith
    nlinarith
  rw [hRN, hLN]
  have h5 : (5 * meanSq P (fun ω => B ω - R ω)).toReal
      = 5 * (meanSq P (fun ω => B ω - R ω)).toReal := by
    rw [ENNReal.toReal_mul]; norm_num
  refine ⟨(5 * meanSq P (fun ω => B ω - R ω)).toReal,
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) hbfin)).le, ?_, ?_⟩
  · rw [h5]; nlinarith
  · rw [h5]
    calc 5 * meanSq P (fun ω => A ω - R ω)
        = ENNReal.ofReal (5 * (meanSq P (fun ω => A ω - R ω)).toReal) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hafin]; norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hy' : y = (lqP 1 - 7 / 2) ^ 2 + ouVarLim (1 / 100)
              + (2 * (5 * stepSize 1 N) * |lqP 1 - lqPE N N| + 5 * stepSize 1 N * (1 / 100))
              + 5 * stepSize 1 N / (1 / 100) * (2 * (ouVarLim (1 / 100) + ouVar (1 / 100) N)) := by
            rw [hy_def, hε_def]
          linarith

/-! ### The comparison fails for every field within `5τ` of `-5/2` -/

lemma meanSq_ne_top_of_bound (F : Ω → ℝ) {K : ℝ} (hF : ∀ ω, |F ω| ≤ K) : meanSq P F ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K ^ 2)) ?_
  rw [meanSq_eq_lintegral]
  calc ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P ≤ ∫⁻ _, ENNReal.ofReal (K ^ 2) ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF ω) 2
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- At `x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, for `N ≥ 1000` and
`max(C, 0) ≤ N/2`, every approximation of the class (5.3) whose decoupling field `ŷ_i` is within
`5τ` of `-5/2` (at `x_0` for `i = 0`, everywhere for `i ≥ 1`), with bounded `ẑ_i`, has the right
side of (5.5) above the left side plus `C/N²`. -/
theorem rate_fails_near {N : ℕ} (hN : 1000 ≤ N) {C : ℝ} (hC : max C 0 ≤ N / 2)
    {yh zh : Fin N → ℝ → ℝ}
    (hy : ∀ (i : Fin N) (x : ℝ), ((i : ℕ) ≠ 0 ∨ x = 1) → |yh i x + 5 / 2| ≤ 5 * stepSize 1 N)
    {M : ℝ} (hz : ∀ i x, |zh i x| ≤ M) :
    ¬ (let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
      let Xh := hybridX 1 (1 / 100) 1 1 N yh w
      let Yh := hybridY 1 (1 / 100) 1 2 1 N yh w
      let Zh := hybridZ 1 (1 / 100) 1 1 N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P
      let XMS := lqXMS 1 (1 / 100) 1 4 3 2 1 m N w
      let lhs := errGridAt P 1 N (lqX S (1 / 100)) (lqY S (1 / 100))
        (fun i _ => oneMat (1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N i) * XMS i ω
            + lqXi 1 4 3 2 1 m (gridTime 1 N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => 1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i) - Zh i ω)
          * ENNReal.ofReal (stepSize 1 N)
      rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)) := by
  intro h
  dsimp only [errGridAt] at h
  have hN1 : 1 ≤ N := by omega
  have hτ0 : 0 < stepSize 1 N := stepSize_one_pos hN1
  have hτ : stepSize 1 N ≤ 1 / 1000 := by
    rw [stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  obtain ⟨Rr, hRr, hR58, hLN⟩ := terminal_near (S := S) (P := P) hN hy
  have hZfin : (∑ i : Fin N, meanSq P (fun ω => 1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i)
      - hybridZ 1 (1 / 100) 1 1 N yh zh (fun i ω => S.gridW 1 N i ω 0) i ω)
      * ENNReal.ofReal (stepSize 1 N)) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    refine meanSq_ne_top_of_bound _ (K := |1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i)| + M)
      fun ω => ?_
    refine (abs_sub _ _).trans ?_
    simp only [hybridZ]
    linarith [hz i (hybridX 1 (1 / 100) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) i.castSucc ω)]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ : max C 0 / (N : ℝ) ^ 2 ≤ stepSize 1 N / 2 := by
    rw [stepSize_one_eq, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) / N / 2 * N ^ 2 = N / 2 := by field_simp
    rw [this]; exact hC
  refine not_le_of_bounds_cancel h
    (Finset.sum_congr rfl fun i _ => by rw [meanSq_oneMat_sub]) rfl hZfin (j := Fin.last N)
    (Lb := max 56 (Rr - 0.9 * stepSize 1 N)) (δ := max C 0 / (N : ℝ) ^ 2) (fun i => ?_)
    hRr ?_ (le_max_of_le_left (by norm_num)) (by positivity) ?_
  · induction i using Fin.lastCases with
    | last => exact hLN.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    | cast j =>
      exact (errAt_castSucc_le_near S hN hy j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_max_left _ _
  · rw [← max_add_add_right]
    refine max_lt ?_ ?_ <;> linarith

/-! ### Least-squares regression on three indicator functions -/

/-- The index of the indicator function of `[0, 2]` with three cells that is one at `x`. -/
def bin3 (x : ℝ) : Fin 3 := if x < 0 then 0 else if x < 2 then 1 else 2

lemma weightField_three (a : Fin 3 → ℝ) (x : ℝ) :
    weightField (indicatorBasis 0 2 3) a x = a (bin3 x) := by
  simp only [weightField, Fin.sum_univ_three, indicatorBasis, bin3]
  norm_num
  rcases lt_or_ge x 0 with h1 | h1
  · simp [h1, h1.trans (by norm_num : (0 : ℝ) < 2)]
  · rcases lt_or_ge x 2 with h2 | h2
    · simp [not_lt.2 h1, h2, h1]
    · simp [not_lt.2 h1, not_lt.2 h2, h1, h2]

lemma abs_weightField_three_le (a : Fin 3 → ℝ) (x : ℝ) :
    |weightField (indicatorBasis 0 2 3) a x| ≤ ∑ k, |a k| := by
  rw [weightField_three]
  exact Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- A minimiser `α` of `∑_λ |t_λ - α^* γ(x_λ)|²` over the weights of three indicator functions on
`[0, 2]` has, in every cell `k`, residuals of sum zero. -/
lemma argmin_three_sum {Λ : ℕ} (t xs : Fin Λ → ℝ) (α : Fin 3 → ℝ)
    (hmin : ∀ a : Fin 3 → ℝ, ∑ l, (t l - weightField (indicatorBasis 0 2 3) α (xs l)) ^ 2
      ≤ ∑ l, (t l - weightField (indicatorBasis 0 2 3) a (xs l)) ^ 2) (k : Fin 3) :
    ∑ l, (if bin3 (xs l) = k then t l - α k else 0) = 0 := by
  set S := ∑ l, (if bin3 (xs l) = k then t l - α k else 0) with hS
  set n : ℝ := ∑ l, (if bin3 (xs l) = k then (1 : ℝ) else 0) with hn
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
  set δ := S / (n + 1) with hδ
  have hterm : ∀ l, (t l - weightField (indicatorBasis 0 2 3)
      (Function.update α k (α k + δ)) (xs l)) ^ 2
      = (t l - weightField (indicatorBasis 0 2 3) α (xs l)) ^ 2
        - 2 * δ * (if bin3 (xs l) = k then t l - α k else 0)
        + δ ^ 2 * (if bin3 (xs l) = k then (1 : ℝ) else 0) := fun l => by
    rw [weightField_three, weightField_three]
    by_cases h : bin3 (xs l) = k
    · rw [if_pos h, if_pos h, h, Function.update_self]; ring
    · rw [if_neg h, if_neg h, Function.update_of_ne h]; ring
  have h := hmin (Function.update α k (α k + δ))
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [← hS, ← hn] at h
  have h2 : 2 * δ * S ≤ δ ^ 2 * n := by linarith
  rw [hδ] at h2
  have hn1 : 0 < n + 1 := by linarith
  have h3 : S ^ 2 * (n + 2) ≤ 0 := by
    have e : 2 * (S / (n + 1)) * S - (S / (n + 1)) ^ 2 * n = S ^ 2 * (n + 2) / (n + 1) ^ 2 := by
      field_simp; ring
    have : S ^ 2 * (n + 2) / (n + 1) ^ 2 ≤ 0 := by linarith
    have hp : 0 < (n + 1) ^ 2 := by positivity
    rwa [div_le_iff₀ hp, zero_mul] at this
  have : S ^ 2 ≤ 0 := by nlinarith [sq_nonneg S]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg S))

/-- If exactly one point `x_{λ₀}` lies in the cell `k`, every minimiser has the weight `t_{λ₀}`
in that cell. -/
lemma argmin_three_single {Λ : ℕ} (t xs : Fin Λ → ℝ) (α : Fin 3 → ℝ)
    (hmin : ∀ a : Fin 3 → ℝ, ∑ l, (t l - weightField (indicatorBasis 0 2 3) α (xs l)) ^ 2
      ≤ ∑ l, (t l - weightField (indicatorBasis 0 2 3) a (xs l)) ^ 2) (k : Fin 3) (l0 : Fin Λ)
    (h0 : bin3 (xs l0) = k) (h1 : ∀ l, l ≠ l0 → bin3 (xs l) ≠ k) : α k = t l0 := by
  have h := argmin_three_sum t xs α hmin k
  rw [Finset.sum_eq_single l0 (fun l _ hl => if_neg (h1 l hl)) (by simp), if_pos h0] at h
  linarith

/-- If three points lie in the cell `k`, every minimiser has the mean of their targets as the
weight in that cell. -/
lemma argmin_three_all (t xs : Fin 3 → ℝ) (α : Fin 3 → ℝ)
    (hmin : ∀ a : Fin 3 → ℝ, ∑ l, (t l - weightField (indicatorBasis 0 2 3) α (xs l)) ^ 2
      ≤ ∑ l, (t l - weightField (indicatorBasis 0 2 3) a (xs l)) ^ 2) (k : Fin 3)
    (h0 : ∀ l, bin3 (xs l) = k) : α k = (t 0 + t 1 + t 2) / 3 := by
  have h := argmin_three_sum t xs α hmin k
  simp only [h0, if_true, Fin.sum_univ_three] at h
  linarith

/-! ### Sample paths for which every least-squares minimiser is pinned down -/

/-- The point of the cell `k` of three indicator functions on `[0, 2]` visited by the designed
sample paths at the times `t_1, …, t_{N-1}`: `-1/8`, `15/8`, `31/8`. -/
def xcell : Fin 3 → ℝ := ![-1 / 8, 15 / 8, 31 / 8]

/-- The cell of the designed sample path `λ` at the time `t_i`, `1 ≤ i < N`: the path `1` stays in
the middle cell, the paths `0` and `2` exchange the outer cells at every step. -/
def cellAt (i : ℕ) (l : Fin 3) : Fin 3 := if i % 2 = 1 then l else l.rev

/-- The weight `-5/2 + 2τ(x_k - 15/8)` of the cell `k` that the designed paths produce. -/
def ddev (N : ℕ) (k : Fin 3) : ℝ := 2 * stepSize 1 N * (xcell k - 15 / 8)

/-- The level of the designed sample paths at `t_N`. -/
def aN (N : ℕ) : ℝ :=
  (-5 / 2 - 2 * stepSize 1 N * (15 / 8) * (1 - 3 * stepSize 1 N)) / (2 * (1 + 3 * stepSize 1 N))

/-- The designed value at `t_N` of the path that is in the cell `k` at `t_{N-1}`. -/
def uN (N : ℕ) (k : Fin 3) : ℝ := aN N - stepSize 1 N * xcell k

/-- The designed sample paths: `x_0 = 1`, `xcell (cellAt i λ)` at `t_i`, `1 ≤ i < N`, and
`uN (cellAt (N - 1) λ)` at `t_N`. -/
def posDes (N i : ℕ) (l : Fin 3) : ℝ :=
  if i = 0 then 1 else if i < N then xcell (cellAt i l) else uN N (cellAt (N - 1) l)

/-- The sample increments that move the forward pass (5.4) for `ŷ^0 ≡ 1/3` and `σ = 1/100` along
the designed paths. -/
def dWdes (N : ℕ) (i : Fin N) (l : Fin 3) : ℝ :=
  100 * (posDes N ((i : ℕ) + 1) l - posDes N i l + stepSize 1 N / 3)

lemma cellAt_cellAt (i : ℕ) (l : Fin 3) : cellAt i (cellAt i l) = l := by
  unfold cellAt; split_ifs <;> simp

lemma cellAt_succ (i : ℕ) (l : Fin 3) : cellAt (i + 1) l = (cellAt i l).rev := by
  unfold cellAt
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have : (i + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (i + 1) % 2 = 0 := by omega
    simp [h, this]

lemma sum_cellAt (i : ℕ) (f : Fin 3 → ℝ) : ∑ l, f (cellAt i l) = ∑ k, f k := by
  unfold cellAt
  split_ifs
  · rfl
  · simp only [Fin.sum_univ_three]
    have h0 : (0 : Fin 3).rev = 2 := rfl
    have h1 : (1 : Fin 3).rev = 1 := rfl
    have h2 : (2 : Fin 3).rev = 0 := rfl
    rw [h0, h1, h2]; ring

lemma ddev_rev (N : ℕ) (k : Fin 3) : ddev N k.rev = -ddev N k := by
  fin_cases k <;> simp [ddev, xcell, Fin.rev] <;> ring_nf

lemma sum_ddev (N : ℕ) : ∑ k, ddev N k = 0 := by
  simp [Fin.sum_univ_three, ddev, xcell]; ring

lemma bin3_of_near {k : Fin 3} {x : ℝ} (h : |x - xcell k| ≤ 1 / 16) : bin3 x = k := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  fin_cases k <;> norm_num [xcell] at h1 h2 <;> unfold bin3 <;>
    split_ifs <;> first | rfl | (exfalso; linarith)

/-- The target of the last regression on the designed paths. -/
lemma base_exact (N : ℕ) (k : Fin 3) :
    2 * uN N k + stepSize 1 N * (4 * xcell k + 3 / 1 * ((3 : ℝ)⁻¹ * ∑ k', 2 * uN N k'))
      = -5 / 2 + ddev N k := by
  have hτ : 0 ≤ stepSize 1 N := by unfold stepSize; positivity
  have hd : (2 * (1 + 3 * stepSize 1 N)) ≠ 0 := by positivity
  simp only [Fin.sum_univ_three, uN, aN, ddev, xcell, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- The target of a regression `1 ≤ i < N - 1` on the designed paths. -/
lemma step_exact (N : ℕ) (k : Fin 3) :
    (-5 / 2 + ddev N k.rev) + stepSize 1 N * (4 * xcell k
      + 3 / 1 * ((3 : ℝ)⁻¹ * ∑ k', (-5 / 2 + ddev N k'))) = -5 / 2 + ddev N k := by
  rw [ddev_rev, Finset.sum_add_distrib, sum_ddev]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ddev]
  ring

/-- The backward pass of a Picard update (lines 3426–3464) along sample paths within `ρ` of the
designed ones: at `x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, with three
indicator functions on `[0, 2]` and three samples, every minimiser has, at `1 ≤ i ≤ N - 1`, the
weights `-5/2 + ddev k` up to `ρ (10 + 4τm)(1 + 3τ)^m`, `m = N - 1 - i`. -/
lemma picard_backward {N : ℕ} (hN : 1000 ≤ N) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16)
    {αprev αnew βnew : Fin N → Fin 3 → ℝ} {dW : Fin N → Fin 3 → ℝ}
    (hU : IsPicardUpdate 1 (1 / 100) 1 4 3 2 1 N 3 3 (indicatorBasis 0 2 3) αprev dW αnew βnew)
    (hXk : ∀ k : Fin (N + 1), 1 ≤ (k : ℕ) → (k : ℕ) < N → ∀ l,
      |picardPaths 1 (1 / 100) 1 1 N 3 (fun j => weightField (indicatorBasis 0 2 3) (αprev j)) dW
        k l - xcell (cellAt k l)| ≤ ρ)
    (hXN : ∀ l, |picardPaths 1 (1 / 100) 1 1 N 3
      (fun j => weightField (indicatorBasis 0 2 3) (αprev j)) dW (Fin.last N) l
        - uN N (cellAt (N - 1) l)| ≤ ρ) :
    ∀ m : ℕ, ∀ i : Fin N, (i : ℕ) + 1 + m = N → 1 ≤ (i : ℕ) → ∀ k,
      |αnew i k - (-5 / 2 + ddev N k)|
        ≤ ρ * ((10 + 4 * stepSize 1 N * m) * (1 + 3 * stepSize 1 N) ^ m) := by
  set X := picardPaths 1 (1 / 100) 1 1 N 3
    (fun j => weightField (indicatorBasis 0 2 3) (αprev j)) dW with hXdef
  set τ := stepSize 1 N with hτdef
  have hN1 : 1 ≤ N := by omega
  have hτ0 : 0 < τ := stepSize_one_pos hN1
  have hτ : τ ≤ 1 / 1000 := by
    rw [hτdef, stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have h3 : ((3 : ℕ) : ℝ)⁻¹ = (3 : ℝ)⁻¹ := by norm_num
  -- the cells of the sample points at the times `1 ≤ i < N`
  have hbin : ∀ i : Fin N, 1 ≤ (i : ℕ) → ∀ l, bin3 (X i.castSucc l) = cellAt i l :=
    fun i hi l => bin3_of_near ((hXk i.castSucc hi i.2 l).trans hρ)
  have hbin' : ∀ i : Fin N, (i : ℕ) + 1 < N → ∀ l, bin3 (X i.succ l) = cellAt (i + 1) l :=
    fun i hi l => bin3_of_near ((hXk i.succ (by simp) (by simpa using hi) l).trans hρ)
  -- the regression at `i` pins down the weight of every cell visited by one path
  have hone : ∀ i : Fin N, 1 ≤ (i : ℕ) → ∀ k, αnew i k =
      extendedField 2 (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ
          (X i.succ (cellAt i k))
        + τ * (4 * X i.castSucc (cellAt i k) + 3 / 1 * (((3 : ℕ) : ℝ)⁻¹ * ∑ l',
          extendedField 2 (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ
            (X i.succ l'))) := by
    intro i hi k
    refine argmin_three_single _ (fun l => X i.castSucc l) (αnew i)
      (fun a => hU.y_argmin i a) k (cellAt i k) ?_ ?_
    · rw [hbin i hi, cellAt_cellAt]
    · intro l hl hk
      apply hl
      rw [hbin i hi] at hk
      rw [← hk, cellAt_cellAt]
  intro m
  induction m with
  | zero =>
    intro i hi h1 k
    have hl : i.succ = Fin.last N := Fin.ext (by simp; omega)
    have hy : ∀ x, extendedField 2 (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ x
        = 2 * x := fun x => by rw [hl]; simp [extendedField]
    rw [hone i h1 k]
    simp only [hy, h3]
    have hNi : N - 1 = (i : ℕ) := by omega
    set b : Fin 3 → ℝ := fun l => X (Fin.last N) l - uN N (cellAt (N - 1) l) with hb
    have hbb : ∀ l, |b l| ≤ ρ := hXN
    have hc : |X i.castSucc (cellAt i k) - xcell k| ≤ ρ := by
      have := hXk i.castSucc h1 i.2 (cellAt i k)
      rwa [Fin.val_castSucc, cellAt_cellAt] at this
    have hXl : ∀ l, X i.succ l = uN N (cellAt (N - 1) l) + b l := fun l => by
      rw [hl, hb]; ring
    have hsum : ∑ l', 2 * X i.succ l' = ∑ k', 2 * uN N k' + 2 * ∑ l', b l' := by
      simp only [hXl, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_cellAt (N - 1) (fun k => uN N k)]
    rw [hsum]
    have hk0 : uN N (cellAt (N - 1) (cellAt (↑i) k)) = uN N k := by rw [hNi, cellAt_cellAt]
    have e := base_exact N k
    have hsb : |∑ l', b l'| ≤ 3 * ρ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [Fin.sum_univ_three]
      linarith [hbb 0, hbb 1, hbb 2]
    have ee : 2 * X i.succ (cellAt (↑i) k) + τ * (4 * X i.castSucc (cellAt (↑i) k)
        + 3 / 1 * ((3 : ℝ)⁻¹ * (∑ k', 2 * uN N k' + 2 * ∑ l', b l'))) - (-5 / 2 + ddev N k)
        = 2 * b (cellAt (↑i) k) + τ * (4 * (X i.castSucc (cellAt (↑i) k) - xcell k))
          + τ * (2 * ∑ l', b l') := by
      rw [hXl, hk0, ← e]; ring
    rw [ee]
    simp only [CharP.cast_eq_zero, mul_zero, add_zero, pow_zero, mul_one]
    calc _ ≤ |2 * b (cellAt (↑i) k)| + |τ * (4 * (X i.castSucc (cellAt (↑i) k) - xcell k))|
          + |τ * (2 * ∑ l', b l')| := abs_add_three _ _ _
      _ ≤ 2 * ρ + τ * (4 * ρ) + τ * (2 * (3 * ρ)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hτ0]
          norm_num
          gcongr
          · exact hbb _
      _ ≤ ρ * 10 := by nlinarith
  | succ m ih =>
    intro i hi h1 k
    have hi1 : (i : ℕ) + 1 < N := by omega
    set i' : Fin N := ⟨(i : ℕ) + 1, hi1⟩ with hi'
    have hs : i.succ = Fin.castSucc i' := Fin.ext rfl
    have hy : ∀ x, extendedField 2 (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ x
        = αnew i' (bin3 x) := fun x => by
      rw [hs]; simp only [extendedField, Fin.lastCases_castSucc]; exact weightField_three _ _
    have ih' := ih i' (by simp [hi']; omega) (by simp [hi'])
    rw [hone i h1 k]
    simp only [hy, h3]
    have hb1 : ∀ l, bin3 (X i.succ l) = (cellAt i l).rev := fun l => by
      rw [hbin' i hi1 l, cellAt_succ]
    simp only [hb1, cellAt_cellAt]
    rw [sum_cellAt i (fun k : Fin 3 => αnew i' k.rev)]
    set a : Fin 3 → ℝ := fun k' => αnew i' k' - (-5 / 2 + ddev N k') with ha
    have haa : ∀ k', |a k'| ≤ ρ * ((10 + 4 * τ * m) * (1 + 3 * τ) ^ m) := ih'
    have hsr : ∑ k' : Fin 3, αnew i' k'.rev = ∑ k', (-5 / 2 + ddev N k') + ∑ k', a k' := by
      rw [← Finset.sum_add_distrib]
      have : ∑ k' : Fin 3, αnew i' k'.rev = ∑ k', αnew i' k' := by
        simp only [Fin.sum_univ_three]
        have h0 : (0 : Fin 3).rev = 2 := rfl
        have h1 : (1 : Fin 3).rev = 1 := rfl
        have h2 : (2 : Fin 3).rev = 0 := rfl
        rw [h0, h1, h2]; ring
      rw [this]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [ha]; ring
    rw [hsr]
    have hc : |X i.castSucc (cellAt i k) - xcell k| ≤ ρ := by
      have := hXk i.castSucc h1 i.2 (cellAt i k)
      rwa [Fin.val_castSucc, cellAt_cellAt] at this
    have e := step_exact N k
    have ee : αnew i' k.rev + τ * (4 * X i.castSucc (cellAt (↑i) k)
        + 3 / 1 * ((3 : ℝ)⁻¹ * (∑ k', (-5 / 2 + ddev N k') + ∑ k', a k'))) - (-5 / 2 + ddev N k)
        = a k.rev + τ * (4 * (X i.castSucc (cellAt (↑i) k) - xcell k)) + τ * ∑ k', a k' := by
      rw [← e]; simp only [ha]; ring
    rw [ee]
    set E := ρ * ((10 + 4 * τ * m) * (1 + 3 * τ) ^ m) with hE
    have hsa : |∑ k', a k'| ≤ 3 * E := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [Fin.sum_univ_three]
      linarith [haa 0, haa 1, haa 2]
    have hp1 : 1 ≤ (1 + 3 * τ) ^ (m + 1) := one_le_pow₀ (by linarith)
    calc _ ≤ |a k.rev| + |τ * (4 * (X i.castSucc (cellAt (↑i) k) - xcell k))|
          + |τ * ∑ k', a k'| := abs_add_three _ _ _
      _ ≤ E + τ * (4 * ρ) + τ * (3 * E) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hτ0]
          norm_num
          gcongr
          · exact haa _
      _ = E * (1 + 3 * τ) + 4 * τ * ρ := by ring
      _ ≤ ρ * ((10 + 4 * τ * ↑(m + 1)) * (1 + 3 * τ) ^ (m + 1)) := by
          rw [hE]
          push_cast
          have hQ := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ 4 * τ * ρ by positivity)
          have e : ρ * ((10 + 4 * τ * (m + 1)) * (1 + 3 * τ) ^ (m + 1))
              - (ρ * ((10 + 4 * τ * m) * (1 + 3 * τ) ^ m) * (1 + 3 * τ) + 4 * τ * ρ)
              = 4 * τ * ρ * (1 + 3 * τ) ^ (m + 1) - 4 * τ * ρ * 1 := by
            rw [pow_succ]; ring
          linarith

/-- The forward pass (5.4) for `ŷ^0 ≡ 1/3` with increments within `r` of `dWdes` stays within
`k r/100` of the designed paths at `t_k`. -/
lemma picardPaths_near {N : ℕ} {r : ℝ} {dW : Fin N → Fin 3 → ℝ}
    (hdW : ∀ i l, |dW i l - dWdes N i l| ≤ r) (k : Fin (N + 1)) (l : Fin 3) :
    |picardPaths 1 (1 / 100) 1 1 N 3
      (fun _ => weightField (indicatorBasis 0 2 3) fun _ => 1 / 3) dW k l - posDes N k l|
      ≤ k * (1 / 100 * r) := by
  induction k using Fin.induction with
  | zero => simp [picardPaths, posDes]
  | succ i ih =>
    have e : picardPaths 1 (1 / 100) 1 1 N 3
        (fun _ => weightField (indicatorBasis 0 2 3) fun _ => 1 / 3) dW i.succ l
        - posDes N i.succ l = (picardPaths 1 (1 / 100) 1 1 N 3
          (fun _ => weightField (indicatorBasis 0 2 3) fun _ => 1 / 3) dW i.castSucc l
          - posDes N i.castSucc l) + 1 / 100 * (dW i l - dWdes N i l) := by
      simp only [picardPaths, Fin.induction_succ]
      rw [weightField_indicatorBasis_three_const (by norm_num)]
      simp only [dWdes, Fin.val_succ, Fin.val_castSucc]
      ring
    rw [e]
    calc _ ≤ |picardPaths 1 (1 / 100) 1 1 N 3
          (fun _ => weightField (indicatorBasis 0 2 3) fun _ => 1 / 3) dW i.castSucc l
          - posDes N i.castSucc l| + |1 / 100 * (dW i l - dWdes N i l)| := abs_add_le _ _
      _ ≤ (i : ℕ) * (1 / 100 * r) + 1 / 100 * r := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
          have := ih
          rw [Fin.val_castSucc] at this
          exact add_le_add this (mul_le_mul_of_nonneg_left (hdW i l) (by norm_num))
      _ = _ := by simp only [Fin.val_succ]; push_cast; ring

lemma one_add_three_mul_pow_le {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    (1 + 3 * stepSize 1 N) ^ m ≤ 20.1 := by
  have hτ0 : 0 ≤ stepSize 1 N := (stepSize_one_pos hN).le
  have h1 : 1 ≤ 1 + 3 * stepSize 1 N := by linarith
  calc (1 + 3 * stepSize 1 N) ^ m ≤ (1 + 3 * stepSize 1 N) ^ N := pow_le_pow_right₀ h1 hm
    _ ≤ exp (3 * stepSize 1 N) ^ N := by
        gcongr; linarith [add_one_le_exp (3 * stepSize 1 N)]
    _ = exp 3 := by
        rw [← exp_nat_mul, stepSize_one_eq]
        have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        congr 1; field_simp
    _ = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    _ ≤ 2.7182818286 ^ 3 := by gcongr; exact exp_one_lt.le
    _ ≤ 20.1 := by norm_num

/-- For sample increments within `1/(6N²)` of `dWdes`, every Picard update from `ŷ^0 ≡ 1/3` has a
decoupling field within `5τ` of `-5/2`: at `x_0` for `i = 0`, everywhere for `i ≥ 1`. -/
lemma picard_fields {N : ℕ} (hN : 1000 ≤ N) {αnew βnew : Fin N → Fin 3 → ℝ}
    {dW : Fin N → Fin 3 → ℝ} (hdW : ∀ i l, |dW i l - dWdes N i l| ≤ 1 / (6 * (N : ℝ) ^ 2))
    (hU : IsPicardUpdate 1 (1 / 100) 1 4 3 2 1 N 3 3 (indicatorBasis 0 2 3) (fun _ _ => 1 / 3)
      dW αnew βnew) :
    ∀ (i : Fin N) (x : ℝ), ((i : ℕ) ≠ 0 ∨ x = 1) →
      |weightField (indicatorBasis 0 2 3) (αnew i) x + 5 / 2| ≤ 5 * stepSize 1 N := by
  have hN1 : 1 ≤ N := by omega
  set τ := stepSize 1 N with hτdef
  have hτ0 : 0 < τ := stepSize_one_pos hN1
  have hτ : τ ≤ 1 / 1000 := by
    rw [hτdef, stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set ρ := τ / 600 with hρdef
  set X := picardPaths 1 (1 / 100) 1 1 N 3
    (fun _ => weightField (indicatorBasis 0 2 3) fun _ => 1 / 3) dW with hXdef
  have hXρ : ∀ k l, |X k l - posDes N k l| ≤ ρ := fun k l => by
    refine (picardPaths_near hdW k l).trans ?_
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    have e : ρ = N * (1 / 100 * (1 / (6 * (N : ℝ) ^ 2))) := by
      rw [hρdef, hτdef, stepSize_one_eq]; field_simp; ring
    rw [e]
    gcongr
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ ≤ 1 / 16 := by rw [hρdef]; linarith
  have hXk : ∀ k : Fin (N + 1), 1 ≤ (k : ℕ) → (k : ℕ) < N → ∀ l,
      |X k l - xcell (cellAt k l)| ≤ ρ := fun k hk1 hk2 l => by
    have := hXρ k l
    rwa [posDes, if_neg (by omega), if_pos hk2] at this
  have hXN : ∀ l, |X (Fin.last N) l - uN N (cellAt (N - 1) l)| ≤ ρ := fun l => by
    have := hXρ (Fin.last N) l
    rwa [posDes, Fin.val_last, if_neg (by omega), if_neg (lt_irrefl N)] at this
  have hX0 : ∀ l, X 0 l = 1 := fun l => picardPaths_zero _ _ _ _ _ _ _ _ _
  have hconst : (fun j : Fin N => weightField (indicatorBasis 0 2 3) ((fun _ _ => (1 : ℝ) / 3) j))
      = fun _ => weightField (indicatorBasis 0 2 3) fun _ => 1 / 3 := rfl
  have hB := picard_backward hN hρ0 hρ hU hXk hXN
  -- the bound of the backward recursion
  have hE : ∀ i : Fin N, 1 ≤ (i : ℕ) → ∀ k, |αnew i k - (-5 / 2 + ddev N k)| ≤ 0.47 * τ := by
    intro i hi k
    refine (hB (N - 1 - i) i (by omega) hi k).trans ?_
    have hm : ((N - 1 - (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega)
    have hp := one_add_three_mul_pow_le hN1 (m := N - 1 - i) (by omega)
    have hτm : τ * ((N - 1 - (i : ℕ) : ℕ) : ℝ) ≤ 1 := by
      calc τ * ((N - 1 - (i : ℕ) : ℕ) : ℝ) ≤ τ * N := by gcongr
        _ = 1 := by rw [hτdef, stepSize_one_eq]; field_simp
    have hp0 : 0 ≤ (1 + 3 * τ) ^ (N - 1 - (i : ℕ)) := by positivity
    calc ρ * ((10 + 4 * τ * ((N - 1 - (i : ℕ) : ℕ) : ℝ)) * (1 + 3 * τ) ^ (N - 1 - (i : ℕ)))
        ≤ ρ * (14 * 20.1) := by
          refine mul_le_mul_of_nonneg_left ?_ hρ0
          calc (10 + 4 * τ * ((N - 1 - (i : ℕ) : ℕ) : ℝ)) * (1 + 3 * τ) ^ (N - 1 - (i : ℕ))
              ≤ 14 * (1 + 3 * τ) ^ (N - 1 - (i : ℕ)) := by gcongr; linarith
            _ ≤ 14 * 20.1 := by gcongr
      _ ≤ 0.47 * τ := by rw [hρdef]; linarith
  have hdd : ∀ k, |ddev N k| ≤ 4 * τ := fun k => by
    fin_cases k <;> simp only [ddev, xcell, ← hτdef] <;>
      norm_num [abs_le, abs_mul, abs_of_pos hτ0] <;> linarith
  intro i x hix
  by_cases hi : (i : ℕ) = 0
  · -- the first regression: the three samples start at `x_0 = 1`
    have hx : x = 1 := hix.resolve_left (not_not.2 hi)
    subst hx
    rw [weightField_three]
    have hb1 : bin3 1 = 1 := by unfold bin3; norm_num
    rw [hb1]
    have hN2 : (0 : ℕ) + 1 < N := by omega
    set i1 : Fin N := ⟨1, by omega⟩ with hi1
    have hs : i.succ = Fin.castSucc i1 := Fin.ext (by simp [hi1, hi])
    have hy : ∀ x, extendedField 2 (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ x
        = αnew i1 (bin3 x) := fun x => by
      rw [hs]; simp only [extendedField, Fin.lastCases_castSucc]; exact weightField_three _ _
    have hc0 : i.castSucc = 0 := Fin.ext (by simp [hi])
    have hX1 : ∀ l, bin3 (X i.succ l) = l := fun l => by
      rw [hs]
      have := hXk i1.castSucc (by simp [hi1]) (by simp [hi1]; omega) l
      rw [bin3_of_near (this.trans hρ)]
      simp [cellAt, hi1]
    have hmin : ∀ a : Fin 3 → ℝ, ∑ l, ((extendedField 2
        (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ (X i.succ l)
        + τ * (4 * X i.castSucc l + 3 / 1 * (((3 : ℕ) : ℝ)⁻¹ * ∑ l', extendedField 2
          (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ (X i.succ l'))))
        - weightField (indicatorBasis 0 2 3) (αnew i) (X i.castSucc l)) ^ 2
        ≤ ∑ l, ((extendedField 2
        (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ (X i.succ l)
        + τ * (4 * X i.castSucc l + 3 / 1 * (((3 : ℕ) : ℝ)⁻¹ * ∑ l', extendedField 2
          (fun j => weightField (indicatorBasis 0 2 3) (αnew j)) i.succ (X i.succ l'))))
        - weightField (indicatorBasis 0 2 3) a (X i.castSucc l)) ^ 2 :=
      fun a => hU.y_argmin i a
    have hall := argmin_three_all _ (fun l => X i.castSucc l) (αnew i) hmin 1
      (fun l => by simp only [hc0, hX0, hb1])
    rw [hall]
    simp only [hy, hX1, hc0, hX0, Fin.sum_univ_three]
    set μ := (αnew i1 0 + αnew i1 1 + αnew i1 2) / 3 with hμ
    have hμ' : |μ + 5 / 2| ≤ 0.47 * τ := by
      have h0 := hE i1 (by simp [hi1]) 0
      have h1 := hE i1 (by simp [hi1]) 1
      have h2 := hE i1 (by simp [hi1]) 2
      have hs0 := sum_ddev N
      rw [Fin.sum_univ_three] at hs0
      rw [abs_le] at h0 h1 h2 ⊢
      constructor <;> linarith
    have e : (αnew i1 0 + τ * (4 * 1 + 3 / 1 * (((3 : ℕ) : ℝ)⁻¹
        * (αnew i1 0 + αnew i1 1 + αnew i1 2)))
        + (αnew i1 1 + τ * (4 * 1 + 3 / 1 * (((3 : ℕ) : ℝ)⁻¹
          * (αnew i1 0 + αnew i1 1 + αnew i1 2))))
        + (αnew i1 2 + τ * (4 * 1 + 3 / 1 * (((3 : ℕ) : ℝ)⁻¹
          * (αnew i1 0 + αnew i1 1 + αnew i1 2))))) / 3 + 5 / 2
        = (μ + 5 / 2) * (1 + 3 * τ) - 3.5 * τ := by
      rw [hμ]; push_cast; ring
    rw [e]
    calc |(μ + 5 / 2) * (1 + 3 * τ) - 3.5 * τ| ≤ |(μ + 5 / 2) * (1 + 3 * τ)| + |3.5 * τ| :=
          abs_sub _ _
      _ ≤ 0.47 * τ * (1 + 3 / 1000) + 3.5 * τ := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + 3 * τ),
            abs_of_pos (show (0 : ℝ) < 3.5 * τ by linarith)]
          exact add_le_add (mul_le_mul hμ' (by linarith) (by linarith) (by positivity)) le_rfl
      _ ≤ 5 * τ := by nlinarith
  · rw [weightField_three]
    have h := hE i (by omega) (bin3 x)
    have h2 := hdd (bin3 x)
    rw [abs_le] at h h2 ⊢
    constructor <;> linarith

/-! ### The refutation -/

/-- For every constant `C` there is an `N` such that, for every realisation of the sample
increments within `1/(6N²)` of `dWdes` (an open set of realisations) and every choice of the
least-squares minimisers, the output of one Picard iteration from the initial guess `1/3`
(line 3418) with three samples and three indicator functions on `[0, 2]` has the right side of
(5.5) above the left side plus `C/N²`; at `x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`, `h̄ = 3`,
`c_g = 2`, for the solution `lqSolution_solves`. -/
theorem lq_true_error_output_open (C : ℝ) :
    ∃ N : ℕ, 1000 ≤ N ∧ ∀ dW : Fin 1 → Fin N → Fin 3 → ℝ,
      (∀ p i l, |dW p i l - dWdes N i l| < 1 / (6 * (N : ℝ) ^ 2)) →
      ∀ α β : Fin (1 + 1) → Fin N → Fin 3 → ℝ,
        IsPicardIteration 1 (1 / 100) 1 4 3 2 1 N 3 3 1 (indicatorBasis 0 2 3) α β dW →
        α 0 = (fun _ _ => 1 / 3) →
      ¬ (let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
        let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis 0 2 3) (α (Fin.last 1) i)
        let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis 0 2 3) (β (Fin.last 1) i)
        let Xh := hybridX 1 (1 / 100) 1 1 N yh w
        let Yh := hybridY 1 (1 / 100) 1 2 1 N yh w
        let Zh := hybridZ 1 (1 / 100) 1 1 N yh zh w
        let m : ℝ → ℝ := fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P
        let XMS := lqXMS 1 (1 / 100) 1 4 3 2 1 m N w
        let lhs := errGridAt P 1 N (lqX S (1 / 100)) (lqY S (1 / 100))
          (fun i _ => oneMat (1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i)))
          (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
        let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
            + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N i) * XMS i ω
              + lqXi 1 4 3 2 1 m (gridTime 1 N i) - Yh i ω))
          + ∑ i : Fin N, meanSq P (fun ω => 1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i) - Zh i ω)
            * ENNReal.ofReal (stepSize 1 N)
        rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)) := by
  refine ⟨2 * ⌈max C 0⌉₊ + 1000, by omega, ?_⟩
  set N := 2 * ⌈max C 0⌉₊ + 1000 with hN_def
  have hN : 1000 ≤ N := by omega
  have hCN : max C 0 ≤ (N : ℝ) / 2 := by
    have := Nat.le_ceil (max C 0)
    have : ((2 * ⌈max C 0⌉₊ + 1000 : ℕ) : ℝ) = 2 * (⌈max C 0⌉₊ : ℝ) + 1000 := by push_cast; ring
    rw [hN_def, this]; linarith
  clear_value N
  intro dW hdW α β hI h0
  have hU := hI 0
  have hc : (0 : Fin 1).castSucc = (0 : Fin (1 + 1)) := rfl
  have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
  rw [hc, hs, h0] at hU
  have hy := picard_fields hN (fun i l => (hdW 0 i l).le) hU
  refine rate_fails_near S hN hCN hy (M := ∑ i, ∑ k, |β (Fin.last 1) i k|) fun i x => ?_
  refine (abs_weightField_three_le _ x).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ k, |β (Fin.last 1) i k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- A Gaussian law with positive variance charges every nonempty open interval. -/
lemma gaussianReal_Ioo_ne_zero {v : NNReal} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    gaussianReal 0 v (Set.Ioo a b) ≠ 0 := by
  intro h
  have := (gaussianReal_absolutelyContinuous' 0 hv) h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- The rate `O(N^{-2})` of the true error (5.5) (lines 3478–3492) is false for outputs of the
hybrid algorithm almost surely in the samples and for every choice of the least-squares
minimisers (`PaperSpec.lq_true_error_output_ae`): at `x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`,
`h̄ = 3`, `c_g = 2`, with three indicator functions on `[0, 2]`, three samples, one Picard
iteration and the initial guess `1/3`, for every `C` there is an `N` at which a set of
realisations of positive probability (`lq_true_error_output_open`) has every output above the
bound. -/
theorem lq_true_error_output_ae_false : ¬ PaperSpec.lq_true_error_output_ae := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC⟩ := h 1 1 1 (1 / 100) 4 3 2 one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S (lqX S (1 / 100)) (lqY S (1 / 100)) (lqZ (1 / 100))
    (lqSolution_solves S (by norm_num) (by norm_num)) (fun _ => 3) (fun _ => 3) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => le_rfl) 0 2 (by norm_num)
    (fun _ _ _ => 1 / 3)
  obtain ⟨N, hN, hfail⟩ := lq_true_error_output_open S C
  have hae := hC N (by omega)
  set r : ℝ := 1 / (6 * (N : ℝ) ^ 2) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set B : Set (Fin 1 → Fin N → Fin 3 → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun i =>
    Set.univ.pi fun l => Set.Ioo (dWdes N i l - r) (dWdes N i l + r) with hB
  have hBbad : B ⊆ {dW | ¬ (∃ α β : Fin (1 + 1) → Fin N → Fin 3 → ℝ,
      IsPicardIteration 1 (1 / 100) 1 4 3 2 1 N 3 3 1 (indicatorBasis 0 2 3) α β dW ∧
        α 0 = (fun _ _ => 1 / 3) ∧
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis 0 2 3) (α (Fin.last 1) i)
      let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis 0 2 3) (β (Fin.last 1) i)
      let Xh := hybridX 1 (1 / 100) 1 1 N yh w
      let Yh := hybridY 1 (1 / 100) 1 2 1 N yh w
      let Zh := hybridZ 1 (1 / 100) 1 1 N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P
      let XMS := lqXMS 1 (1 / 100) 1 4 3 2 1 m N w
      let lhs := errGridAt P 1 N (lqX S (1 / 100)) (lqY S (1 / 100))
        (fun i _ => oneMat (1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N i) * XMS i ω
            + lqXi 1 4 3 2 1 m (gridTime 1 N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => 1 / 100 * lqEta 1 4 2 1 (gridTime 1 N i) - Zh i ω)
          * ENNReal.ofReal (stepSize 1 N)
      lhs ≤ rhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)
        ∧ rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2))} := by
    intro dW hdW ⟨α, β, hI, h0, hcmp⟩
    have hdW' : ∀ p i l, |dW p i l - dWdes N i l| < r := fun p i l => by
      have := Set.mem_univ_pi.1 (Set.mem_univ_pi.1 (Set.mem_univ_pi.1 hdW p) i) l
      rw [abs_sub_lt_iff]; constructor <;> linarith [this.1, this.2]
    exact hfail dW hdW' α β hI h0 hcmp.2
  have hnull := measure_mono_null hBbad (ae_iff.1 hae)
  have hv : Real.toNNReal (stepSize 1 N) ≠ 0 :=
    (Real.toNNReal_pos.2 (stepSize_one_pos (by omega))).ne'
  revert hnull
  rw [hB, PaperSpec.sampleLaw, Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun p _ => ?_
  rw [Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  exact gaussianReal_Ioo_ne_zero hv (by linarith)

end MVFBSDE.Acceptance
