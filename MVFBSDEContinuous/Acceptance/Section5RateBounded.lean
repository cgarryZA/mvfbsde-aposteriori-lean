/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5Rate
import MVFBSDEContinuous.Examples5.LQEuler

/-!
# The remainder of (5.5) is not `O(N^{-2})`, for a family that does not depend on `N`

A second refutation of the printed rate of (5.5) (arXiv v3, lines 3478–3492). The parameters
and the solution are those of `Section5Rate` (`x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`,
`h̄ = 3`, `c_g = 2`, so `η ≡ 2`); the numerical solutions are given for every `N` by `K_N = 3`
indicator functions on `[0, 0]` with all weights of `ŷ_i` equal to `-5` and all weights of `ẑ_i`
equal to `0` (so `ŷ_i ≡ -5`, `ẑ_i ≡ 0` for every `N`). For `N ≥ 8` the right side of (5.5)
exceeds the left side by at least `γ/N` with
`γ = 5(3 B e^{-4}(1 - e^{-2})(12 - 2p_1) - 4σ² e^{-2}) > 0`.

The difference at `t_N = 1` splits into a mean part and a centred part. With `P_N = 𝔼 X^MS_N`,
the mean part is `5((P_N - 6)² - (p_1 - 6)²) = 5 d_N (12 - p_1 - P_N)` with the Euler lag
`d_N = p_1 - P_N ≥ 3 B e^{-4}(1 - e^{-2})/N` (`lqPE_error_ge`). The centred part compares
`𝔼|V_N - σ W_1|²` (`V` the centred Euler scheme of `dU = -2U dt + σ dW`), computed exactly as
`σ²((1 - ρ^{2N})/(4(1 - τ)) + ρ^N)` with `ρ = 1 - 2τ`, with `𝔼|U_1 - σ W_1|²`, which Fatou's lemma
along these Euler schemes bounds by their limit `σ²((1 - e^{-4})/4 + e^{-2})`.

* `ouV`: the centred Euler scheme; `lqXMS_eq_add`: `X^MS_k = P_k + V_k`.
* `integral_ouD_sq`: `𝔼|V_N - σ(W_1 - W_0)|² = ouVar σ N`.
* `meanSq_lqU_sub_W_le`: `𝔼|U_1 - σ(W_1 - W_0)|² ≤ σ²((1 - e^{-4})/4 + e^{-2})`.
* `sum_indicatorBasis_three`: for `x_min ≤ x_max` the three indicator functions sum to one, so
  equal weights give the same constant function on every such interval.
* `lq_true_error_counterexample_bounded_on`, `lq_true_error_counterexample_bounded`,
  `lq_true_error_bounded` (on `[0, 0]`), `lq_true_error_bounded_proper` (on `[0, 2]`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable (S : BrownianSetting P 1)

/-! ### The centred Euler scheme -/

/-- The value `W_{t_k}` of the Brownian motion at the grid time `t_k = k/N`. -/
def wg (N k : ℕ) (ω : Ω) : ℝ := (S.motion.W 0).W (gridTime 1 N k) ω

/-- The centred part `V` of the Euler scheme of `dU = -2U dt + σ dW` on `π_N`. -/
def ouV (N : ℕ) (s : ℝ) (k : ℕ) (ω : Ω) : ℝ := ouNoise N s (fun j => wg S N j ω) k

lemma ouV_succ (N : ℕ) (s : ℝ) (k : ℕ) (ω : Ω) :
    ouV S N s (k + 1) ω = (1 - 2 * stepSize 1 N) * ouV S N s k ω
      + s * (wg S N (k + 1) ω - wg S N k ω) := rfl

lemma ouV_zero (N : ℕ) (s : ℝ) (ω : Ω) : ouV S N s 0 ω = 0 := rfl

lemma gridTime_one_le_succ (N k : ℕ) : gridTime 1 N k ≤ gridTime 1 N (k + 1) := by
  rw [gridTime_one_succ]; have : 0 ≤ stepSize 1 N := by unfold stepSize; positivity
  linarith

lemma gridTime_one_lt_succ {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    gridTime 1 N k < gridTime 1 N (k + 1) := by
  rw [gridTime_one_succ]; linarith [stepSize_one_pos hN]

lemma measurable_wg_filtration (N k : ℕ) :
    Measurable[S.filtration (gridTime 1 N k)] (wg S N k) :=
  (S.isBrownianFiltration 0).measurable _

lemma measurable_wg (N k : ℕ) : Measurable (wg S N k) := (S.motion.W 0).measurable_eval _

lemma memLp_wg (N k : ℕ) : MemLp (wg S N k) 2 P := memLp_W S _

lemma integral_wg (N k : ℕ) : ∫ ω, wg S N k ω ∂P = 0 := integral_W S (gridTime_one_nonneg N k)

lemma measurable_ouV_filtration (N : ℕ) (s : ℝ) (k : ℕ) :
    Measurable[S.filtration (gridTime 1 N k)] (ouV S N s k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hle := S.filtration.mono (gridTime_one_le_succ N k)
    have h1 : Measurable[S.filtration (gridTime 1 N (k + 1))] (ouV S N s k) := ih.mono hle le_rfl
    have h2 : Measurable[S.filtration (gridTime 1 N (k + 1))] (wg S N k) :=
      (measurable_wg_filtration S N k).mono hle le_rfl
    have h3 := measurable_wg_filtration S N (k + 1)
    exact (h1.const_mul _).add ((h3.sub h2).const_mul _)

lemma measurable_ouV (N : ℕ) (s : ℝ) (k : ℕ) : Measurable (ouV S N s k) :=
  (measurable_ouV_filtration S N s k).mono (S.filtration.le _) le_rfl

lemma memLp_ouV (N : ℕ) (s : ℝ) (k : ℕ) : MemLp (ouV S N s k) 2 P := by
  induction k with
  | zero => exact memLp_const 0
  | succ k ih =>
    exact (ih.const_mul _).add (((memLp_wg S N (k + 1)).sub (memLp_wg S N k)).const_mul s)

lemma integral_ouV (N : ℕ) (s : ℝ) (k : ℕ) : ∫ ω, ouV S N s k ω ∂P = 0 := by
  induction k with
  | zero => simp [ouV_zero]
  | succ k ih =>
    simp only [ouV_succ]
    have h1 := ((memLp_ouV S N s k).integrable one_le_two).const_mul (1 - 2 * stepSize 1 N)
    have h2 := (memLp_wg S N (k + 1)).integrable one_le_two
    have h3 := (memLp_wg S N k).integrable one_le_two
    have h4 : Integrable (fun ω => s * (wg S N (k + 1) ω - wg S N k ω)) P := (h2.sub h3).const_mul s
    rw [integral_add h1 h4, integral_const_mul, integral_const_mul,
      integral_sub h2 h3, ih, integral_wg, integral_wg]
    ring

/-! ### Second moments -/

lemma integral_inc_sq {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∫ ω, (wg S N (k + 1) ω - wg S N k ω) ^ 2 ∂P = stepSize 1 N := by
  rw [show (fun ω => (wg S N (k + 1) ω - wg S N k ω) ^ 2) = fun ω =>
      ((S.motion.W 0).W (gridTime 1 N (k + 1)) ω - (S.motion.W 0).W (gridTime 1 N k) ω) ^ 2
    from rfl, S.integral_increment_sq 0 (gridTime_one_nonneg N k) (gridTime_one_lt_succ hN k),
    gridTime_one_succ]
  ring

lemma integral_mul_inc {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {F : Ω → ℝ}
    (hF : Measurable[S.filtration (gridTime 1 N k)] F) :
    ∫ ω, F ω * (wg S N (k + 1) ω - wg S N k ω) ∂P = 0 :=
  LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.integral_mul_increment_eq_zero
    (S.motion.W 0) (S.isBrownianFiltration 0) (gridTime_one_nonneg N k)
    (gridTime_one_lt_succ hN k) hF.stronglyMeasurable (hF.mono (S.filtration.le _) le_rfl)

omit [IsProbabilityMeasure P] in
lemma integrable_mul_of_memLp {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    Integrable (fun ω => F ω * G ω) P := hF.integrable_mul hG

/-- `(1 - ρ²) 𝔼 V_k² = σ² τ (1 - ρ^{2k})`, `ρ = 1 - 2τ`. -/
lemma integral_ouV_sq {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (k : ℕ) :
    (1 - (1 - 2 * stepSize 1 N) ^ 2) * ∫ ω, ouV S N s k ω ^ 2 ∂P
      = s ^ 2 * stepSize 1 N * (1 - (1 - 2 * stepSize 1 N) ^ (2 * k)) := by
  induction k with
  | zero => simp [ouV_zero]
  | succ k ih =>
    set ρ := 1 - 2 * stepSize 1 N
    have hV := memLp_ouV S N s k
    have hD : MemLp (fun ω => wg S N (k + 1) ω - wg S N k ω) 2 P :=
      (memLp_wg S N (k + 1)).sub (memLp_wg S N k)
    have e : (fun ω => ouV S N s (k + 1) ω ^ 2) = fun ω =>
        (ρ ^ 2 * ouV S N s k ω ^ 2
          + (2 * ρ * s) * (ouV S N s k ω * (wg S N (k + 1) ω - wg S N k ω)))
          + s ^ 2 * (wg S N (k + 1) ω - wg S N k ω) ^ 2 := by
      funext ω; rw [ouV_succ]; ring
    have i1 : Integrable (fun ω => ρ ^ 2 * ouV S N s k ω ^ 2) P := hV.integrable_sq.const_mul _
    have i2 : Integrable (fun ω => (2 * ρ * s) *
        (ouV S N s k ω * (wg S N (k + 1) ω - wg S N k ω))) P :=
      (integrable_mul_of_memLp hV hD).const_mul _
    have i3 : Integrable (fun ω => s ^ 2 * (wg S N (k + 1) ω - wg S N k ω) ^ 2) P :=
      hD.integrable_sq.const_mul _
    have i12 : Integrable (fun ω => ρ ^ 2 * ouV S N s k ω ^ 2 + (2 * ρ * s) *
        (ouV S N s k ω * (wg S N (k + 1) ω - wg S N k ω))) P := i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_mul_inc S hN k (measurable_ouV_filtration S N s k),
      integral_inc_sq S hN k]
    have e2 : (1 - ρ ^ 2) * (ρ ^ 2 * ∫ ω, ouV S N s k ω ^ 2 ∂P + 2 * ρ * s * 0
        + s ^ 2 * stepSize 1 N) = ρ ^ 2 * ((1 - ρ ^ 2) * ∫ ω, ouV S N s k ω ^ 2 ∂P)
          + (1 - ρ ^ 2) * s ^ 2 * stepSize 1 N := by ring
    rw [e2, ih]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    ring

/-- `2 𝔼[V_k (W_{t_k} - W_0)] = σ(1 - ρ^k)`. -/
lemma integral_ouV_mul_wg {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (k : ℕ) :
    2 * ∫ ω, ouV S N s k ω * (wg S N k ω - wg S N 0 ω) ∂P
      = s * (1 - (1 - 2 * stepSize 1 N) ^ k) := by
  induction k with
  | zero => simp [ouV_zero]
  | succ k ih =>
    set ρ := 1 - 2 * stepSize 1 N with hρ
    have hV := memLp_ouV S N s k
    have hD : MemLp (fun ω => wg S N (k + 1) ω - wg S N k ω) 2 P :=
      (memLp_wg S N (k + 1)).sub (memLp_wg S N k)
    have hB : MemLp (fun ω => wg S N k ω - wg S N 0 ω) 2 P :=
      (memLp_wg S N k).sub (memLp_wg S N 0)
    have hBm : Measurable[S.filtration (gridTime 1 N k)] (fun ω => wg S N k ω - wg S N 0 ω) :=
      (measurable_wg_filtration S N k).sub ((measurable_wg_filtration S N 0).mono
        (S.filtration.mono (gridTime_one_nonneg N k |>.trans' (by simp [gridTime]))) le_rfl)
    have e : (fun ω => ouV S N s (k + 1) ω * (wg S N (k + 1) ω - wg S N 0 ω)) = fun ω =>
        ((ρ * (ouV S N s k ω * (wg S N k ω - wg S N 0 ω))
          + ρ * (ouV S N s k ω * (wg S N (k + 1) ω - wg S N k ω)))
          + s * ((wg S N k ω - wg S N 0 ω) * (wg S N (k + 1) ω - wg S N k ω)))
          + s * (wg S N (k + 1) ω - wg S N k ω) ^ 2 := by
      funext ω; rw [ouV_succ]; ring
    have i1 := (integrable_mul_of_memLp hV hB).const_mul ρ
    have i2 := (integrable_mul_of_memLp hV hD).const_mul ρ
    have i3 := (integrable_mul_of_memLp hB hD).const_mul s
    have i4 := hD.integrable_sq.const_mul s
    have i12 : Integrable (fun ω => ρ * (ouV S N s k ω * (wg S N k ω - wg S N 0 ω))
        + ρ * (ouV S N s k ω * (wg S N (k + 1) ω - wg S N k ω))) P := i1.add i2
    have i123 : Integrable (fun ω => (ρ * (ouV S N s k ω * (wg S N k ω - wg S N 0 ω))
        + ρ * (ouV S N s k ω * (wg S N (k + 1) ω - wg S N k ω)))
        + s * ((wg S N k ω - wg S N 0 ω) * (wg S N (k + 1) ω - wg S N k ω))) P := i12.add i3
    rw [e, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_mul_inc S hN k (measurable_ouV_filtration S N s k), integral_mul_inc S hN k hBm,
      integral_inc_sq S hN k]
    have e2 : 2 * (ρ * ∫ ω, ouV S N s k ω * (wg S N k ω - wg S N 0 ω) ∂P + ρ * 0 + s * 0
        + s * stepSize 1 N) = ρ * (2 * ∫ ω, ouV S N s k ω * (wg S N k ω - wg S N 0 ω) ∂P)
          + 2 * s * stepSize 1 N := by ring
    rw [e2, ih, pow_succ]
    rw [hρ]; ring

lemma integral_wg_sub_sq {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (wg S N N ω - wg S N 0 ω) ^ 2 ∂P = 1 := by
  have h0 : gridTime 1 N 0 = 0 := by simp [gridTime]
  have h1 : gridTime 1 N N = 1 := gridTime_one_self hN
  simp only [wg, h0, h1]
  rw [S.integral_increment_sq 0 le_rfl one_pos]; ring

/-- The variance `σ²((1 - ρ^{2N})/(4(1 - τ)) + ρ^N)`, `τ = 1/N`, `ρ = 1 - 2/N`, of
`V_N - σ(W_1 - W_0)`. -/
def ouVar (s : ℝ) (N : ℕ) : ℝ :=
  s ^ 2 * ((1 - ((1 - 2 / (N : ℝ)) ^ N) ^ 2) / (4 * (1 - 1 / (N : ℝ))) + (1 - 2 / (N : ℝ)) ^ N)

/-- The difference `D_N = V_N - σ(W_1 - W_0)`. -/
def ouD (N : ℕ) (s : ℝ) (ω : Ω) : ℝ := ouV S N s N ω - s * (wg S N N ω - wg S N 0 ω)

lemma memLp_ouD (N : ℕ) (s : ℝ) : MemLp (ouD S N s) 2 P :=
  (memLp_ouV S N s N).sub (((memLp_wg S N N).sub (memLp_wg S N 0)).const_mul s)

lemma measurable_ouD (N : ℕ) (s : ℝ) : Measurable (ouD S N s) :=
  (measurable_ouV S N s N).sub (((measurable_wg S N N).sub (measurable_wg S N 0)).const_mul s)

lemma integral_ouD (N : ℕ) (s : ℝ) : ∫ ω, ouD S N s ω ∂P = 0 := by
  have h1 := (memLp_ouV S N s N).integrable one_le_two
  have h2 := (memLp_wg S N N).integrable one_le_two
  have h3 := (memLp_wg S N 0).integrable one_le_two
  have h4 : Integrable (fun ω => s * (wg S N N ω - wg S N 0 ω)) P := (h2.sub h3).const_mul s
  unfold ouD
  rw [integral_sub h1 h4, integral_const_mul, integral_sub h2 h3,
    integral_ouV, integral_wg, integral_wg]
  ring

/-- `𝔼|V_N - σ(W_1 - W_0)|² = ouVar σ N` for `N ≥ 2`. -/
lemma integral_ouD_sq {N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    ∫ ω, ouD S N s ω ^ 2 ∂P = ouVar s N := by
  have hN1 : 1 ≤ N := by omega
  have hV := memLp_ouV S N s N
  have hB : MemLp (fun ω => wg S N N ω - wg S N 0 ω) 2 P :=
    (memLp_wg S N N).sub (memLp_wg S N 0)
  have e : (fun ω => ouD S N s ω ^ 2) = fun ω => (ouV S N s N ω ^ 2
      - (2 * s) * (ouV S N s N ω * (wg S N N ω - wg S N 0 ω)))
      + s ^ 2 * (wg S N N ω - wg S N 0 ω) ^ 2 := by
    funext ω; unfold ouD; ring
  have i1 := hV.integrable_sq
  have i2 := (integrable_mul_of_memLp hV hB).const_mul (2 * s)
  have i3 := hB.integrable_sq.const_mul (s ^ 2)
  have i12 : Integrable (fun ω => ouV S N s N ω ^ 2
      - (2 * s) * (ouV S N s N ω * (wg S N N ω - wg S N 0 ω))) P := i1.sub i2
  rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_wg_sub_sq S hN1]
  have hsq := integral_ouV_sq S hN1 s N
  have hcr := integral_ouV_mul_wg S hN1 s N
  have hτ : stepSize 1 N = 1 / N := rfl
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [one_sub_two_mul_stepSize, hτ, pow_mul'] at hsq
  rw [one_sub_two_mul_stepSize] at hcr
  have hq : (1 - (1 - 2 / (N : ℝ)) ^ 2) = 4 / N * (1 - 1 / N) := by field_simp; ring
  have h1N : 0 < 1 - 1 / (N : ℝ) := by
    have : 1 / (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  rw [hq] at hsq
  rw [show ouVar s N = s ^ 2 * ((1 - ((1 - 2 / (N : ℝ)) ^ N) ^ 2) / (4 * (1 - 1 / (N : ℝ)))
    + (1 - 2 / (N : ℝ)) ^ N) from rfl]
  generalize (1 - 2 / (N : ℝ)) ^ N = ρN at hsq hcr ⊢
  generalize ∫ ω, ouV S N s N ω ^ 2 ∂P = I at hsq ⊢
  have hN0 : (0 : ℝ) < N := by linarith
  have hJ : ∫ ω, ouV S N s N ω * (wg S N N ω - wg S N 0 ω) ∂P = s * (1 - ρN) / 2 := by
    linarith
  rw [hJ]
  have hI : I = s ^ 2 * (1 - ρN ^ 2) / (4 * (1 - 1 / N)) := by
    rw [eq_div_iff (by positivity)]
    have : 4 / (N : ℝ) * (1 - 1 / N) * I = s ^ 2 * (1 / N) * (1 - ρN ^ 2) := hsq
    field_simp at this ⊢
    linarith
  rw [hI]
  ring

/-! ### The variance of the Euler scheme against its limit -/

/-- The limit `σ²((1 - e^{-4})/4 + e^{-2})` of `ouVar σ N`. -/
def ouVarLim (s : ℝ) : ℝ := s ^ 2 * ((1 - exp (-2) ^ 2) / 4 + exp (-2))

lemma tendsto_one_sub_two_div_pow :
    Tendsto (fun N : ℕ => (1 - 2 / (N : ℝ)) ^ N) atTop (𝓝 (exp (-2))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-2)).congr fun N => ?_
  ring_nf

lemma tendsto_ouVar (s : ℝ) : Tendsto (ouVar s) atTop (𝓝 (ouVarLim s)) := by
  have h1 := tendsto_one_sub_two_div_pow
  have h2 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (((h1.pow 2).const_sub 1).div ((h2.const_sub 1).const_mul 4) (by norm_num)).add h1
    |>.const_mul (s ^ 2)
  have e : ouVarLim s = s ^ 2 * ((1 - exp (-2) ^ 2) / (4 * (1 - 0)) + exp (-2)) := by
    unfold ouVarLim; norm_num
  rw [e]
  exact h

/-- `ouVar σ N ≥ σ²((1 - e^{-4})/4 + e^{-2}(1 - 4/N))` for `N ≥ 2`. -/
lemma ouVar_ge {N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    s ^ 2 * ((1 - exp (-2) ^ 2) / 4 + exp (-2) * (1 - 4 / N)) ≤ ouVar s N := by
  unfold ouVar
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set x := (1 - 2 / (N : ℝ)) ^ N
  have hx0 : 0 ≤ x := pow_nonneg (one_sub_two_div_nonneg hN) N
  have hx1 : x ≤ exp (-2) := one_sub_two_div_pow_le hN
  have hx2 : exp (-2) * (1 - 4 / N) ≤ x := le_one_sub_two_div_pow hN
  have he1 : exp (-2) < 1 := exp_lt_one_iff.2 (by norm_num)
  have hsq : x ^ 2 ≤ exp (-2) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have hd0 : 0 < 4 * (1 - 1 / (N : ℝ)) := by
    have : 1 / (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hd1 : 4 * (1 - 1 / (N : ℝ)) ≤ 4 := by
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  have h3 : (1 - exp (-2) ^ 2) / 4 ≤ (1 - x ^ 2) / (4 * (1 - 1 / (N : ℝ))) := by
    calc (1 - exp (-2) ^ 2) / 4 ≤ (1 - x ^ 2) / 4 := by gcongr
      _ ≤ (1 - x ^ 2) / (4 * (1 - 1 / (N : ℝ))) :=
        div_le_div_of_nonneg_left (by nlinarith) hd0 hd1
  gcongr

/-! ### Fatou's lemma along the Euler schemes -/

/-- `𝔼|U_1 - σ(W_1 - W_0)|² ≤ σ²((1 - e^{-4})/4 + e^{-2})`: the Euler schemes `V_N - σ(W_1 - W_0)`
converge pathwise to `U_1 - σ(W_1 - W_0)`, and their second moments to the bound. -/
lemma meanSq_lqU_sub_W_le (s : ℝ) :
    meanSq P (fun ω => lqU S s 1 ω - s * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω))
      ≤ ENNReal.ofReal (ouVarLim s) := by
  have hae : ∀ᵐ ω ∂P, contW S 0 ω = 0 ∧ contW S 1 ω = (S.motion.W 0).W 1 ω ∧
      (S.motion.W 0).W 0 ω = 0 ∧
      ∀ M j : ℕ, contW S (gridTime 1 M j) ω = (S.motion.W 0).W (gridTime 1 M j) ω := by
    filter_upwards [contW_ae_eq S 0, contW_ae_eq S 1, (S.motion.W 0).initial_zero,
      ae_all_iff.2 fun M : ℕ => ae_all_iff.2 fun j : ℕ => contW_ae_eq S (gridTime 1 M j)]
      with ω h0 h1 hW0 hM
    exact ⟨h0.trans hW0, h1, hW0, hM⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ => ‖ouD S M s ω‖ₑ ^ 2) atTop
      (𝓝 (‖lqU S s 1 ω - s * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω)‖ₑ ^ 2)) := by
    filter_upwards [hae] with ω ⟨h0, h1, hW0, hM⟩
    have hD : ∀ M : ℕ, ouD S M s ω = -2 * s * ouEuler M (fun r => contW S r ω) M := by
      intro M
      have e := ouNoise_sub_eq M s (f := fun r => contW S r ω) h0 M
      have hg : (fun j => contW S (gridTime 1 M j) ω) = fun j => wg S M j ω :=
        funext fun j => hM M j
      rw [hg, hM M M, hM M 0] at e
      exact e
    have ht : lqU S s 1 ω - s * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω)
        = -2 * s * lqJ S 1 ω := by
      rw [lqU, ← h1, hW0]; ring
    rw [ht]
    simp only [hD]
    have hc := (tendsto_ouEuler (continuous_contW S ω) (hasDerivAt_lqJ S ω) (lqJ_zero S ω))
      |>.const_mul (-2 * s)
    exact ((ENNReal.continuous_pow 2).tendsto _).comp (continuous_enorm.tendsto _ |>.comp hc)
  calc meanSq P (fun ω => lqU S s 1 ω - s * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω))
      = ∫⁻ ω, liminf (fun M : ℕ => ‖ouD S M s ω‖ₑ ^ 2) atTop ∂P := by
        unfold meanSq
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact hω.liminf_eq.symm
    _ ≤ liminf (fun M : ℕ => ∫⁻ ω, ‖ouD S M s ω‖ₑ ^ 2 ∂P) atTop :=
        lintegral_liminf_le' fun M => ((measurable_ouD S M s).enorm.pow_const 2).aemeasurable
    _ = liminf (fun M : ℕ => ENNReal.ofReal (ouVar s M)) atTop := by
        refine Filter.liminf_congr ?_
        filter_upwards [eventually_ge_atTop 2] with M hM
        rw [← integral_ouD_sq S hM s]
        exact meanSq_eq_ofReal (memLp_ouD S M s)
    _ = ENNReal.ofReal (ouVarLim s) :=
        ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_ouVar s)).liminf_eq

/-! ### Auxiliary facts -/

lemma norm_identity_one : ‖Mat.identity 1‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Mat.identity, Fintype.sum_prod_type]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma enorm_oneMat (a : ℝ) : ‖oneMat a‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, oneMat, norm_smul, norm_identity_one, mul_one]

/-- `κ = 𝔼(∫_0^1 |W_r| dr)² ≤ 1`. -/
lemma lqKappa_le_one : lqKappa S ≤ 1 := by
  unfold lqKappa
  calc ∫⁻ ω, lqK S ω ^ 2 ∂P ≤ ∫⁻ ω, (∫⁻ r in Set.Icc (0 : ℝ) 1, ‖contW S r ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        have h := lintegral_sq_le (volume.restrict (Set.Icc (0 : ℝ) 1))
          (f := fun r => ‖contW S r ω‖ₑ) (continuous_contW S ω).measurable.enorm.aemeasurable
        rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          one_mul] at h
        exact h
    _ = ∫⁻ r in Set.Icc (0 : ℝ) 1, ∫⁻ ω, ‖contW S r ω‖ₑ ^ 2 ∂P :=
        lintegral_lintegral_swap ((measurable_uncurry_contW S).enorm.pow_const 2).aemeasurable
    _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        refine setLIntegral_mono measurable_const fun r hr => ?_
        rw [lintegral_contW_sq S hr.1]
        exact ENNReal.ofReal_le_one.2 hr.2
    _ = 1 := by simp

/-- The Euler scheme `X^MS` is its mean `P_k` plus the centred scheme `V_k`. -/
lemma lqXMS_eq_add {N : ℕ} (s : ℝ) {m : ℝ → ℝ} (hN : 1 ≤ N)
    (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, m r = lqQ r) (i : Fin (N + 1)) (ω : Ω) :
    lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i ω = lqPE N i + ouV S N s i ω := by
  induction i using Fin.induction with
  | zero => simp [lqXMS, lqPE, ouV_zero]
  | succ i ih =>
    have hti : gridTime 1 N (i : ℕ) ∈ Set.Icc (0 : ℝ) 1 := gridTime_mem_Icc hN i.castSucc
    have hs : lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i.succ ω =
        eulerStep (lqDrift 1 4 3 2 1 m) (fun _ _ => s) (gridTime 1 N i)
          (lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i.castSucc ω) (stepSize 1 N)
          (S.gridW 1 N i.succ ω 0 - S.gridW 1 N i.castSucc ω 0) := by
      simp only [lqXMS, Fin.induction_succ]
    rw [hs, ih]
    simp only [eulerStep, lqDrift, lqEta_two, lqXi_two hm hti, gridW_zero_apply, Fin.val_succ,
      Fin.val_castSucc, lqPE, ouV_succ, wg]
    ring

/-! ### The two sides of (5.5) for the family `ŷ ≡ -5`, `ẑ ≡ 0` -/

lemma ofReal_add_four_add_forty {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a + 4 + (ENNReal.ofReal b + 40) = ENNReal.ofReal (a + 4 + (b + 40)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ha (by norm_num),
    ENNReal.ofReal_add hb (by norm_num)]
  norm_num

/-- At a grid time `t_i`, `i < N`: the error of `X̂_i = 1 + 5t_i + σ(w_i - w_0)`, `Ŷ_i = -5` is at
most `161`. -/
lemma errAt_castSucc_le_five {N : ℕ} (hN : 1 ≤ N) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ i x, yh i x = -5) (j : Fin N) :
    meanSq P (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (hybridX 1 (7 / 10) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) j.castSucc ω))
      + meanSq P (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (hybridY 1 (7 / 10) 1 2 1 N yh (fun i ω => S.gridW 1 N i ω 0) j.castSucc ω))
      ≤ ENNReal.ofReal 161 := by
  obtain rfl : yh = fun _ _ => -5 := funext fun i => funext fun x => hy i x
  set t := gridTime 1 N (Fin.castSucc j : Fin (N + 1)) with ht_def
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := gridTime_mem_Icc hN _
  have eX : (fun ω => lqX S (7 / 10) t ω
      - oneVec (hybridX 1 (7 / 10) 1 1 N (fun _ _ => -5) (fun i ω => S.gridW 1 N i ω 0)
        j.castSucc ω)) = fun ω => oneVec ((lqP t - 1 - 5 * t) + (lqU S (7 / 10) t ω
          - 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0))) := by
    funext ω
    rw [hybridX_const, lqX, ← oneVec_sub]
    congr 1
    ring
  have eY : (fun ω => lqY S (7 / 10) t ω
      - oneVec (hybridY 1 (7 / 10) 1 2 1 N (fun _ _ => -5) (fun i ω => S.gridW 1 N i ω 0)
        j.castSucc ω)) = fun ω => oneVec ((lqQ t + 5) + 2 * lqU S (7 / 10) t ω) := by
    funext ω
    simp only [hybridY, Fin.lastCases_castSucc, lqY, ← oneVec_sub]
    congr 1
    ring
  have hU := memLp_lqU S (P := P) (s := 7 / 10) (by norm_num) (by norm_num) ht
  have hU0 := integral_lqU S (P := P) (7 / 10) ht
  have h2U : MemLp (fun ω => 2 * lqU S (7 / 10) t ω) 2 P := hU.const_mul 2
  have h2U0 : ∫ ω, 2 * lqU S (7 / 10) t ω ∂P = 0 := by rw [integral_const_mul, hU0, mul_zero]
  rw [eX, eY, meanSq_oneVec, meanSq_oneVec,
    meanSq_add_centered _ (memLp_lqU_sub_gridW S hN _) (integral_lqU_sub_gridW S hN _),
    meanSq_add_centered _ h2U h2U0, meanSq_two_mul]
  have hκ := lqKappa_le_one S
  have hG : meanSq P (fun ω => lqU S (7 / 10) t ω
      - 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0)) ≤ 4 := by
    refine (meanSq_lqU_sub_gridW_le S hN j.castSucc).trans ?_
    calc 4 * lqKappa S ≤ 4 * 1 := by gcongr
      _ = 4 := mul_one 4
  have hUU : 4 * meanSq P (lqU S (7 / 10) t) ≤ 40 := by
    have h := lintegral_lqU_sq_le S (P := P) (s := 7 / 10) (by norm_num) (by norm_num) ht
    calc 4 * meanSq P (lqU S (7 / 10) t) ≤ 4 * (2 * (4 * 1 + 1)) := by
          unfold meanSq; gcongr; exact h.trans (by gcongr)
      _ = 40 := by norm_num
  have hp := lqP_nonneg t
  have hp3 := lqP_le ht.2 ht.1
  have hq := abs_lqQ_le ht.2 ht.1
  rw [abs_le] at hq
  have ha1 : ENNReal.ofReal ((lqP t - 1 - 5 * t) ^ 2) ≤ ENNReal.ofReal 36 :=
    ENNReal.ofReal_le_ofReal (by nlinarith [ht.1, ht.2])
  have ha2 : ENNReal.ofReal ((lqQ t + 5) ^ 2) ≤ ENNReal.ofReal 81 :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  calc _ ≤ ENNReal.ofReal 36 + 4 + (ENNReal.ofReal 81 + 40) := by gcongr
    _ = ENNReal.ofReal 161 := by
        rw [ofReal_add_four_add_forty (by norm_num) (by norm_num)]; norm_num

/-- At `t_N = 1`: the error of `X̂_N`, `Ŷ_N = 2X̂_N` is at most `5((p_1 - 6)² + ν)`, with `ν` the
limit `ouVarLim σ` of the Euler variances. -/
lemma errAt_last_le_five {N : ℕ} (hN : 1 ≤ N) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ i x, yh i x = -5) :
    meanSq P (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.last N)) ω
        - oneVec (hybridX 1 (7 / 10) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω))
      + meanSq P (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.last N)) ω
        - oneVec (hybridY 1 (7 / 10) 1 2 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω))
      ≤ ENNReal.ofReal (5 * ((lqP 1 - 6) ^ 2 + ouVarLim (7 / 10))) := by
  obtain rfl : yh = fun _ _ => -5 := funext fun i => funext fun x => hy i x
  have h1 : gridTime 1 N (Fin.last N : ℕ) = 1 := by
    rw [Fin.val_last]; exact gridTime_one_self hN
  set G : Ω → ℝ := fun ω => lqU S (7 / 10) (gridTime 1 N (Fin.last N)) ω
    - 7 / 10 * (S.gridW 1 N (Fin.last N) ω 0 - S.gridW 1 N 0 ω 0) with hG
  have eX : (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.last N)) ω
      - oneVec (hybridX 1 (7 / 10) 1 1 N (fun _ _ => -5) (fun i ω => S.gridW 1 N i ω 0)
        (Fin.last N) ω)) = fun ω => oneVec ((lqP 1 - 6) + G ω) := by
    funext ω
    rw [hybridX_const, lqX, ← oneVec_sub, hG]
    simp only [h1]
    congr 1
    ring
  have eY : (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.last N)) ω
      - oneVec (hybridY 1 (7 / 10) 1 2 1 N (fun _ _ => -5) (fun i ω => S.gridW 1 N i ω 0)
        (Fin.last N) ω)) = fun ω => oneVec (2 * ((lqP 1 - 6) + G ω)) := by
    funext ω
    simp only [hybridY, Fin.lastCases_last, lqY, ← oneVec_sub]
    rw [hybridX_const, hG]
    simp only [h1, lqQ_one]
    congr 1
    ring
  rw [eX, eY, meanSq_oneVec, meanSq_oneVec, meanSq_two_mul,
    meanSq_add_centered _ (memLp_lqU_sub_gridW S hN _) (integral_lqU_sub_gridW S hN _)]
  have hGe : G = fun ω => lqU S (7 / 10) 1 ω
      - 7 / 10 * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω) := by
    funext ω
    rw [hG]
    simp only [gridW_zero_apply, h1]
    simp [gridTime]
  have hU : meanSq P G ≤ ENNReal.ofReal (ouVarLim (7 / 10)) := by
    rw [hGe]; exact meanSq_lqU_sub_W_le S (7 / 10)
  have hν : 0 ≤ ouVarLim (7 / 10) := by
    unfold ouVarLim
    have := exp_neg_two_mem
    nlinarith [this.1, this.2]
  calc _ = 5 * (ENNReal.ofReal ((lqP 1 - 6) ^ 2) + meanSq P G) := by ring
    _ ≤ 5 * (ENNReal.ofReal ((lqP 1 - 6) ^ 2) + ENNReal.ofReal (ouVarLim (7 / 10))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) hν, ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- At `t_N = 1`: the right side of (5.5) is at least `5((P_N - 6)² + ouVar σ N)`. -/
lemma rhsAt_last_ge_five {N : ℕ} (hN : 2 ≤ N) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ i x, yh i x = -5) :
    ENNReal.ofReal (5 * ((lqPE N N - 6) ^ 2 + ouVar (7 / 10) N)) ≤
      meanSq P (fun ω => lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
          (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω
          - hybridX 1 (7 / 10) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω)
        + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N))
            * lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
              (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω
          + lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) (gridTime 1 N (Fin.last N))
          - hybridY 1 (7 / 10) 1 2 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω) := by
  have hN1 : 1 ≤ N := by omega
  obtain rfl : yh = fun _ _ => -5 := funext fun i => funext fun x => hy i x
  have hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) r = lqQ r :=
    fun r hr => integral_lqY S (by norm_num) (by norm_num) hr
  have h1 : gridTime 1 N (Fin.last N : ℕ) = 1 := by
    rw [Fin.val_last]; exact gridTime_one_self hN1
  set X := lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
    (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) with hX
  have hXe : ∀ ω, X ω = lqPE N N + ouV S N (7 / 10) N ω := fun ω => by
    rw [hX, lqXMS_eq_add S (7 / 10) hN1 hm (Fin.last N) ω, Fin.val_last]
  clear_value X
  have eF : (fun ω => X ω - hybridX 1 (7 / 10) 1 1 N (fun _ _ => -5)
      (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω)
      = fun ω => (lqPE N N - 6) + ouD S N (7 / 10) ω := by
    funext ω
    rw [hXe, hybridX_const, h1]
    simp only [ouD, wg, gridW_zero_apply, Fin.val_last, Fin.val_zero]
    ring
  have e2 : (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N)) * X ω
      + lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) (gridTime 1 N (Fin.last N))
      - hybridY 1 (7 / 10) 1 2 1 N (fun _ _ => -5) (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω)
      = fun ω => 2 * ((lqPE N N - 6) + ouD S N (7 / 10) ω) := by
    funext ω
    rw [lqEta_two, lqXi_two hm (gridTime_mem_Icc hN1 _)]
    simp only [h1, lqQ_one, hybridY, Fin.lastCases_last]
    have := congrFun eF ω
    simp only at this
    linear_combination 2 * this
  rw [e2, eF, meanSq_two_mul,
    meanSq_add_centered _ (memLp_ouD S N (7 / 10)) (integral_ouD S N (7 / 10)),
    meanSq_eq_ofReal (memLp_ouD S N (7 / 10)), integral_ouD_sq S hN]
  have hv : 0 ≤ ouVar (7 / 10) N := by
    rw [← integral_ouD_sq S (P := P) hN]; exact integral_nonneg fun _ => sq_nonneg _
  rw [← ENNReal.ofReal_add (sq_nonneg _) hv, ENNReal.ofReal_mul (by norm_num)]
  norm_num
  ring_nf
  exact le_rfl

/-- The control part of the right side of (5.5) for `ẑ ≡ 0`. -/
lemma zsum_eq_real {N : ℕ} (hN : 1 ≤ N) (yh zh : Fin N → ℝ → ℝ) (hz : ∀ i x, zh i x = 0) :
    ∑ i : Fin N, meanSq P (fun ω => 7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i)
        - hybridZ 1 (7 / 10) 1 1 N yh zh (fun i ω => S.gridW 1 N i ω 0) i ω)
        * ENNReal.ofReal (stepSize 1 N)
      = ‖oneMat (7 / 10 * 2)‖ₑ ^ 2 := by
  have e : ∀ i : Fin N, meanSq P (fun ω => 7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i)
      - hybridZ 1 (7 / 10) 1 1 N yh zh (fun i ω => S.gridW 1 N i ω 0) i ω)
      = ‖oneMat (7 / 10 * 2)‖ₑ ^ 2 := fun i => by
    rw [enorm_oneMat]
    simp only [hybridZ, hz, lqEta_two, meanSq, sub_zero, lintegral_const, measure_univ, mul_one]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (N : ℝ≥0∞) * ENNReal.ofReal (stepSize 1 N) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), stepSize]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
    simp
  calc (N : ℝ≥0∞) * (‖oneMat (7 / 10 * 2)‖ₑ ^ 2 * ENNReal.ofReal (stepSize 1 N))
      = ‖oneMat (7 / 10 * 2)‖ₑ ^ 2 * ((N : ℝ≥0∞) * ENNReal.ofReal (stepSize 1 N)) := by ring
    _ = _ := by rw [h1, mul_one]

/-! ### The counterexample -/

/-- The numerical core: for `N ≥ 8` and `max(C, 0) < N`, the right side of (5.5) at `t_N`
exceeds every bound of the left side by more than `max(C, 0)/N²`. The margin at `t_N` is at
least `1/N`. -/
lemma core_ineq {N : ℕ} (hN : 8 ≤ N) {C : ℝ} (hC : max C 0 < N) :
    max 161 (5 * ((lqP 1 - 6) ^ 2 + ouVarLim (7 / 10))) + max C 0 / (N : ℝ) ^ 2
      < 5 * ((lqPE N N - 6) ^ 2 + ouVar (7 / 10) N) := by
  have hN2 : 2 ≤ N := by omega
  have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set K := 1 / (N : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hK8 : K ≤ 1 / 8 := by rw [hK]; exact one_div_le_one_div_of_le (by norm_num) hN'
  have hτ : stepSize 1 N = K := rfl
  obtain ⟨hu1, hu2⟩ := exp_neg_two_mem
  set u := exp (-2) with hu
  have h4 : exp (-4) = u ^ 2 := by rw [hu, sq, ← exp_add]; norm_num
  have hp1 := lqP_one_le
  have hp0 := lqP_nonneg 1
  have hB := lqB_ge
  -- the Euler lag
  have hd := lqPE_error_ge hN (le_refl N)
  rw [gridTime_one_self (by omega), hτ, h4] at hd
  have hρ : (1 - 2 * stepSize 1 N) ^ N ≤ u := by
    rw [one_sub_two_mul_stepSize]; exact one_sub_two_div_pow_le hN2
  rw [hτ] at hρ
  set d := lqP 1 - lqPE N N with hd_def
  have hd0 : 3 * lqB * u ^ 2 * K * (1 - u) ≤ d := by
    refine le_trans ?_ hd
    have : 0 ≤ 3 * lqB * u ^ 2 * K := by positivity
    nlinarith
  -- the variance
  have hv := ouVar_ge hN2 (7 / 10)
  rw [show 4 / (N : ℝ) = 4 * K by rw [hK]; ring] at hv
  set v := ouVar (7 / 10) N
  have hPN : lqPE N N = lqP 1 - d := by rw [hd_def]; ring
  -- numerical constants
  have hc1 : 0.0156 ≤ u ^ 2 * (1 - u) := by nlinarith
  have hc2 : 35.5 ≤ 3 * lqB * (12 - 2 * lqP 1) := by nlinarith
  have hc3 : 1 ≤ 5 * (3 * lqB * u ^ 2 * (1 - u) * (12 - 2 * lqP 1) - 4 * (7 / 10) ^ 2 * u) := by
    have : 0.0156 * 35.5 ≤ (u ^ 2 * (1 - u)) * (3 * lqB * (12 - 2 * lqP 1)) :=
      mul_le_mul hc1 hc2 (by norm_num) (by nlinarith)
    nlinarith
  have hCK : max C 0 / (N : ℝ) ^ 2 < K := by
    rw [hK, div_lt_div_iff₀ (by positivity) hN0]
    have := le_max_right C 0
    nlinarith
  have hdpos : 0 ≤ d := le_trans (mul_nonneg (by have := lqB_pos; positivity) (by linarith)) hd0
  rw [hPN, ← max_add_add_right]
  have hv0 : 0 ≤ v := le_trans (by nlinarith) hv
  refine max_lt ?_ ?_
  · have h6 : 5.95 ≤ 6 - (lqP 1 - d) := by linarith
    have h7 : 35.4 ≤ (lqP 1 - d - 6) ^ 2 := by nlinarith
    linarith
  · have e1 : (lqP 1 - d - 6) ^ 2 - (lqP 1 - 6) ^ 2 = d * (12 - 2 * lqP 1) + d ^ 2 := by ring
    have e2 : 3 * lqB * u ^ 2 * K * (1 - u) * (12 - 2 * lqP 1) ≤ d * (12 - 2 * lqP 1) :=
      mul_le_mul_of_nonneg_right hd0 (by linarith)
    have e3 : -(7 / 10) ^ 2 * u * 4 * K ≤ v - ouVarLim (7 / 10) := by
      rw [show ouVarLim (7 / 10) = (7 / 10) ^ 2 * ((1 - u ^ 2) / 4 + u) from rfl]
      linarith [hv]
    have e4 : K * 1 ≤ K * (5 * (3 * lqB * u ^ 2 * (1 - u) * (12 - 2 * lqP 1)
        - 4 * (7 / 10) ^ 2 * u)) := mul_le_mul_of_nonneg_left hc3 hK0.le
    linarith [sq_nonneg d]

omit [MeasurableSpace Ω] in
lemma not_le_of_bounds_cancel {n : ℕ} {L R : Fin (n + 1) → ℝ≥0∞} {ZL ZR z c : ℝ≥0∞}
    (h : (⨆ i, R i) + ZR ≤ ((⨆ i, L i) + ZL) + c) (hZL : ZL = z) (hZR : ZR = z) (hz : z ≠ ⊤)
    {j : Fin (n + 1)} {Rr Lb δ : ℝ} (hL : ∀ i, L i ≤ ENNReal.ofReal Lb)
    (hR : ENNReal.ofReal Rr ≤ R j) (hc : c ≤ ENNReal.ofReal δ) (hLb : 0 ≤ Lb) (hδ : 0 ≤ δ)
    (hlt : Lb + δ < Rr) : False := by
  rw [hZL, hZR] at h
  have h' : (⨆ i, R i) + z ≤ ((⨆ i, L i) + c) + z := by
    calc _ ≤ ((⨆ i, L i) + z) + c := h
      _ = ((⨆ i, L i) + c) + z := by ring
  have h2 := (ENNReal.add_le_add_iff_right hz).1 h'
  have h3 : ENNReal.ofReal Rr ≤ ENNReal.ofReal (Lb + δ) :=
    calc ENNReal.ofReal Rr ≤ R j := hR
      _ ≤ ⨆ i, R i := le_iSup R j
      _ ≤ (⨆ i, L i) + c := h2
      _ ≤ ENNReal.ofReal Lb + ENNReal.ofReal δ := add_le_add (iSup_le hL) hc
      _ = ENNReal.ofReal (Lb + δ) := (ENNReal.ofReal_add hLb hδ).symm
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
  linarith

/-! ### Three indicator functions on any interval -/

/-- For `x_min ≤ x_max`, the three indicator functions of `(-∞, x_min)`, `[x_min, x_max)` and
`[x_max, ∞)` sum to one at every point. -/
lemma sum_indicatorBasis_three {xmin xmax : ℝ} (hx : xmin ≤ xmax) (x : ℝ) :
    ∑ j, indicatorBasis xmin xmax 3 j x = 1 := by
  simp only [Fin.sum_univ_three, indicatorBasis]
  norm_num
  rcases lt_or_ge x xmin with h1 | h1
  · simp [Set.indicator_of_mem (Set.mem_Iio.2 h1),
      Set.indicator_of_notMem (show x ∉ Set.Ico xmin xmax from fun h => absurd h.1 (not_le.2 h1)),
      Set.indicator_of_notMem (show x ∉ Set.Ici xmax from fun h => absurd (h1.trans_le hx)
        (not_lt.2 h))]
  · rcases lt_or_ge x xmax with h2 | h2
    · simp [Set.indicator_of_notMem (show x ∉ Set.Iio xmin from not_lt.2 h1),
        Set.indicator_of_mem (show x ∈ Set.Ico xmin xmax from ⟨h1, h2⟩),
        Set.indicator_of_notMem (show x ∉ Set.Ici xmax from not_le.2 h2)]
    · simp [Set.indicator_of_notMem (show x ∉ Set.Iio xmin from not_lt.2 h1),
        Set.indicator_of_notMem (show x ∉ Set.Ico xmin xmax from fun h => absurd h.2 (not_lt.2 h2)),
        Set.indicator_of_mem (show x ∈ Set.Ici xmax from h2)]

/-- For `x_min ≤ x_max`, three indicator functions with the weights `(c, c, c)` give the
constant `c`. -/
lemma weightField_indicatorBasis_three_const {xmin xmax : ℝ} (hx : xmin ≤ xmax) (c x : ℝ) :
    weightField (indicatorBasis xmin xmax 3) (fun _ => c) x = c := by
  rw [weightField, ← Finset.mul_sum, sum_indicatorBasis_three hx, mul_one]

/-- For every constant `C` and every interval `[x_min, x_max]`, there is an `N` at which the
right side of (5.5) exceeds the left side plus `C/N²`, for the solution `lqSolution_solves` and
the numerical solutions given for every `N` by the weights `-5` for `ŷ` and `0` for `ẑ` on three
indicator functions on `[x_min, x_max]`. -/
theorem lq_true_error_counterexample_bounded_on {xmin xmax : ℝ} (hx : xmin ≤ xmax) (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ¬ (
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
      let yh : Fin N → ℝ → ℝ := fun _ => weightField (indicatorBasis xmin xmax 3) fun _ => -5
      let zh : Fin N → ℝ → ℝ := fun _ => weightField (indicatorBasis xmin xmax 3) fun _ => 0
      let Xh := hybridX 1 (7 / 10) 1 1 N yh w
      let Yh := hybridY 1 (7 / 10) 1 2 1 N yh w
      let Zh := hybridZ 1 (7 / 10) 1 1 N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P
      let XMS := lqXMS 1 (7 / 10) 1 4 3 2 1 m N w
      let lhs := errGridAt P 1 N (lqX S (7 / 10)) (lqY S (7 / 10))
        (fun i _ => oneMat (7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N i) * XMS i ω
            + lqXi 1 4 3 2 1 m (gridTime 1 N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => 7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i) - Zh i ω)
          * ENNReal.ofReal (stepSize 1 N)
      rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)) := by
  refine ⟨⌈max C 0⌉₊ + 8, by omega, ?_⟩
  set N := ⌈max C 0⌉₊ + 8 with hN_def
  have hN8 : 8 ≤ N := by omega
  have hN : 1 ≤ N := by omega
  have hCN : max C 0 < N := by
    have := Nat.le_ceil (max C 0)
    have : ((⌈max C 0⌉₊ + 8 : ℕ) : ℝ) = (⌈max C 0⌉₊ : ℝ) + 8 := by push_cast; ring
    rw [hN_def, this]; linarith
  intro h
  dsimp only [errGridAt] at h
  have hy : ∀ (i : Fin N) (x : ℝ), (fun (_ : Fin N) =>
      weightField (indicatorBasis xmin xmax 3) fun (_ : Fin 3) => (-5 : ℝ)) i x = -5 :=
    fun i x => weightField_indicatorBasis_three_const hx _ x
  have hz : ∀ (i : Fin N) (x : ℝ), (fun (_ : Fin N) =>
      weightField (indicatorBasis xmin xmax 3) fun (_ : Fin 3) => (0 : ℝ)) i x = 0 :=
    fun i x => weightField_indicatorBasis_three_const hx _ x
  have hcore := core_ineq hN8 hCN
  clear_value N
  have hν : 0 ≤ ouVarLim (7 / 10) := by
    unfold ouVarLim
    have := exp_neg_two_mem
    nlinarith [this.1, this.2]
  refine not_le_of_bounds_cancel h (zsum_eq S hN _ _ hz) (zsum_eq_real S hN _ _ hz)
    (ENNReal.pow_ne_top enorm_ne_top) (j := Fin.last N)
    (Lb := max 161 (5 * ((lqP 1 - 6) ^ 2 + ouVarLim (7 / 10)))) (δ := max C 0 / (N : ℝ) ^ 2)
    (fun i => ?_) (rhsAt_last_ge_five S (by omega) hy) ?_ (le_max_of_le_left (by norm_num))
    (by positivity) hcore
  · induction i using Fin.lastCases with
    | last =>
      exact (errAt_last_le_five S hN hy).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    | cast j =>
      exact (errAt_castSucc_le_five S hN hy j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_max_left _ _

/-- For every constant `C` there is an `N` at which the right side of (5.5) exceeds the left
side plus `C/N²`, for the solution `lqSolution_solves` and the numerical solutions given for
every `N` by the weights `-5` for `ŷ` and `0` for `ẑ` on three indicator functions on `[0, 0]`. -/
theorem lq_true_error_counterexample_bounded (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ¬ (
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
      let yh : Fin N → ℝ → ℝ := fun _ => weightField (indicatorBasis 0 0 3) fun _ => -5
      let zh : Fin N → ℝ → ℝ := fun _ => weightField (indicatorBasis 0 0 3) fun _ => 0
      let Xh := hybridX 1 (7 / 10) 1 1 N yh w
      let Yh := hybridY 1 (7 / 10) 1 2 1 N yh w
      let Zh := hybridZ 1 (7 / 10) 1 1 N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P
      let XMS := lqXMS 1 (7 / 10) 1 4 3 2 1 m N w
      let lhs := errGridAt P 1 N (lqX S (7 / 10)) (lqY S (7 / 10))
        (fun i _ => oneMat (7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N i) * XMS i ω
            + lqXi 1 4 3 2 1 m (gridTime 1 N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => 7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i) - Zh i ω)
          * ENNReal.ofReal (stepSize 1 N)
      rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)) :=
  lq_true_error_counterexample_bounded_on S le_rfl C

/-- The rate `O(N^{-2})` of the true error (5.5) (lines 3478–3492) as printed is false, already
for numerical solutions that do not depend on `N`: at `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`,
`h̄ = 3`, `c_g = 2`, on a complete space with a Brownian setting in dimension one, for the
solution `(p + U, q + 2U, 2σ)` of (5.1) and the numerical solutions with `K_N = 3` indicator
functions on `[0, 0]`, weights `-5` for `ŷ` and `0` for `ẑ` at every `N`, no constant `C`
bounds the difference of the two sides by `C/N²`. -/
theorem lq_true_error_bounded : ¬ PaperSpec.lq_true_error := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC⟩ := h 1 1 1 (7 / 10) 4 3 2 one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S (lqX S (7 / 10)) (lqY S (7 / 10)) (lqZ (7 / 10))
    (lqSolution_solves S (by norm_num) (by norm_num)) (fun _ => 3) (fun _ => le_rfl) 0 0
    (fun _ _ _ => -5) (fun _ _ _ => 0)
  obtain ⟨N, hN, hfail⟩ := lq_true_error_counterexample_bounded S C
  exact hfail (hC N hN).2

/-- The rate `O(N^{-2})` of the true error (5.5) (lines 3478–3492) as printed is false on a fixed
family on a proper computational interval: at `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`,
`h̄ = 3`, `c_g = 2`, on a complete space with a Brownian setting in dimension one, for the
solution `(p + U, q + 2U, 2σ)` of (5.1) and the numerical solutions with `K_N = 3` indicator
functions on `[0, 2]`, weights `-5` for `ŷ` and `0` for `ẑ` at every `N`, no constant `C`
bounds the difference of the two sides by `C/N²`. -/
theorem lq_true_error_bounded_proper : ¬ PaperSpec.lq_true_error := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC⟩ := h 1 1 1 (7 / 10) 4 3 2 one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S (lqX S (7 / 10)) (lqY S (7 / 10)) (lqZ (7 / 10))
    (lqSolution_solves S (by norm_num) (by norm_num)) (fun _ => 3) (fun _ => le_rfl) 0 2
    (fun _ _ _ => -5) (fun _ _ _ => 0)
  obtain ⟨N, hN, hfail⟩ := lq_true_error_counterexample_bounded_on S (by norm_num : (0 : ℝ) ≤ 2) C
  exact hfail (hC N hN).2

end MVFBSDE.Acceptance
