/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5
import MVFBSDEContinuous.Examples5.LQSolution

/-!
# The remainder of (5.5) is not `O(N^{-2})`

A refutation of the printed rate of (5.5) (arXiv v3, lines 3478–3492), `lq_true_error`. At
`x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2` (so that `η ≡ 2`), with the solution
`lqSolution_solves` of (5.1), and the numerical solutions given for each `N` by `K_N = 3` indicator
functions on `[0, 0]` with all weights of `ŷ_i` equal to `-N⁴` and all weights of `ẑ_i` equal to
`0` (so `ŷ_i ≡ -N⁴`, `ẑ_i ≡ 0`), the right side of (5.5) exceeds the left side by a quantity
that tends to infinity: the mean `𝔼 X^MS_N` lags behind `𝔼 X_1` by at least `A τ_N²/2`
(`lqPE_error`), and this lag is multiplied by the distance `≈ N⁴` of `X̂_N` from `X_1`.

* `weightField_indicatorBasis_const`: on `[0, 0]` with `K = 3`, constant weights give a
  constant function.
* `hybridX_const`, `integral_lqXMS`: the scheme `X̂` and the mean of `X^MS` in closed form.
* `lq_true_error_counterexample`: in every Brownian setting of dimension one, the printed bound
  fails for this solution and family, for every constant `C`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- On `[0, 0]` with three indicator functions, the weights `(c, c, c)` give the constant `c`. -/
lemma weightField_indicatorBasis_const (c x : ℝ) :
    weightField (indicatorBasis 0 0 3) (fun _ => c) x = c := by
  simp only [weightField, Fin.sum_univ_three, indicatorBasis]
  norm_num
  by_cases hx : x < 0
  · simp [Set.indicator_of_mem (Set.mem_Iio.2 hx),
      Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from fun h => absurd h (not_le.2 hx))]
  · simp [Set.indicator_of_notMem (show x ∉ Set.Iio (0 : ℝ) from hx),
      Set.indicator_of_mem (Set.mem_Ici.2 (not_lt.1 hx))]

omit [MeasurableSpace Ω] in
/-- The forward component of the hybrid scheme with `c_α = x_0 = T = 1` and the constant decoupling
functions `ŷ_i ≡ -M`: `X̂_i = 1 + M t_i + σ (w_i - w_0)`. -/
lemma hybridX_const (s M : ℝ) (N : ℕ) (w : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) (ω : Ω) :
    hybridX 1 s 1 1 N (fun _ _ => -M) w i ω = 1 + M * gridTime 1 N i + s * (w i ω - w 0 ω) := by
  induction i using Fin.induction with
  | zero => simp [hybridX, gridTime]
  | succ i ih =>
    simp only [hybridX, Fin.induction_succ] at ih ⊢
    rw [ih]
    simp only [gridTime, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring

/-! ### Second moments -/

omit [IsProbabilityMeasure P] in
lemma meanSq_eq_ofReal {F : Ω → ℝ} (hF : MemLp F 2 P) :
    meanSq P F = ENNReal.ofReal (∫ ω, F ω ^ 2 ∂P) := by
  unfold meanSq
  rw [ofReal_integral_eq_lintegral_ofReal hF.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  funext ω
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

lemma enorm_sq_eq_ofReal (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- `𝔼|a + G|² ≤ 2(a² + 𝔼|G|²)`. -/
lemma meanSq_add_le (a : ℝ) (G : Ω → ℝ) :
    meanSq P (fun ω => a + G ω) ≤ 2 * (ENNReal.ofReal (a ^ 2) + meanSq P G) := by
  unfold meanSq
  calc ∫⁻ ω, ‖a + G ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, 2 * (ENNReal.ofReal (a ^ 2) + ‖G ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← enorm_sq_eq_ofReal]
        exact le_trans (by gcongr; exact enorm_add_le _ _) (ennreal_sq_add_le _ _)
    _ = 2 * (ENNReal.ofReal (a ^ 2) + ∫⁻ ω, ‖G ω‖ₑ ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const]
        simp

/-- `𝔼|a + G|² = a² + 𝔼|G|²` for a centred square-integrable `G`. -/
lemma meanSq_add_centered (a : ℝ) {G : Ω → ℝ} (hG : MemLp G 2 P) (h0 : ∫ ω, G ω ∂P = 0) :
    meanSq P (fun ω => a + G ω) = ENNReal.ofReal (a ^ 2) + meanSq P G := by
  rw [meanSq_eq_ofReal (F := fun ω => a + G ω) ((memLp_const a).add hG), meanSq_eq_ofReal hG]
  have e : (fun ω => (a + G ω) ^ 2) = fun ω => (a ^ 2 + 2 * a * G ω) + G ω ^ 2 := by
    funext ω; ring
  have h1 : Integrable (fun ω => a ^ 2 + 2 * a * G ω) P :=
    (integrable_const _).add ((hG.integrable one_le_two).const_mul _)
  have h2 : Integrable (fun ω => 2 * a * G ω) P := (hG.integrable one_le_two).const_mul _
  rw [e, integral_add h1 hG.integrable_sq, integral_add (integrable_const _) h2,
    integral_const_mul, h0]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  exact ENNReal.ofReal_add (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

omit [IsProbabilityMeasure P] in
lemma meanSq_two_mul (F : Ω → ℝ) : meanSq P (fun ω => 2 * F ω) = 4 * meanSq P F := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  congr 1
  funext ω
  rw [enorm_mul, mul_pow, enorm_sq_eq_ofReal]
  norm_num

/-- Jensen: `(𝔼 F)² ≤ 𝔼|F|²`. -/
lemma ofReal_sq_integral_le {F : Ω → ℝ} (hF : MemLp F 2 P) :
    ENNReal.ofReal ((∫ ω, F ω ∂P) ^ 2) ≤ meanSq P F := by
  rw [meanSq_eq_ofReal hF]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_integral_sq_le hF
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-! ### The Brownian grid values -/

variable (S : BrownianSetting P 1)

lemma integral_W {t : ℝ} (ht : 0 ≤ t) : ∫ ω, (S.motion.W 0).W t ω ∂P = 0 := by
  rw [← integral_contW S ht]
  exact integral_congr_ae (contW_ae_eq S t).symm

lemma memLp_W (t : ℝ) : MemLp ((S.motion.W 0).W t) 2 P :=
  LevyStochCalc.Brownian.Martingale.brownianMotion_memLp_2 (S.motion.W 0) t

lemma gridW_zero_apply (T : ℝ) (N : ℕ) (i : Fin (N + 1)) (ω : Ω) :
    S.gridW T N i ω 0 = (S.motion.W 0).W (gridTime T N i) ω := rfl

lemma gridTime_mem_Icc {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    gridTime 1 N i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨gridTime_one_nonneg N i, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  simp only [gridTime, stepSize]
  rw [mul_one_div, div_le_one hN']
  exact hi

/-- The Euler scheme `X^MS` with `η ≡ 2` and `ξ = q - 2p`: square integrable, with mean the
Euler scheme `lqPE` of the mean equation. -/
lemma lqXMS_mean {N : ℕ} (hN : 1 ≤ N) (s : ℝ) {m : ℝ → ℝ}
    (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, m r = lqQ r) (i : Fin (N + 1)) :
    MemLp (lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i) 2 P ∧
      ∫ ω, lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i ω ∂P = lqPE N i := by
  induction i using Fin.induction with
  | zero => exact ⟨by simpa [lqXMS] using memLp_const (1 : ℝ), by simp [lqXMS, lqPE]⟩
  | succ i ih =>
    obtain ⟨hmem, hint⟩ := ih
    set X := lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i.castSucc
    have hti : gridTime 1 N (i : ℕ) ∈ Set.Icc (0 : ℝ) 1 := gridTime_mem_Icc hN i.castSucc
    have e : lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i.succ = fun ω =>
        (1 - 2 * stepSize 1 N) * X ω
          - stepSize 1 N * (lqQ (gridTime 1 N i) - 2 * lqP (gridTime 1 N i))
          + s * ((S.motion.W 0).W (gridTime 1 N (i.succ : ℕ)) ω
            - (S.motion.W 0).W (gridTime 1 N (i.castSucc : ℕ)) ω) := by
      funext ω
      have hs : lqXMS 1 s 1 4 3 2 1 m N (fun i ω => S.gridW 1 N i ω 0) i.succ ω =
          eulerStep (lqDrift 1 4 3 2 1 m) (fun _ _ => s) (gridTime 1 N i) (X ω) (stepSize 1 N)
            (S.gridW 1 N i.succ ω 0 - S.gridW 1 N i.castSucc ω 0) := by
        simp only [X, lqXMS, Fin.induction_succ]
      rw [hs]
      simp only [eulerStep, lqDrift, lqEta_two, lqXi_two hm hti, gridW_zero_apply]
      ring
    have hw : MemLp (fun ω => (S.motion.W 0).W (gridTime 1 N (i.succ : ℕ)) ω
        - (S.motion.W 0).W (gridTime 1 N (i.castSucc : ℕ)) ω) 2 P :=
      (memLp_W S _).sub (memLp_W S _)
    rw [e]
    refine ⟨((hmem.const_mul _).sub (memLp_const _)).add (hw.const_mul s), ?_⟩
    have h1 : Integrable (fun ω => (1 - 2 * stepSize 1 N) * X ω
        - stepSize 1 N * (lqQ (gridTime 1 N i) - 2 * lqP (gridTime 1 N i))) P :=
      ((hmem.integrable one_le_two).const_mul _).sub (integrable_const _)
    have h2 : Integrable (fun ω => s * ((S.motion.W 0).W (gridTime 1 N (i.succ : ℕ)) ω
        - (S.motion.W 0).W (gridTime 1 N (i.castSucc : ℕ)) ω)) P :=
      (hw.integrable one_le_two).const_mul s
    have h3 : Integrable (fun ω => (1 - 2 * stepSize 1 N) * X ω) P :=
      (hmem.integrable one_le_two).const_mul _
    have h4 : Integrable (fun ω => (S.motion.W 0).W (gridTime 1 N (i.succ : ℕ)) ω) P :=
      (memLp_W S _).integrable one_le_two
    have h5 : Integrable (fun ω => (S.motion.W 0).W (gridTime 1 N (i.castSucc : ℕ)) ω) P :=
      (memLp_W S _).integrable one_le_two
    rw [integral_add h1 h2, integral_sub h3 (integrable_const _), integral_const_mul,
      integral_const, integral_const_mul s, integral_sub h4 h5,
      integral_W S (gridTime_one_nonneg _ _),
      integral_W S (gridTime_one_nonneg _ _), hint]
    simp only [probReal_univ, one_smul, sub_zero, mul_zero, add_zero,
      Fin.val_succ, lqPE, Fin.val_castSucc]
    ring

/-! ### The two sides of (5.5) for the family `ŷ ≡ -M`, `ẑ ≡ 0` -/

lemma gridW_zero_ae (T : ℝ) (N : ℕ) :
    (fun ω => S.gridW T N 0 ω 0) =ᵐ[P] fun _ => 0 := by
  filter_upwards [(S.motion.W 0).initial_zero] with ω hω
  rw [gridW_zero_apply]
  simpa [gridTime] using hω

/-- `𝔼|U_t - σ(w_i - w_0)|² ≤ 4κ` at a grid time `t = t_i`. -/
lemma meanSq_lqU_sub_gridW_le {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    meanSq P (fun ω => lqU S (7 / 10) (gridTime 1 N i) ω
      - 7 / 10 * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) ≤ 4 * lqKappa S := by
  refine le_trans (le_of_eq ?_) (lintegral_lqU_sub_le S (s := 7 / 10) (by norm_num) (by norm_num)
    (gridTime_mem_Icc hN i))
  refine lintegral_congr_ae ?_
  filter_upwards [gridW_zero_ae S 1 N, contW_ae_eq S (gridTime 1 N i)] with ω h0 hc
  rw [h0, gridW_zero_apply, ← hc, sub_zero]

lemma memLp_lqU_sub_gridW {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    MemLp (fun ω => lqU S (7 / 10) (gridTime 1 N i) ω
      - 7 / 10 * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) 2 P :=
  (memLp_lqU S (s := 7 / 10) (by norm_num) (by norm_num) (gridTime_mem_Icc hN i)).sub
    (((memLp_W S _).sub (memLp_W S _)).const_mul _)

lemma integral_lqU_sub_gridW {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    ∫ ω, (lqU S (7 / 10) (gridTime 1 N i) ω
      - 7 / 10 * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) ∂P = 0 := by
  have h1 := (memLp_lqU S (P := P) (s := 7 / 10) (by norm_num) (by norm_num)
    (gridTime_mem_Icc hN i)).integrable one_le_two
  have h2 : Integrable (fun ω => S.gridW 1 N i ω 0) P := (memLp_W S _).integrable one_le_two
  have h3 : Integrable (fun ω => S.gridW 1 N 0 ω 0) P := (memLp_W S _).integrable one_le_two
  have h4 : Integrable (fun ω => 7 / 10 * (S.gridW 1 N i ω 0 - S.gridW 1 N 0 ω 0)) P :=
    (h2.sub h3).const_mul _
  rw [integral_sub h1 h4, integral_lqU S _ (gridTime_mem_Icc hN i),
    integral_const_mul, integral_sub h2 h3]
  simp only [gridW_zero_apply]
  rw [integral_W S (gridTime_one_nonneg _ _), integral_W S (gridTime_one_nonneg _ _)]
  ring

/-- The constant of the bound of the error terms at the grid times before `t_N`. -/
def lqBc : ℝ≥0∞ := 8 * lqKappa S + 2 * (2 * (16 + 4 * (2 * (4 * lqKappa S + 1))))

lemma lqBc_lt_top : lqBc S < ∞ := by
  have := lqKappa_lt_top S
  unfold lqBc
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) this, ENNReal.mul_lt_top
    (by norm_num) (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨by norm_num,
    ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) this, by norm_num⟩))⟩))⟩

/-- At a grid time `t_i`, `i < N`: the error of `X̂_i = 1 + M t_i + σ(w_i - w_0)`, `Ŷ_i = -M`. -/
lemma errAt_castSucc_le {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M) {yh : Fin N → ℝ → ℝ}
    (hy : ∀ i x, yh i x = -M) (j : Fin N) :
    meanSq P (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (hybridX 1 (7 / 10) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) j.castSucc ω))
      + meanSq P (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (hybridY 1 (7 / 10) 1 2 1 N yh (fun i ω => S.gridW 1 N i ω 0) j.castSucc ω))
      ≤ 4 * ENNReal.ofReal ((M + 4) ^ 2) + lqBc S := by
  obtain rfl : yh = fun _ _ => -M := funext fun i => funext fun x => hy i x
  set t := gridTime 1 N (Fin.castSucc j : Fin (N + 1)) with ht_def
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := gridTime_mem_Icc hN _
  have eX : (fun ω => lqX S (7 / 10) t ω
      - oneVec (hybridX 1 (7 / 10) 1 1 N (fun _ _ => -M) (fun i ω => S.gridW 1 N i ω 0)
        j.castSucc ω)) = fun ω => oneVec ((lqP t - 1 - M * t) + (lqU S (7 / 10) t ω
          - 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0))) := by
    funext ω
    rw [hybridX_const, lqX, ← oneVec_sub]
    congr 1
    ring
  have eY : (fun ω => lqY S (7 / 10) t ω
      - oneVec (hybridY 1 (7 / 10) 1 2 1 N (fun _ _ => -M) (fun i ω => S.gridW 1 N i ω 0)
        j.castSucc ω)) = fun ω => oneVec ((lqQ t + M) + 2 * lqU S (7 / 10) t ω) := by
    funext ω
    simp only [hybridY, Fin.lastCases_castSucc, lqY, ← oneVec_sub]
    congr 1
    ring
  rw [eX, eY, meanSq_oneVec, meanSq_oneVec]
  have hX := meanSq_add_le (P := P) (lqP t - 1 - M * t) (fun ω => lqU S (7 / 10) t ω
    - 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0))
  have hY := meanSq_add_le (P := P) (lqQ t + M) (fun ω => 2 * lqU S (7 / 10) t ω)
  have hU := meanSq_lqU_sub_gridW_le S hN j.castSucc
  have hU2 : meanSq P (fun ω => 2 * lqU S (7 / 10) t ω)
      ≤ 2 * (16 + 4 * (2 * (4 * lqKappa S + 1))) := by
    have h := lintegral_affine_lqU_le S (P := P) (s := 7 / 10) (by norm_num) (by norm_num) ht
      (a := 0) (b := 2) (by norm_num) (by norm_num)
    simpa [meanSq] using h
  have hp := lqP_nonneg t
  have hp3 := lqP_le ht.2 ht.1
  have hq := abs_lqQ_le ht.2 ht.1
  have ha1 : ENNReal.ofReal ((lqP t - 1 - M * t) ^ 2) ≤ ENNReal.ofReal ((M + 4) ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : M * t ≤ M := mul_le_of_le_one_right hM ht.2
    have : 0 ≤ M * t := mul_nonneg hM ht.1
    nlinarith
  have ha2 : ENNReal.ofReal ((lqQ t + M) ^ 2) ≤ ENNReal.ofReal ((M + 4) ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le] at hq
    nlinarith
  calc _ ≤ 2 * (ENNReal.ofReal ((lqP t - 1 - M * t) ^ 2) + meanSq P (fun ω => lqU S (7 / 10) t ω
          - 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0)))
        + 2 * (ENNReal.ofReal ((lqQ t + M) ^ 2) + meanSq P (fun ω => 2 * lqU S (7 / 10) t ω)) :=
        add_le_add hX hY
    _ ≤ 2 * (ENNReal.ofReal ((M + 4) ^ 2) + 4 * lqKappa S)
        + 2 * (ENNReal.ofReal ((M + 4) ^ 2) + 2 * (16 + 4 * (2 * (4 * lqKappa S + 1)))) := by
        gcongr
    _ = 4 * ENNReal.ofReal ((M + 4) ^ 2) + lqBc S := by unfold lqBc; ring

/-- At `t_N = 1`: the error of `X̂_N`, `Ŷ_N = 2X̂_N` is at most `5((p_1 - 1 - M)² + 4κ)`. -/
lemma errAt_last_le {N : ℕ} (hN : 1 ≤ N) {M : ℝ} {yh : Fin N → ℝ → ℝ}
    (hy : ∀ i x, yh i x = -M) :
    meanSq P (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.last N)) ω
        - oneVec (hybridX 1 (7 / 10) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω))
      + meanSq P (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.last N)) ω
        - oneVec (hybridY 1 (7 / 10) 1 2 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω))
      ≤ 5 * (ENNReal.ofReal ((lqP 1 - 1 - M) ^ 2) + 4 * lqKappa S) := by
  obtain rfl : yh = fun _ _ => -M := funext fun i => funext fun x => hy i x
  have h1 : gridTime 1 N (Fin.last N : ℕ) = 1 := by
    rw [Fin.val_last]; exact gridTime_one_self hN
  set G : Ω → ℝ := fun ω => lqU S (7 / 10) (gridTime 1 N (Fin.last N)) ω
    - 7 / 10 * (S.gridW 1 N (Fin.last N) ω 0 - S.gridW 1 N 0 ω 0) with hG
  have eX : (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.last N)) ω
      - oneVec (hybridX 1 (7 / 10) 1 1 N (fun _ _ => -M) (fun i ω => S.gridW 1 N i ω 0)
        (Fin.last N) ω)) = fun ω => oneVec ((lqP 1 - 1 - M) + G ω) := by
    funext ω
    rw [hybridX_const, lqX, ← oneVec_sub, hG]
    simp only [h1]
    congr 1
    ring
  have eY : (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.last N)) ω
      - oneVec (hybridY 1 (7 / 10) 1 2 1 N (fun _ _ => -M) (fun i ω => S.gridW 1 N i ω 0)
        (Fin.last N) ω)) = fun ω => oneVec (2 * ((lqP 1 - 1 - M) + G ω)) := by
    funext ω
    simp only [hybridY, Fin.lastCases_last, lqY, ← oneVec_sub]
    rw [hybridX_const, hG]
    simp only [h1, lqQ_one]
    congr 1
    ring
  rw [eX, eY, meanSq_oneVec, meanSq_oneVec, meanSq_two_mul,
    meanSq_add_centered _ (memLp_lqU_sub_gridW S hN _) (integral_lqU_sub_gridW S hN _)]
  have hU := meanSq_lqU_sub_gridW_le S hN (Fin.last N)
  calc _ = 5 * (ENNReal.ofReal ((lqP 1 - 1 - M) ^ 2) + meanSq P G) := by ring
    _ ≤ _ := by gcongr

/-- At `t_N = 1`: the right side of (5.5) is at least `5 (P_N - 1 - M)²`, `P_N = 𝔼 X^MS_N`. -/
lemma rhsAt_last_ge {N : ℕ} (hN : 1 ≤ N) {M : ℝ} {yh : Fin N → ℝ → ℝ}
    (hy : ∀ i x, yh i x = -M) :
    5 * ENNReal.ofReal ((lqPE N N - 1 - M) ^ 2) ≤
      meanSq P (fun ω => lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
          (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω
          - hybridX 1 (7 / 10) 1 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω)
        + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N))
            * lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
              (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω
          + lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) (gridTime 1 N (Fin.last N))
          - hybridY 1 (7 / 10) 1 2 1 N yh (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω) := by
  obtain rfl : yh = fun _ _ => -M := funext fun i => funext fun x => hy i x
  have hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) r = lqQ r :=
    fun r hr => integral_lqY S (by norm_num) (by norm_num) hr
  have h1 : gridTime 1 N (Fin.last N : ℕ) = 1 := by
    rw [Fin.val_last]; exact gridTime_one_self hN
  obtain ⟨hmem, hint⟩ := lqXMS_mean S hN (7 / 10) hm (Fin.last N)
  rw [Fin.val_last] at hint
  set X := lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
    (fun i ω => S.gridW 1 N i ω 0) (Fin.last N)
  clear_value X
  set F : Ω → ℝ := fun ω => X ω - hybridX 1 (7 / 10) 1 1 N (fun _ _ => -M)
    (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω with hF
  clear_value F
  have e2 : (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N)) * X ω
      + lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) (gridTime 1 N (Fin.last N))
      - hybridY 1 (7 / 10) 1 2 1 N (fun _ _ => -M) (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω)
      = fun ω => 2 * F ω := by
    funext ω
    rw [lqEta_two, lqXi_two hm (gridTime_mem_Icc hN _)]
    simp only [h1, lqQ_one, hybridY, Fin.lastCases_last, hF]
    ring
  set w1 : Ω → ℝ := fun ω => S.gridW 1 N (Fin.last N) ω 0 with hw1_def
  set w0 : Ω → ℝ := fun ω => S.gridW 1 N 0 ω 0 with hw0_def
  have eF : F = fun ω => X ω - ((1 + M) + 7 / 10 * (w1 ω - w0 ω)) := by
    funext ω; simp only [hF]; rw [hybridX_const, h1, mul_one]
  have hw1 : MemLp w1 2 P := memLp_W S _
  have hw0 : MemLp w0 2 P := memLp_W S _
  have hi1 : ∫ ω, w1 ω ∂P = 0 := integral_W S (gridTime_one_nonneg _ _)
  have hi0 : ∫ ω, w0 ω ∂P = 0 := integral_W S (gridTime_one_nonneg _ _)
  clear_value w1 w0
  have hd : MemLp (fun ω => 7 / 10 * (w1 ω - w0 ω)) 2 P := (hw1.sub hw0).const_mul _
  have hc : MemLp (fun ω => (1 + M) + 7 / 10 * (w1 ω - w0 ω)) 2 P :=
    MemLp.add (memLp_const (1 + M)) hd
  have hFm : MemLp F 2 P := by
    rw [eF]
    exact hmem.sub hc
  have hFi : ∫ ω, F ω ∂P = lqPE N N - 1 - M := by
    have h2 : Integrable w1 P := hw1.integrable one_le_two
    have h3 : Integrable w0 P := hw0.integrable one_le_two
    have h4 : Integrable (fun ω => 7 / 10 * (w1 ω - w0 ω)) P := (h2.sub h3).const_mul _
    have h5 : Integrable (fun ω => (1 + M) + 7 / 10 * (w1 ω - w0 ω)) P :=
      (integrable_const _).add h4
    rw [eF, integral_sub (hmem.integrable one_le_two) h5, integral_add (integrable_const _) h4,
      integral_const_mul, integral_sub h2 h3, hint, hi1, hi0]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [e2, meanSq_two_mul]
  have hJ := ofReal_sq_integral_le hFm
  rw [hFi] at hJ
  calc 5 * ENNReal.ofReal ((lqPE N N - 1 - M) ^ 2) ≤ 5 * meanSq P F := by gcongr
    _ = meanSq P F + 4 * meanSq P F := by ring

/-- The control part of the left side of (5.5) for `ẑ ≡ 0`: `∑_{i<N} |σ η_{t_i}|² τ_N`. -/
lemma zsum_eq {N : ℕ} (hN : 1 ≤ N) (yh zh : Fin N → ℝ → ℝ) (hz : ∀ i x, zh i x = 0) :
    ∑ i : Fin N, meanSq P (fun ω => oneMat (7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i))
        - oneMat (hybridZ 1 (7 / 10) 1 1 N yh zh (fun i ω => S.gridW 1 N i ω 0) i ω))
        * ENNReal.ofReal (stepSize 1 N)
      = ‖oneMat (7 / 10 * 2)‖ₑ ^ 2 := by
  have e : ∀ i : Fin N, meanSq P (fun ω => oneMat (7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i))
      - oneMat (hybridZ 1 (7 / 10) 1 1 N yh zh (fun i ω => S.gridW 1 N i ω 0) i ω))
      = ‖oneMat (7 / 10 * 2)‖ₑ ^ 2 := fun i => by
    simp only [hybridZ, hz, lqEta_two, meanSq, oneMat, zero_smul, sub_zero, lintegral_const,
      measure_univ, mul_one]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : (N : ℝ≥0∞) * ENNReal.ofReal (stepSize 1 N) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), stepSize]
    field_simp
    simp
  calc (N : ℝ≥0∞) * (‖oneMat (7 / 10 * 2)‖ₑ ^ 2 * ENNReal.ofReal (stepSize 1 N))
      = ‖oneMat (7 / 10 * 2)‖ₑ ^ 2 * ((N : ℝ≥0∞) * ENNReal.ofReal (stepSize 1 N)) := by ring
    _ = _ := by rw [h1, mul_one]

/-! ### The counterexample -/

omit [MeasurableSpace Ω] in
lemma not_rhs_le_of_bounds {n : ℕ} {L R : Fin (n + 1) → ℝ≥0∞} {ZL ZR X : ℝ≥0∞}
    (h : (⨆ i, R i) + ZR ≤ ((⨆ i, L i) + ZL) + X) {j : Fin (n + 1)} {Rr δ : ℝ}
    (hL : ∀ i, L i + ENNReal.ofReal δ ≤ ENNReal.ofReal Rr) (hR : ENNReal.ofReal Rr ≤ R j)
    (hX : ZL + X ≤ ENNReal.ofReal (δ - 1)) (hδ : 1 ≤ δ) : False := by
  have hsup : (⨆ i, L i) + ENNReal.ofReal δ ≤ ENNReal.ofReal Rr := by
    rw [ENNReal.iSup_add]; exact iSup_le hL
  have hfin : (⨆ i, L i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hsup)
  have key : (⨆ i, L i) + ENNReal.ofReal δ ≤ (⨆ i, L i) + ENNReal.ofReal (δ - 1) :=
    calc (⨆ i, L i) + ENNReal.ofReal δ ≤ ENNReal.ofReal Rr := hsup
      _ ≤ R j := hR
      _ ≤ ⨆ i, R i := le_iSup R j
      _ ≤ (⨆ i, R i) + ZR := le_self_add
      _ ≤ ((⨆ i, L i) + ZL) + X := h
      _ = (⨆ i, L i) + (ZL + X) := add_assoc _ _ _
      _ ≤ (⨆ i, L i) + ENNReal.ofReal (δ - 1) := add_le_add le_rfl hX
  have h2 := (ENNReal.add_le_add_iff_left hfin).1 key
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
  linarith

lemma ofReal_five_mul_add {a k d : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hd : 0 ≤ d) :
    5 * (ENNReal.ofReal a + 4 * ENNReal.ofReal k) + ENNReal.ofReal d
      = ENNReal.ofReal (5 * (a + 4 * k) + d) := by
  rw [ENNReal.ofReal_add (by positivity) hd, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma ofReal_four_mul_add {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    4 * ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal d
      = ENNReal.ofReal (4 * a + b + d) := by
  rw [ENNReal.ofReal_add (by positivity) hd, ENNReal.ofReal_add (by positivity) hb,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- For every constant `C` there is an `N` at which the right side of (5.5) exceeds the left
side plus `C/N²`, for the solution `lqSolution_solves` and the family `ŷ ≡ -N⁴`, `ẑ ≡ 0`. -/
theorem lq_true_error_counterexample (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ¬ (
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
      let yh : Fin N → ℝ → ℝ := fun _ => weightField (indicatorBasis 0 0 3) fun _ => -(N : ℝ) ^ 4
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
      rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)) := by
  set κ := (lqKappa S).toReal with hκ_def
  set B := (lqBc S).toReal with hB_def
  set c := ‖oneMat (7 / 10 * 2 : ℝ)‖ₑ ^ 2 with hc_def
  have hc_top : c ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  set δ := c.toReal + max C 0 + 1 with hδ_def
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hδ1 : 1 ≤ δ := by
    have := le_max_right C 0; have : 0 ≤ c.toReal := ENNReal.toReal_nonneg; linarith
  have hA := lqA_pos
  set Q := 102 + B + δ + (20 * κ + δ) / (5 * lqA) with hQ_def
  have hQ0 : 0 ≤ (20 * κ + δ) / (5 * lqA) := by positivity
  refine ⟨⌈Q⌉₊ + 2, by omega, ?_⟩
  set N := ⌈Q⌉₊ + 2 with hN_def
  have hN : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNQ : Q ≤ (N : ℝ) := by
    have := Nat.le_ceil Q
    have : ((⌈Q⌉₊ + 2 : ℕ) : ℝ) = (⌈Q⌉₊ : ℝ) + 2 := by push_cast; ring
    rw [hN_def, this]; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X := (N : ℝ) ^ 2 with hX_def
  have hXN : (N : ℝ) ≤ X := by rw [hX_def]; nlinarith
  set M := (N : ℝ) ^ 4 with hM_def
  have hMX : M = X ^ 2 := by rw [hM_def, hX_def]; ring
  have hXM : X ≤ M := by rw [hMX]; nlinarith
  have hM0 : 0 ≤ M := by positivity
  intro h
  dsimp only [errGridAt] at h
  have hy : ∀ (i : Fin N) (x : ℝ), (fun (_ : Fin N) =>
      weightField (indicatorBasis 0 0 3) fun (_ : Fin 3) => -M) i x = -M :=
    fun i x => weightField_indicatorBasis_const _ x
  have hz : ∀ (i : Fin N) (x : ℝ), (fun (_ : Fin N) =>
      weightField (indicatorBasis 0 0 3) fun (_ : Fin 3) => (0 : ℝ)) i x = 0 :=
    fun i x => weightField_indicatorBasis_const _ x
  clear_value M X N Q δ c B κ
  -- the Euler lag `d = p_1 - P_N`
  obtain ⟨hd0, hd1⟩ := lqPE_error N hN2 N
  have hd := hd1 hN
  rw [gridTime_one_self hN] at hd0 hd
  have hP0 := lqP_nonneg 1
  have hP3 := lqP_le le_rfl zero_le_one
  have hτ : stepSize 1 N = 1 / N := rfl
  have hdX : lqA / (2 * X) ≤ lqP 1 - lqPE N N := by
    have e : lqA * stepSize 1 N ^ 2 / 2 = lqA / (2 * X) := by
      rw [hτ, hX_def]; field_simp
    linarith
  have hu : M - 2 ≤ M + 1 - lqP 1 := by linarith
  have hκe : lqKappa S = ENNReal.ofReal κ := by
    rw [hκ_def]; exact (ENNReal.ofReal_toReal (lqKappa_lt_top S).ne).symm
  have hBe : lqBc S = ENNReal.ofReal B := by
    rw [hB_def]; exact (ENNReal.ofReal_toReal (lqBc_lt_top S).ne).symm
  refine not_rhs_le_of_bounds h (j := Fin.last N) (Rr := 5 * (lqPE N N - 1 - M) ^ 2) (δ := δ)
    (fun i => ?_) ?_ ?_ hδ1 <;> clear h
  · induction i using Fin.lastCases with
    | last =>
      refine le_trans (add_le_add (errAt_last_le S hN hy) le_rfl) ?_
      rw [hκe, ofReal_five_mul_add (sq_nonneg _) hκ0 (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      -- `5((p_1 - 1 - M)² + 4κ) + δ ≤ 5(P_N - 1 - M)²`
      have hX1 : 1 ≤ X := le_trans hN1 hXN
      have hXQ : (20 * κ + δ) / (5 * lqA) ≤ X - 2 := by linarith
      have h5 : 20 * κ + δ ≤ 5 * lqA * (X - 2) := by
        rw [div_le_iff₀ (by positivity)] at hXQ; linarith
      have hud : 5 * lqA * (X - 2) ≤ 10 * ((M + 1 - lqP 1) * (lqP 1 - lqPE N N)) := by
        have h6 : (X ^ 2 - 2) * (lqA / (2 * X)) ≤ (M + 1 - lqP 1) * (lqP 1 - lqPE N N) := by
          rw [← hMX]
          exact mul_le_mul hu hdX (by positivity) (by nlinarith)
        have h7 : 5 * lqA * (X - 2) ≤ 10 * ((X ^ 2 - 2) * (lqA / (2 * X))) := by
          have e : 10 * ((X ^ 2 - 2) * (lqA / (2 * X))) = 5 * lqA * (X - 2 / X) := by
            field_simp
            ring
          rw [e]
          have : 2 / X ≤ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
          nlinarith
        linarith
      have e : 5 * (lqPE N N - 1 - M) ^ 2 - 5 * (lqP 1 - 1 - M) ^ 2
          = 10 * ((M + 1 - lqP 1) * (lqP 1 - lqPE N N)) + 5 * (lqP 1 - lqPE N N) ^ 2 := by ring
      linarith [sq_nonneg (lqP 1 - lqPE N N)]
    | cast j =>
      refine le_trans (add_le_add (errAt_castSucc_le S hN hM0 hy j) le_rfl) ?_
      rw [hBe, ofReal_four_mul_add (sq_nonneg _) hB0 (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      -- `4(M + 4)² + B + δ ≤ 5(M - 2)² ≤ 5(P_N - 1 - M)²`
      have hMQ : Q ≤ M := le_trans hNQ (le_trans hXN hXM)
      have h1 : (M - 2) ^ 2 ≤ (lqPE N N - 1 - M) ^ 2 := by
        have : M - 2 ≤ M + 1 - lqPE N N := by linarith
        have h0 : 0 ≤ M - 2 := by linarith
        rw [show (lqPE N N - 1 - M) ^ 2 = (M + 1 - lqPE N N) ^ 2 by ring]
        exact pow_le_pow_left₀ h0 this 2
      have hM100 : 100 ≤ M := by linarith
      have hBδ : B + δ ≤ M := by linarith
      have h2 : 44 ≤ M * (M - 53) := by
        have := mul_le_mul hM100 (show (47 : ℝ) ≤ M - 53 by linarith) (by norm_num) (by linarith)
        linarith
      have e : 5 * (M - 2) ^ 2 - 4 * (M + 4) ^ 2 = M * (M - 53) + M - 44 := by ring
      linarith
  · rw [ENNReal.ofReal_mul (by norm_num)]
    simpa using rhsAt_last_ge S hN hy
  · rw [zsum_eq S hN _ _ hz]
    have e : δ - 1 = c.toReal + max C 0 := by rw [hδ_def]; ring
    rw [e, ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_right _ _),
      ENNReal.ofReal_toReal hc_top]
    gcongr
    · exact hc_def.ge
    · rw [div_le_iff₀ (by linarith : (0 : ℝ) < X)]
      rcases le_total C 0 with hC | hC
      · rw [max_eq_right hC]; nlinarith
      · rw [max_eq_left hC]; nlinarith


/-- The rate `O(N^{-2})` of the true error (5.5) (lines 3478–3492) as printed is false: at
`x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, on a complete space with a
Brownian setting in dimension one, for the solution `(p + U, q + 2U, 2σ)` of (5.1) and the
numerical solutions with `K_N = 3` indicator functions on `[0, 0]` and weights `-N⁴` for `ŷ` and
`0` for `ẑ`, no constant `C` bounds the difference of the two sides by `C/N²`. -/
theorem lq_true_error : ¬ PaperSpec.lq_true_error := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC⟩ := h 1 1 1 (7 / 10) 4 3 2 one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S (lqX S (7 / 10)) (lqY S (7 / 10)) (lqZ (7 / 10))
    (lqSolution_solves S (by norm_num) (by norm_num)) (fun _ => 3) (fun _ => le_rfl) 0 0
    (fun N _ _ => -(N : ℝ) ^ 4) (fun _ _ _ => 0)
  obtain ⟨N, hN, hfail⟩ := lq_true_error_counterexample S C
  exact hfail (hC N hN).2

/-- A solution of (5.1) exists on a complete space with a Brownian setting in dimension one, at
`x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2`. -/
theorem lq_solution_exists :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ 0 ≤ cg ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨1, 1, 1, 7 / 10, 4, 3, 2, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, Ω, _, P, _, S, lqX S (7 / 10), lqY S (7 / 10), lqZ (7 / 10), hc,
    lqSolution_solves S (by norm_num) (by norm_num)⟩

/-- The hypotheses of `lq_decouple` hold together (`lq_solution_exists`). -/
theorem lq_decouple_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ 0 ≤ cg ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z :=
  lq_solution_exists

/-- The hypotheses of `lq_mean_Y` hold together (`lq_solution_exists`). -/
theorem lq_mean_Y_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ 0 ≤ cg ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z :=
  lq_solution_exists

/-- The hypotheses of `lq_Z` hold together (`lq_solution_exists`). -/
theorem lq_Z_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ 0 ≤ cg ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z :=
  lq_solution_exists

/-- The hypotheses of `lq_true_error` and `lq_true_error_relative` hold together: a solution of
(5.1) with `c_g ≥ 0` (`lq_solution_exists`) and the numbers `K_N = 3` of basis functions. -/
theorem lq_true_error_relative_hypotheses :
    (∃ K : ℕ → ℕ, ∀ N, 3 ≤ K N) ∧
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ 0 ≤ cg ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z :=
  ⟨⟨fun _ => 3, fun _ => le_rfl⟩, lq_solution_exists⟩

end MVFBSDE.Acceptance
