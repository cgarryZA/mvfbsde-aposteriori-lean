/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5
import MVFBSDEContinuous.Examples5.LQSolution

/-!
# The model problem of Section 5: a solution and the hybrid scheme with constant `ŷ`

At `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2` (so that `η ≡ 2`), the facts
about the solution `lqSolution_solves` of (5.1) and the hybrid scheme (5.3) with constant
decoupling functions that the refutation of the rate of (5.5) uses
(`lq_true_error_bounded_proper`), and the witnesses that the hypotheses of the statements of
Section 5 hold together.

* `hybridX_const`: the scheme `X̂` for `ŷ_i ≡ -M` in closed form.
* `meanSq_lqU_sub_gridW_le`, `zsum_eq`: the error terms at the grid times and the control part.
* `lq_solution_exists`: a solution of (5.1) on a complete space.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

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

/-! ### The error terms of (5.5) for `ẑ ≡ 0` -/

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
