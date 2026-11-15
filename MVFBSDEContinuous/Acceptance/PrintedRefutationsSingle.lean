/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Proposition41Printed
import MVFBSDEContinuous.Acceptance.LiteralCorrectionWitnesses

/-!
# The printed statements read literally with one driver, refuted on the Wiener space

Proposition 2.1 (both printings), Theorem 3.2, Remark 3.1 and the equivalence of the estimator
and the error, read literally with a single driving martingale on `[0, T]` that serves every
grid (`PaperSpec.*_single`). The driver is the Brownian motion `S.W` of the completed Wiener
space, a driver for every `π_N` (`BrownianSetting.isContinuousDriver_W`).

* Theorem 3.2, Remark 3.1 and the equivalence: the generator `levelGen S` of the Section 4
  refutations, with the zero solution of (2.1) and the triple `tripX` on the grids `π_{64^K}`,
  whose estimator is at most `1` and whose distance to the solution is unbounded.
* Proposition 2.1: the generator `detGen S` of the refutation of Proposition 4.1 in both systems,
  at `λ₀ = 1` with zero sources: from the initial value `(0, -1)` the solution `detTupleX` of
  (2.1) on `π_{64^{3J+2}}`, from the initial value `0` the deterministic Euler solution, which
  stays above every threshold. Their distance is unbounded, and the right side is `C`.

Corollary 2.2 read with one driver is not settled here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The Brownian motion is a driving martingale on `[0, T]` for every grid `π_N`. -/
theorem isContinuousDriver_W (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T) (N : ℕ) :
    Bridges.IsContinuousDriver P S.filtration T N S.W where
  adaptedL2 t _ := ⟨S.stronglyMeasurable_W t, S.memLp_W t⟩
  measurable := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_lambda _ fun k => (S.motion.W k).joint_measurable.comp measurable_swap)
  martingale :=
    { adapted := fun t _ => S.stronglyMeasurable_W t
      integrable := fun t _ => (S.memLp_W t).integrable one_le_two
      condExp := fun _ t hs hst _ =>
        condExp_euclidean_ae_eq ((S.memLp_W t).integrable one_le_two) fun k =>
          (S.isBrownianFiltration k).condExp_eq hs hst }
  condCov := (S.isDrivingMartingale_gridW hT N).condCov

end BrownianSetting

namespace Acceptance

open Bridges

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Theorem 3.2, Remark 3.1 and the equivalence -/

section Section3

variable (S : BrownianSetting P 1)

lemma levelGen_zero_solvesScheme (N : ℕ) :
    SolvesScheme P 1 N 0 (levelGen S) (S.gridW 1 N) 0 :=
  zero_solvesScheme_of_vanish 1 _ _ (levelGen_b_zero S) (levelGen_σ_zero S) (fun _ _ _ => rfl)
    (fun _ _ => rfl)

omit [IsProbabilityMeasure P] in
/-- A lower bound of the squared error against the zero tuple by the mean square of
`X̂_{N-1}`. -/
lemma meanSq_le_errorSq_zero (K : ℕ) (Xh : Fin (64 ^ K + 1) → Ω → Vec 2) :
    meanSq P (Xh (lastStep K).castSucc)
      ≤ errorSq P 1 (64 ^ K)
        (Tuple.ofTriple Xh (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))) 0 := by
  unfold errorSq
  refine le_trans ?_ (le_add_right (le_add_right (le_iSup_of_le (lastStep K).castSucc le_rfl)))
  refine le_trans (le_of_eq ?_) (le_add_right le_rfl)
  have e : ∀ ω, (Tuple.ofTriple Xh (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))).X
      (lastStep K).castSucc ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).X (lastStep K).castSucc ω
      = Xh (lastStep K).castSucc ω := fun ω => sub_zero _
  simp only [e]

/-- For every `C` and `N₀` there is a level `K` with `N₀ ≤ 64^K` on which the squared error of
`tripX` against the zero solution exceeds `C` times its estimator. -/
lemma tripX_error_exceeds (C : ℝ) (N₀ : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ N₀ ≤ 64 ^ K ∧
      ¬ errorSq P 1 (64 ^ K)
          (Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))) 0
        ≤ ENNReal.ofReal C * estimator P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K))
          (Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))) := by
  obtain ⟨K', hN, hbig⟩ := exists_level gaussAbs_pos (C / 17) N₀
  refine ⟨K' + 1, by omega, hN, fun hle => ?_⟩
  have h1 := (meanSq_tripX_ge S K').trans (meanSq_le_errorSq_zero (K' + 1) (tripX S (K' + 1)))
  have h2 := hle.trans (mul_le_mul' le_rfl (estimator_tripX_le S (K := K' + 1) (by omega)))
  rw [mul_one] at h2
  rw [show 17 * (C / 17) = C by ring] at hbig
  exact absurd (hbig.trans_le (h1.trans h2)) (lt_irrefl _)

end Section3

/-- Theorem 3.2 as printed, read literally with one driver, fails on the completed Wiener space
with its augmented filtration, for `levelGen S` and the Brownian driver: on a grid `π_{64^K}`
beyond every threshold, the step extensions of `tripX` and of the zero tuple are members of the
literal `𝒮_N`, the second a solution, the estimator of the first is at most `1` and the squared
error exceeds `C`. -/
theorem error_reliable_discrete_exp_single_admissible :
    ¬ PaperSpec.error_reliable_discrete_exp_single := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration 0
    (levelGen S) hgG 0 1 0 3 (levelGen_assumptionH1 S) S.W
    fun N _ => S.isContinuousDriver_W one_pos N
  obtain ⟨K, -, hN, hfail⟩ := tripX_error_exceeds S C N₀
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨ha, ea⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1 (tripX_inSN0 S K).1 rfl S.W
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (zero_inSN P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))) rfl S.W
  have key := hall (64 ^ K) hN1 hN _ _ _ _ ha _ _ _ _ h0
    (by rw [e0]; exact levelGen_zero_solvesScheme S _)
  rw [ea, e0] at key
  exact hfail key

/-- Remark 3.1 (Remark 3.3 of the journal version) as printed, read literally with one driver,
fails on the completed Wiener space: at `T = 1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 3`,
`G = (1 0)`, whatever `C`, the generator `levelGen S` and the Brownian driver break the bound
on the grids `π_{64^K}`. -/
theorem constant_dependence_single_admissible : ¬ PaperSpec.constant_dependence_single := by
  intro h
  obtain ⟨C, -, hall⟩ := h 1 one_pos 0 1 0 3 (specNorm hgG) 0
    (specNorm ((hgG * hgG.transpose)⁻¹ * hgG))
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, hN₀⟩ := hall 2 1 1 (by norm_num) one_pos one_pos hgG rfl
    (fun h => absurd h (by norm_num)) (fun _ => rfl) Ω P S.filtration 0 (levelGen S)
    (levelGen_assumptionH1 S) S.W fun N _ => S.isContinuousDriver_W one_pos N
  obtain ⟨K, -, hN, hfail⟩ := tripX_error_exceeds S C N₀
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨ha, ea⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1 (tripX_inSN0 S K).1 rfl S.W
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (zero_inSN P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))) rfl S.W
  have key := hN₀ (64 ^ K) hN1 hN _ _ _ _ ha _ _ _ _ h0
    (by rw [e0]; exact levelGen_zero_solvesScheme S _)
  rw [ea, e0] at key
  exact hfail key

/-- The equivalence of the estimator and the error, as printed, read literally with one driver,
fails on the completed Wiener space: its upper bound fails as in
`error_reliable_discrete_exp_single_admissible`. -/
theorem estimator_equivalent_to_error_single_admissible :
    ¬ PaperSpec.estimator_equivalent_to_error_single := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration 0
    (levelGen S) hgG 0 1 0 3 (levelGen_assumptionH1 S) S.W
    fun N _ => S.isContinuousDriver_W one_pos N
  obtain ⟨K, -, hN, hfail⟩ := tripX_error_exceeds S C N₀
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨ha, ea⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1 (tripX_inSN0 S K).1 rfl S.W
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (zero_inSN P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))) rfl S.W
  have key := (hall (64 ^ K) hN1 hN _ _ _ _ ha _ _ _ _ h0
    (by rw [e0]; exact levelGen_zero_solvesScheme S _)).2
  rw [ea, e0] at key
  exact hfail key

/-! ### Proposition 2.1 -/

section Proposition21

variable (S : BrownianSetting P 1)

/-- The Euler sums `τ ∑_{l<i} detDrive(t_l)` on the grid of level `K`. -/
def detEuler (K i : ℕ) : ℝ := (∑ l ∈ Finset.range i, detDrive (l / lvlN K)) / lvlN K

lemma detEuler_nonneg (K i : ℕ) : 0 ≤ detEuler K i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => detDrive_nonneg _) (lvlN_pos K).le

lemma detEuler_succ (K i : ℕ) :
    detEuler K (i + 1) = detEuler K i + detDrive (i / lvlN K) / lvlN K := by
  unfold detEuler; rw [Finset.sum_range_succ, add_div]

/-- The forward component `(0, τ ∑_{l<i} detDrive(t_l))` of the solution of (2.1) from `0`. -/
def detEulerX (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 2 := fun i _ => detEuler K i • e2

/-- On every grid `π_{64^K}` the deterministic tuple `((0, E_i), 0, 0, 0)` is a solution of the
scheme (2.1) for `detGen S` from the initial value `0`: it stays above every threshold, so the
diffusion term vanishes. -/
theorem detEuler_isSolution (K : ℕ) :
    IsSolution P S.filtration 1 (64 ^ K) 0 (detGen S) (S.gridW 1 (64 ^ K))
      (Tuple.ofTriple (detEulerX (Ω := Ω) K) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))) := by
  have hc : ∀ {k : ℕ} {E : Type} [NormedAddCommGroup E] (U : Fin k → E),
      GridAdaptedL2 P S.filtration 1 (64 ^ K) (fun i (_ : Ω) => U i) :=
    fun U i => ⟨stronglyMeasurable_const, memLp_const (U i)⟩
  have h0 := MVFBSDE.zero_inSN (n := 2) (m := 1) (d := 1) P S.filtration 1 (64 ^ K)
    (S.gridW 1 (64 ^ K))
  refine ⟨⟨hc (fun i => detEuler K i • e2), hc (fun _ => 0), hc (fun _ => 0), h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩, ?_⟩
  refine
    { forward := fun i => ae_of_all _ fun ω => ?_
      backward := fun i => ae_of_all _ fun ω => ?_
      initial := ae_of_all _ fun ω => ?_
      terminal := ae_of_all _ fun ω => rfl }
  · have hΘ : (Tuple.ofTriple (detEulerX (Ω := Ω) K) (fun _ _ => 0)
        (fun _ _ => (0 : Mat 1 1))).Θ i ω = Triple.mk (detEuler K i • e2) 0 0 := rfl
    have hx1 : (detEuler K i • e2) 1 = detEuler K i := by simp [e2_one]
    have hinc : increment (Tuple.ofTriple (detEulerX (Ω := Ω) K) (fun _ _ => 0)
        (fun _ _ => (0 : Mat 1 1))).X i ω = (detEuler K (i + 1) - detEuler K i) • e2 := by
      rw [increment_apply, sub_smul]
      rfl
    have hτ : stepSize 1 (64 ^ K) = 1 / lvlN K := by unfold stepSize; rw [lvlN_cast]
    rw [hΘ, detGen_b_y0, detGen_σ_y0, mulVec_smul_hgE, increment_gridW_lvl, hinc, hx1,
      gate_eq_zero ((detThrAt_nonpos _).trans (detEuler_nonneg K i)), gridTime_lvl, hτ,
      smul_smul, ← add_smul]
    congr 1
    rw [detEuler_succ]
    ring
  · simp [gatedGrowth, Tuple.ofTriple, increment]
  · simp [Tuple.ofTriple, detEulerX, detEuler]

/-- On the grid of level `3J + 2` the Euler sums end at `detSum (J + 2)`. -/
lemma detEuler_last (J : ℕ) : detEuler (3 * J + 2) (64 ^ (3 * J + 2)) = detSum (J + 2) := by
  have hN := lvlN_pos (3 * J + 2)
  have hn : lvlN (3 * J + 2) * (lvlLo (J + 2) - 1 / 2) ≤ ((64 ^ (3 * J + 2) : ℕ) : ℝ) := by
    rw [lvlN_cast]
    have := lvlLo_lt_one (J + 2)
    nlinarith
  unfold detEuler
  rw [sum_detDrive_grid J _ hn, mul_div_cancel_left₀ _ hN.ne']

/-- On the grid of level `3J + 2`, the mean square of the difference at the terminal time of the
forward components of the two solutions, from `(0, -1)` and from `0`, is at least
`(2^{3J} 4^{-(J+2)} / 4 · 𝔼|G|)²`. -/
lemma meanSq_detTuple_sub_euler_ge (J : ℕ) :
    (ENNReal.ofReal (2 ^ (3 * J + 1) / 2) * ENNReal.ofReal (detEta J) * gaussAbs) ^ 2
      ≤ meanSq P (fun ω => detTupleX S (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω
          - detEulerX (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω) := by
  have e : 3 * J + 1 + 1 = 3 * J + 2 := rfl
  have hN : j0 (3 * J + 2) ≤ 64 ^ (3 * J + 2) := Nat.sub_le _ _
  have hdiff : ∀ ω, detEta J * ∑ i ∈ Finset.range (8 * 32 ^ (3 * J + 1)),
      lvlAmp (3 * J + 2) * |dB S (3 * J + 2) (j0 (3 * J + 2) + 2 * i + 1) ω|
      ≤ detSum (J + 2) - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω := fun ω => by
    have h1 := window_sum_le_detW S (3 * J + 1) ω
    rw [e] at h1
    have h2 := detPx_window S J ω (64 ^ (3 * J + 2)) hN
    have h4 := mul_le_mul_of_nonneg_left h1 (detEta_pos J).le
    linarith
  have hnn : ∀ ω, 0 ≤ detSum (J + 2) - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω := fun ω =>
    le_trans (mul_nonneg (detEta_pos J).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (lvlAmp_pos _).le (abs_nonneg _))) (hdiff ω)
  have hpt : ∀ ω, ∑ i ∈ Finset.range (8 * 32 ^ (3 * J + 1)), ENNReal.ofReal (detEta J)
      * ENNReal.ofReal (lvlAmp (3 * J + 2) * |dB S (3 * J + 2) (j0 (3 * J + 2) + 2 * i + 1) ω|)
      ≤ ENNReal.ofReal (detSum (J + 2) - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω) := fun ω => by
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (lvlAmp_pos _).le (abs_nonneg _), ← ENNReal.ofReal_mul (detEta_pos J).le]
    exact ENNReal.ofReal_le_ofReal (hdiff ω)
  have hw := lintegral_window S (3 * J + 1) (F := fun _ => ENNReal.ofReal (detEta J))
    measurable_const
  rw [e] at hw
  have h1 := hw.symm.trans_le (lintegral_mono hpt)
  rw [lintegral_const, measure_univ, mul_one] at h1
  have hmeas : Measurable fun ω =>
      ENNReal.ofReal (detSum (J + 2) - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub
      ((measurable_detPx S _ _).mono (S.filtration.le _) le_rfl))
  have h2 := lintegral_sq_le P hmeas.aemeasurable
  rw [measure_univ, one_mul] at h2
  refine (pow_le_pow_left₀ bot_le h1 2).trans (h2.trans (le_of_eq ?_))
  unfold meanSq
  refine lintegral_congr fun ω => ?_
  have ex : detTupleX S (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω
      - detEulerX (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω
      = (detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω - detSum (J + 2)) • e2 := by
    simp only [detTupleX, detEulerX, Fin.val_last]
    rw [detEuler_last, sub_smul]
  change _ = ‖detTupleX S (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω
    - detEulerX (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω‖ₑ ^ 2
  rw [ex, enorm_smul_e2, abs_sub_comm, abs_of_nonneg (hnn ω)]

omit [IsProbabilityMeasure P] in
lemma meanSq_last_le_errorSq {N : ℕ} (u v : Tuple Ω 2 1 1 N) :
    meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω) ≤ errorSq P 1 N u v := by
  unfold errorSq
  exact le_add_right (le_add_right (le_iSup_of_le (Fin.last N) (le_add_right le_rfl)))

/-- For every `C` and `N₀` there is `J` with `N₀ ≤ 64^{3J+2}` such that the squared error of the
two solutions of (2.1) for `detGen S`, from `(0, -1)` and from `0`, exceeds `C`. -/
lemma detTuple_error_exceeds (C : ℝ) (N₀ : ℕ) :
    ∃ J : ℕ, N₀ ≤ 64 ^ (3 * J + 2) ∧ ENNReal.ofReal C
      < errorSq P 1 (64 ^ (3 * J + 2))
        (Tuple.ofTriple (detTupleX S (3 * J + 2)) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1)))
        (Tuple.ofTriple (detEulerX (3 * J + 2)) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))) := by
  obtain ⟨J, hN, hbig⟩ := exists_detLevel (C / 145) N₀
  rw [show 145 * (C / 145) = C by ring] at hbig
  refine ⟨J, hN, hbig.trans_le (le_trans (meanSq_detTuple_sub_euler_ge S J) ?_)⟩
  exact meanSq_last_le_errorSq (N := 64 ^ (3 * J + 2))
    (Tuple.ofTriple (detTupleX S (3 * J + 2)) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1)))
    (Tuple.ofTriple (detEulerX (3 * J + 2)) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1)))

lemma meanSq_detX0_sub_zero :
    meanSq P (fun ω : Ω => (fun _ : Ω => detX0) ω - (0 : Ω → Vec 2) ω) = 1 := by
  have e : (fun ω : Ω => (fun _ : Ω => detX0) ω - (0 : Ω → Vec 2) ω)
      = fun _ => (-1 : ℝ) • e2 := by
    funext ω
    simp only [Pi.zero_apply, sub_zero, detX0]
    rfl
  rw [e, meanSq_fun_const, enorm_smul_e2]
  norm_num

end Proposition21

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version), with the drift term of
its proof, as printed, read literally with one driver, fails on the completed Wiener space: at
`λ₀ = 1`, with `detGen S` in both systems, zero sources and the Brownian driver, the step
extensions of `detTupleX` (initial value `(0, -1)`) and of the Euler solution (initial value
`0`) are literal solutions on `π_{64^{3J+2}}` whose squared error exceeds `C`, while the right
side is `C`. -/
theorem stab_exp_single_admissible : ¬ PaperSpec.stab_exp_single := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := detGen_assumptionH1 S
  obtain ⟨N₀, -, C, -, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω _ P
    inferInstance S.filtration (detGen S) hgG 0 1 0 3 H.measurable H.monotone H.lipschitz
    H.integrable.coeff S.W fun N _ => S.isContinuousDriver_W one_pos N
  obtain ⟨J, hN, hbig⟩ := detTuple_error_exceeds S C N₀
  have hN1 : 1 ≤ 64 ^ (3 * J + 2) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hA, eA⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1 (detTuple_isSolution S J).1
    rfl S.W
  obtain ⟨hB, eB⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (detEuler_isSolution S (3 * J + 2)).1 rfl S.W
  have key := hall (64 ^ (3 * J + 2)) hN1 hN 1 ⟨zero_le_one, le_rfl⟩ _ _ _ _ 0
    (fun _ => detX0) hA (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (by rw [eA]; exact solvesLambda_one_of_solvesScheme hgG 1 0 (detTuple_isSolution S J).2)
    _ _ _ _ (detGen S) 0 0 hB H.measurable H.integrable.coeff
    (Sources.zero_admissible _ _ _ _) memL2At_zero
    (by rw [eB]
        exact solvesLambda_one_of_solvesScheme hgG 1 0 (detEuler_isSolution S (3 * J + 2)).2)
    _ _ eA eB
  refine absurd (hbig.trans_le (key.trans (le_of_eq ?_))) (lt_irrefl _)
  rw [meanSq_detX0_sub_zero]
  simp [meanSq]

/-- Proposition 2.4 of the journal version (Proposition 2.1 of arXiv v3), with the journal's
drift term, read literally with one driver, fails on the completed Wiener space by the instance
of `stab_exp_single_admissible`, at which the drift terms of both printings vanish. -/
theorem stab_exp_journal_single_admissible : ¬ PaperSpec.stab_exp_journal_single := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := detGen_assumptionH1 S
  obtain ⟨N₀, -, C, -, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω _ P
    inferInstance S.filtration (detGen S) hgG 0 1 0 3 H.measurable H.monotone H.lipschitz
    H.integrable.coeff S.W fun N _ => S.isContinuousDriver_W one_pos N
  obtain ⟨J, hN, hbig⟩ := detTuple_error_exceeds S C N₀
  have hN1 : 1 ≤ 64 ^ (3 * J + 2) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hA, eA⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1 (detTuple_isSolution S J).1
    rfl S.W
  obtain ⟨hB, eB⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (detEuler_isSolution S (3 * J + 2)).1 rfl S.W
  have key := hall (64 ^ (3 * J + 2)) hN1 hN 1 ⟨zero_le_one, le_rfl⟩ _ _ _ _ 0
    (fun _ => detX0) hA (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (by rw [eA]; exact solvesLambda_one_of_solvesScheme hgG 1 0 (detTuple_isSolution S J).2)
    _ _ _ _ (detGen S) 0 0 hB H.measurable H.integrable.coeff
    (Sources.zero_admissible _ _ _ _) memL2At_zero
    (by rw [eB]
        exact solvesLambda_one_of_solvesScheme hgG 1 0 (detEuler_isSolution S (3 * J + 2)).2)
    _ _ eA eB
  refine absurd (hbig.trans_le (key.trans (le_of_eq ?_))) (lt_irrefl _)
  rw [meanSq_detX0_sub_zero]
  simp [meanSq]

/-! ### Witnesses -/

section Witnesses

/-- The tuple `(tripX, 0, 0, 0)` on `π_{64^K}`. -/
abbrev tripTuple {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : BrownianSetting P 1) (K : ℕ) : Tuple Ω 2 1 1 (64 ^ K) :=
  Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))

/-- The solution `(detTupleX, 0, 0, 0)` of (2.1) on `π_{64^{3J+2}}` from `(0, -1)`. -/
abbrev detTuple {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : BrownianSetting P 1) (J : ℕ) : Tuple Ω 2 1 1 (64 ^ (3 * J + 2)) :=
  Tuple.ofTriple (detTupleX S (3 * J + 2)) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))

/-- The deterministic solution `(detEulerX, 0, 0, 0)` of (2.1) on `π_{64^K}` from `0`. -/
abbrev eulerTuple {Ω : Type} (K : ℕ) : Tuple Ω 2 1 1 (64 ^ K) :=
  Tuple.ofTriple (detEulerX K) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))

/-- The hypotheses of Theorem 3.2 read literally with one driver,
`error_reliable_discrete_exp_single`, hold together on the completed Wiener space:
`levelGen S` satisfies (H.1) with the initial value `0`; the Brownian motion is a driver on
`[0, 1]` for every grid; and on every grid `π_{64^K}`, so beyond every threshold, the step
extensions of `tripX` and of the zero tuple are members of the literal `𝒮_N`, the second solving
(2.1). The same instance serves Remark 3.1 and the equivalence of the estimator and the error
read with one driver. -/
theorem error_reliable_discrete_exp_single_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ K : ℕ,
        LiteralInSN P S.filtration 1 (64 ^ K) S.W
          (stepExtension 1 (64 ^ K) (tripTuple S K).X)
          (stepExtension 1 (64 ^ K) (tripTuple S K).Y)
          (stepExtension 1 (64 ^ K) (Fin.snoc (tripTuple S K).Z 0))
          (stepExtension 1 (64 ^ K) (tripTuple S K).M) ∧
        LiteralInSN P S.filtration 1 (64 ^ K) S.W
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).X)
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).Y)
          (stepExtension 1 (64 ^ K) (Fin.snoc ((0 : Tuple Ω 2 1 1 (64 ^ K))).Z 0))
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).M) ∧
        SolvesScheme P 1 (64 ^ K) 0 (levelGen S) (gridValues 1 (64 ^ K) S.W)
          (literalTuple 1 (64 ^ K) (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).X)
            (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).Y)
            (stepExtension 1 (64 ^ K) (Fin.snoc ((0 : Tuple Ω 2 1 1 (64 ^ K))).Z 0))
            (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).M)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  refine ⟨Ω, _, P, inferInstance, S, levelGen_assumptionH1 S,
    fun N _ => S.isContinuousDriver_W one_pos N, fun K => ?_⟩
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨ha, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1 (tripX_inSN0 S K).1 rfl S.W
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (zero_inSN P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))) rfl S.W
  refine ⟨ha, h0, ?_⟩
  rw [e0]
  exact levelGen_zero_solvesScheme S _

/-- The hypotheses of Remark 3.1 read literally with one driver, `constant_dependence_single`,
hold together at the instance of `error_reliable_discrete_exp_single_hypotheses`, with `κ` and
`κ₂` the spectral norms of `G = (1 0)` and of `(G G^*)^{-1} G`. -/
theorem constant_dependence_single_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ K : ℕ,
        LiteralInSN P S.filtration 1 (64 ^ K) S.W
          (stepExtension 1 (64 ^ K) (tripTuple S K).X)
          (stepExtension 1 (64 ^ K) (tripTuple S K).Y)
          (stepExtension 1 (64 ^ K) (Fin.snoc (tripTuple S K).Z 0))
          (stepExtension 1 (64 ^ K) (tripTuple S K).M) ∧
        LiteralInSN P S.filtration 1 (64 ^ K) S.W
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).X)
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).Y)
          (stepExtension 1 (64 ^ K) (Fin.snoc ((0 : Tuple Ω 2 1 1 (64 ^ K))).Z 0))
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).M) ∧
        SolvesScheme P 1 (64 ^ K) 0 (levelGen S) (gridValues 1 (64 ^ K) S.W)
          (literalTuple 1 (64 ^ K) (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).X)
            (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).Y)
            (stepExtension 1 (64 ^ K) (Fin.snoc ((0 : Tuple Ω 2 1 1 (64 ^ K))).Z 0))
            (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).M)) :=
  error_reliable_discrete_exp_single_hypotheses

/-- The hypotheses of the equivalence of the estimator and the error read literally with one
driver, `estimator_equivalent_to_error_single`, are those of
`error_reliable_discrete_exp_single`. -/
theorem estimator_equivalent_to_error_single_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ K : ℕ,
        LiteralInSN P S.filtration 1 (64 ^ K) S.W
          (stepExtension 1 (64 ^ K) (tripTuple S K).X)
          (stepExtension 1 (64 ^ K) (tripTuple S K).Y)
          (stepExtension 1 (64 ^ K) (Fin.snoc (tripTuple S K).Z 0))
          (stepExtension 1 (64 ^ K) (tripTuple S K).M) ∧
        LiteralInSN P S.filtration 1 (64 ^ K) S.W
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).X)
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).Y)
          (stepExtension 1 (64 ^ K) (Fin.snoc ((0 : Tuple Ω 2 1 1 (64 ^ K))).Z 0))
          (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).M) ∧
        SolvesScheme P 1 (64 ^ K) 0 (levelGen S) (gridValues 1 (64 ^ K) S.W)
          (literalTuple 1 (64 ^ K) (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).X)
            (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).Y)
            (stepExtension 1 (64 ^ K) (Fin.snoc ((0 : Tuple Ω 2 1 1 (64 ^ K))).Z 0))
            (stepExtension 1 (64 ^ K) ((0 : Tuple Ω 2 1 1 (64 ^ K))).M)) :=
  error_reliable_discrete_exp_single_hypotheses

/-- The hypotheses of Proposition 2.1 read literally with one driver, `stab_exp_single`, hold
together on the completed Wiener space: `detGen S` satisfies the parts of (H.1) the proposition
asks; the Brownian motion is a driver on `[0, 1]` for every grid; and on every grid
`π_{64^{3J+2}}`, at `λ₀ = 1` with zero sources, the step extensions of `detTupleX` (initial
value `(0, -1)`) and of the Euler solution (initial value `0`) are literal solutions of (2.3).
The same instance serves the journal's printing. -/
theorem stab_exp_single_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      (detGen S).IsMeasurable (m0 := m0) 1 ∧ MonotonicityH1 P 1 (detGen S) hgG 0 1 0 ∧
      LipschitzH1 P 1 (detGen S) 3 ∧ CoeffIntegrability P S.filtration 1 (detGen S) ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ J : ℕ,
        (LiteralInSN P S.filtration 1 (64 ^ (3 * J + 2)) S.W
          (stepExtension 1 (64 ^ (3 * J + 2)) (detTuple S J).X)
          (stepExtension 1 (64 ^ (3 * J + 2)) (detTuple S J).Y)
          (stepExtension 1 (64 ^ (3 * J + 2)) (Fin.snoc (detTuple S J).Z 0))
          (stepExtension 1 (64 ^ (3 * J + 2)) (detTuple S J).M) ∧
        SolvesLambda P 1 (64 ^ (3 * J + 2)) hgG 1 0 1 (fun _ => detX0) (detGen S) 0
          (gridValues 1 (64 ^ (3 * J + 2)) S.W) (detTuple S J)) ∧
        (LiteralInSN P S.filtration 1 (64 ^ (3 * J + 2)) S.W
          (stepExtension 1 (64 ^ (3 * J + 2)) (eulerTuple (Ω := Ω) (3 * J + 2)).X)
          (stepExtension 1 (64 ^ (3 * J + 2)) (eulerTuple (Ω := Ω) (3 * J + 2)).Y)
          (stepExtension 1 (64 ^ (3 * J + 2)) (Fin.snoc (eulerTuple (Ω := Ω) (3 * J + 2)).Z 0))
          (stepExtension 1 (64 ^ (3 * J + 2)) (eulerTuple (Ω := Ω) (3 * J + 2)).M) ∧
        SolvesLambda P 1 (64 ^ (3 * J + 2)) hgG 1 0 1 0 (detGen S) 0
          (gridValues 1 (64 ^ (3 * J + 2)) S.W) (eulerTuple (3 * J + 2))) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := detGen_assumptionH1 S
  refine ⟨Ω, _, P, inferInstance, S, H.measurable, H.monotone, H.lipschitz, H.integrable.coeff,
    fun N _ => S.isContinuousDriver_W one_pos N, fun J => ?_⟩
  have hN1 : 1 ≤ 64 ^ (3 * J + 2) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hA, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1 (detTuple_isSolution S J).1
    rfl S.W
  obtain ⟨hB, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (detEuler_isSolution S (3 * J + 2)).1 rfl S.W
  exact ⟨⟨hA, solvesLambda_one_of_solvesScheme hgG 1 0 (detTuple_isSolution S J).2⟩,
    ⟨hB, solvesLambda_one_of_solvesScheme hgG 1 0 (detEuler_isSolution S (3 * J + 2)).2⟩⟩

/-- The hypotheses of the journal's printing of Proposition 2.1 read literally with one driver,
`stab_exp_journal_single`, are those of `stab_exp_single`. -/
theorem stab_exp_journal_single_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      (detGen S).IsMeasurable (m0 := m0) 1 ∧ MonotonicityH1 P 1 (detGen S) hgG 0 1 0 ∧
      LipschitzH1 P 1 (detGen S) 3 ∧ CoeffIntegrability P S.filtration 1 (detGen S) ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ J : ℕ,
        (LiteralInSN P S.filtration 1 (64 ^ (3 * J + 2)) S.W
          (stepExtension 1 (64 ^ (3 * J + 2)) (detTuple S J).X)
          (stepExtension 1 (64 ^ (3 * J + 2)) (detTuple S J).Y)
          (stepExtension 1 (64 ^ (3 * J + 2)) (Fin.snoc (detTuple S J).Z 0))
          (stepExtension 1 (64 ^ (3 * J + 2)) (detTuple S J).M) ∧
        SolvesLambda P 1 (64 ^ (3 * J + 2)) hgG 1 0 1 (fun _ => detX0) (detGen S) 0
          (gridValues 1 (64 ^ (3 * J + 2)) S.W) (detTuple S J)) ∧
        (LiteralInSN P S.filtration 1 (64 ^ (3 * J + 2)) S.W
          (stepExtension 1 (64 ^ (3 * J + 2)) (eulerTuple (Ω := Ω) (3 * J + 2)).X)
          (stepExtension 1 (64 ^ (3 * J + 2)) (eulerTuple (Ω := Ω) (3 * J + 2)).Y)
          (stepExtension 1 (64 ^ (3 * J + 2)) (Fin.snoc (eulerTuple (Ω := Ω) (3 * J + 2)).Z 0))
          (stepExtension 1 (64 ^ (3 * J + 2)) (eulerTuple (Ω := Ω) (3 * J + 2)).M) ∧
        SolvesLambda P 1 (64 ^ (3 * J + 2)) hgG 1 0 1 0 (detGen S) 0
          (gridValues 1 (64 ^ (3 * J + 2)) S.W) (eulerTuple (3 * J + 2))) :=
  stab_exp_single_hypotheses

/-- The hypotheses of Theorem 3.2 read literally with one driver and adapted coefficients,
`error_reliable_discrete_exp_single_adapted`, hold together on the completed Wiener space:
`cGrowthGenerator 0` satisfies (H.1) with the initial value `1` and is adapted; the Brownian
motion is a driver on `[0, 1]` for every grid; on every grid the step extension of the zero
tuple is a literal member and that of `unitTuple N` a literal solution of (2.1). The same
instance serves Remark 3.1 and the equivalence of the estimator and the error. -/
theorem error_reliable_discrete_exp_single_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) 2 ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 (N) S.W
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).X)
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).Y)
          (stepExtension 1 (N) (Fin.snoc ((0 : Tuple Ω 1 1 1 N)).Z 0))
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).M) ∧
        LiteralInSN P S.filtration 1 (N) S.W
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).X)
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).Y)
          (stepExtension 1 (N) (Fin.snoc ((unitTuple N : Tuple Ω 1 1 1 N)).Z 0))
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).M) ∧
        SolvesScheme P 1 N unitInit (cGrowthGenerator fun _ _ => 0) (gridValues 1 N S.W)
          (literalTuple 1 (N) (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).X)
            (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).Y)
            (stepExtension 1 (N) (Fin.snoc ((unitTuple N : Tuple Ω 1 1 1 N)).Z 0))
            (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).M)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  refine ⟨Ω, _, P, inferInstance, S,
    cGrowthGenerator_assumptionH1 (fun _ => measurable_const) (fun _ _ => by simp) P _ 1,
    cGrowthGenerator_zero_isAdapted _ 1, fun N _ => S.isContinuousDriver_W one_pos N,
    fun N hN => ?_⟩
  obtain ⟨h0, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN
    (zero_inSN P S.filtration 1 N (S.gridW 1 N)) rfl S.W
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN
    (unitTuple_inSN P S.filtration N (S.gridW 1 N)) rfl S.W
  refine ⟨h0, h1, ?_⟩
  rw [e1]
  exact unitTuple_solvesScheme P _

/-- The hypotheses of Remark 3.1 read literally with one driver and adapted coefficients,
`constant_dependence_single_adapted`, hold together at the instance of
`error_reliable_discrete_exp_single_adapted_hypotheses` with `κ = κ₁ = κ₂ = 1`. -/
theorem constant_dependence_single_adapted_hypotheses :
    specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) 2 ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 (N) S.W
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).X)
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).Y)
          (stepExtension 1 (N) (Fin.snoc ((0 : Tuple Ω 1 1 1 N)).Z 0))
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).M) ∧
        LiteralInSN P S.filtration 1 (N) S.W
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).X)
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).Y)
          (stepExtension 1 (N) (Fin.snoc ((unitTuple N : Tuple Ω 1 1 1 N)).Z 0))
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).M) ∧
        SolvesScheme P 1 N unitInit (cGrowthGenerator fun _ _ => 0) (gridValues 1 N S.W)
          (literalTuple 1 (N) (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).X)
            (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).Y)
            (stepExtension 1 (N) (Fin.snoc ((unitTuple N : Tuple Ω 1 1 1 N)).Z 0))
            (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).M)) :=
  ⟨specNorm_one_eq (k := 1) one_pos, error_reliable_discrete_exp_single_adapted_hypotheses⟩

/-- The hypotheses of the equivalence of the estimator and the error read literally with one
driver and adapted coefficients, `estimator_equivalent_to_error_single_adapted`, are those of
`error_reliable_discrete_exp_single_adapted`. -/
theorem estimator_equivalent_to_error_single_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) 2 ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 (N) S.W
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).X)
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).Y)
          (stepExtension 1 (N) (Fin.snoc ((0 : Tuple Ω 1 1 1 N)).Z 0))
          (stepExtension 1 (N) ((0 : Tuple Ω 1 1 1 N)).M) ∧
        LiteralInSN P S.filtration 1 (N) S.W
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).X)
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).Y)
          (stepExtension 1 (N) (Fin.snoc ((unitTuple N : Tuple Ω 1 1 1 N)).Z 0))
          (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).M) ∧
        SolvesScheme P 1 N unitInit (cGrowthGenerator fun _ _ => 0) (gridValues 1 N S.W)
          (literalTuple 1 (N) (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).X)
            (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).Y)
            (stepExtension 1 (N) (Fin.snoc ((unitTuple N : Tuple Ω 1 1 1 N)).Z 0))
            (stepExtension 1 (N) ((unitTuple N : Tuple Ω 1 1 1 N)).M)) :=
  error_reliable_discrete_exp_single_adapted_hypotheses

end Witnesses

end Acceptance

end MVFBSDE
