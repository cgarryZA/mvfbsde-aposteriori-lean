/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section3Setting
import MVFBSDEContinuous.Acceptance.PrintedRefutationsSingle

/-!
# Theorem 3.1 with the setting fixed first, refuted on the Wiener space

Theorem 3.1 as printed, without adaptedness, with the probability space, the filtration and the
driver fixed before the constant (`PaperSpec.error_efficient_discrete_exp_setting` and its
`_literal`, `_single` and `_fixed` forms). One space, one filtration, one driver and one
generator serve every grid: the completed Wiener space with its augmented Brownian filtration,
the Brownian motion `S.W` (on the grids, `S.gridW 1 N`), and `levelGen S = hiddenGrowth
S.levelSign`, whose field reads the sign of the current Brownian increment on the grids
`π_{N_K}`, `N_K = 64^K`, from the window `[1 - 2^{-K}, 1 - 2^{-K-1})` on
(`Examples/LevelSign.lean`). It satisfies (H.1)(2) with `L = 3` and the measurability of (H.1);
it is not adapted.

The zero tuple solves (2.1) with the initial value `0`. The tuple `jumpTuple K`, whose second
forward component is `0` up to the first index `j₀` of the window and `1` after, is
deterministic, so it lies in `𝒮_{N_K}`, and its squared error against the zero solution is at
most `1`. Its forward residual at step `i ≥ j₀` is `(2 - hx_{i+1}) e₂`, with `hx` the second
component of the triple `tripX` of `Section4Printed.lean`, because both tuples see the same
coefficient `2^{-K} |ΔB_j|` at the odd steps of the window. Since `𝔼 hx_{N-1}² ≥ (2^{K-2} 𝔼|G|)²`
(`meanSq_tripX_ge`), the estimator is unbounded along `K` while the error stays at most `1`.

The statements read literally (`_literal`, `_single`) use the step extensions of these tuples,
members of the literal solution space (`Bridges.LiteralInSN.of_inSN_of_M_eq_zero`). The
statements on partitions (`nonuniform_error_efficient_setting`, `_fixed`) use the Brownian motion
sampled at the points of each partition, a driving martingale on every partition
(`isDrivingMartingaleOn_sampledW`), and the uniform partitions.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open Bridges

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The jump tuple -/

/-- The second forward component of `jumpTuple K`: `0` up to `j₀`, then `1`. -/
def jx (K i : ℕ) : ℝ := if i ≤ j0 K then 0 else 1

/-- The forward component `(0, jx_i)` of `jumpTuple K`. -/
def jumpX (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 2 := fun i _ => jx K i • e2

/-- The deterministic tuple `X̂ = (0, jx)`, `Ŷ = Ẑ = M̂ = 0` on `π_{N_K}`. -/
abbrev jumpTuple (K : ℕ) : Tuple Ω 2 1 1 (64 ^ K) :=
  Tuple.ofTriple (jumpX K) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))

omit [IsProbabilityMeasure P] in
lemma jumpTuple_inSN [IsFiniteMeasure P] (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (K : ℕ)
    (W : Fin (64 ^ K + 1) → Ω → Vec 1) :
    InSN P 𝓕 1 (64 ^ K) W (jumpTuple (Ω := Ω) K) := by
  have hc : ∀ {k : ℕ} {E : Type} [NormedAddCommGroup E] (U : Fin k → E),
      GridAdaptedL2 P 𝓕 1 (64 ^ K) (fun i (_ : Ω) => U i) :=
    fun U i => ⟨stronglyMeasurable_const, memLp_const (U i)⟩
  have h0 := MVFBSDE.zero_inSN (n := 2) (m := 1) (d := 1) P 𝓕 1 (64 ^ K) W
  exact ⟨hc (fun i => jx K i • e2), hc (fun _ => 0), hc (fun _ => 0), h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma jumpTuple_M (K : ℕ) : (jumpTuple (Ω := Ω) K).M = fun _ _ => 0 := rfl

/-- The squared error of `jumpTuple K` against the zero tuple is at most `1`. -/
lemma errorSq_jumpTuple_zero_le (K : ℕ) :
    errorSq P 1 (64 ^ K) (jumpTuple (Ω := Ω) K) 0 ≤ 1 := by
  unfold errorSq
  have hX : ∀ i : Fin (64 ^ K + 1),
      (meanSq P fun ω => (jumpTuple (Ω := Ω) K).X i ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).X i ω)
        ≤ 1 := by
    intro i
    have e : (fun ω => (jumpTuple (Ω := Ω) K).X i ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).X i ω)
        = fun _ => jx K i • e2 := by
      funext ω; exact sub_zero _
    rw [e, meanSq_fun_const, enorm_smul_e2, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold jx; split_ifs <;> norm_num
  have hY : ∀ i : Fin (64 ^ K + 1),
      (meanSq P fun ω => (jumpTuple (Ω := Ω) K).Y i ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).Y i ω)
        = 0 := fun i => by simp [meanSq, Tuple.ofTriple]
  have hZ : ∀ i : Fin (64 ^ K),
      (meanSq P fun ω => (jumpTuple (Ω := Ω) K).Z i ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).Z i ω)
        = 0 := fun i => by simp [meanSq, Tuple.ofTriple]
  have hM : (meanSq P fun ω => (jumpTuple (Ω := Ω) K).M (Fin.last (64 ^ K)) ω
      - (0 : Tuple Ω 2 1 1 (64 ^ K)).M (Fin.last (64 ^ K)) ω) = 0 := by
    simp [meanSq, Tuple.ofTriple]
  simp only [hY, hZ, hM, add_zero, zero_mul, Finset.sum_const_zero]
  exact iSup_le hX

/-! ### The forward residuals -/

section Residual

variable (S : BrownianSetting P 1)

lemma clip_jx_eq (K j : ℕ) (ω : Ω) : clip (jx K j) = clip (hx S K j ω) := by
  unfold jx
  split_ifs with h
  · unfold hx; rw [if_pos h]
  · rw [clip_of_one_le le_rfl, clip_of_one_le (one_le_hx S (by omega) ω)]

/-- The term of step `j` of the forward residual of `jumpTuple K` is
`(hx_{j+1} - hx_j - 1{j = j₀}) e₂`. -/
lemma jump_term {K : ℕ} (hK : 1 ≤ K) (j : Fin (64 ^ K)) (ω : Ω) :
    stepSize 1 (64 ^ K) • (levelGen S).b ω (gridTime 1 (64 ^ K) j)
        ((jumpTuple (Ω := Ω) K).Θ j ω) (law P ((jumpTuple (Ω := Ω) K).Θ j))
      + Mat.mulVec ((levelGen S).σ ω (gridTime 1 (64 ^ K) j)
        ((jumpTuple (Ω := Ω) K).Θ j ω) (law P ((jumpTuple (Ω := Ω) K).Θ j)))
        (increment (S.gridW 1 (64 ^ K)) j ω)
      = (hx S K (j + 1) ω - hx S K j ω - if (j : ℕ) = j0 K then 1 else 0) • e2 := by
  simp only [Tuple.Θ, Tuple.ofTriple, levelGen_b_y0, levelGen_σ_y0, smul_zero, zero_add,
    mulVec_smul_hgE, increment_gridW_lvl, jumpX, gridTime_lvl, Fin.val_castSucc]
  congr 1
  rw [PiLp.smul_apply, e2_one, smul_eq_mul, mul_one, clip_jx_eq S K j ω]
  linarith [hx_step S hK j ω]

/-- The forward residual of `jumpTuple K` at a step `i ≥ j₀` is `(2 - hx_{i+1}) e₂`. -/
lemma jump_residual {K : ℕ} (hK : 1 ≤ K) (i : Fin (64 ^ K)) (hi : j0 K ≤ i) (ω : Ω) :
    (jumpTuple (Ω := Ω) K).X i.succ ω - (jumpTuple (Ω := Ω) K).X 0 ω
      - ∑ j ∈ Finset.Iic i, (stepSize 1 (64 ^ K) • (levelGen S).b ω (gridTime 1 (64 ^ K) j)
          ((jumpTuple (Ω := Ω) K).Θ j ω) (law P ((jumpTuple (Ω := Ω) K).Θ j))
        + Mat.mulVec ((levelGen S).σ ω (gridTime 1 (64 ^ K) j)
          ((jumpTuple (Ω := Ω) K).Θ j ω) (law P ((jumpTuple (Ω := Ω) K).Θ j)))
          (increment (S.gridW 1 (64 ^ K)) j ω))
      = (2 - hx S K (i + 1) ω) • e2 := by
  have hlt : j0 K < 64 ^ K := lt_of_le_of_lt hi i.isLt
  rw [Finset.sum_congr rfl fun j _ => jump_term S hK j ω, ← Finset.sum_smul,
    Finset.sum_sub_distrib]
  have hsum := Fin.sum_Iic_sub i (fun k : Fin (64 ^ K + 1) => hx S K k ω)
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at hsum
  rw [Finset.sum_sub_distrib] at hsum ⊢
  have hone : (∑ j ∈ Finset.Iic i, if (j : ℕ) = j0 K then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨j0 K, hlt⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_Iic.2 (Fin.mk_le_of_le_val hi)) h
  have h0 : hx S K 0 ω = 0 := by unfold hx; rw [if_pos (Nat.zero_le _)]
  have hX1 : (jumpTuple (Ω := Ω) K).X i.succ ω = e2 := by
    simp only [Tuple.ofTriple, jumpX, jx, Fin.val_succ]
    rw [if_neg (by omega), one_smul]
  have hX0 : (jumpTuple (Ω := Ω) K).X 0 ω = 0 := by
    simp only [Tuple.ofTriple, jumpX, jx, Fin.val_zero]
    rw [if_pos (Nat.zero_le _), zero_smul]
  rw [hX1, hX0, hone, hsum, h0]
  simp only [sub_smul, one_smul, sub_zero, two_smul]
  abel

/-- `𝔼|hx_{N-1}|² ≤ 2 ℰ + 8` for the estimator `ℰ` of `jumpTuple K` on `π_{N_K}`, so
`(2^{K'-1} 𝔼|G|)² ≤ 2 ℰ + 8` at `K = K' + 1`. -/
lemma estimator_jump_ge (K' : ℕ) :
    (ENNReal.ofReal (2 ^ K' / 2) * gaussAbs) ^ 2 ≤
      2 * estimator P 1 (64 ^ (K' + 1)) 0 (levelGen S) (S.gridW 1 (64 ^ (K' + 1)))
        (jumpTuple (K' + 1)) + 8 := by
  set K := K' + 1 with hKdef
  have hK : 1 ≤ K := by omega
  have h32 : 32 ≤ 32 ^ K :=
    calc 32 = 32 ^ 1 := by norm_num
      _ ≤ 32 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have h3264 : 32 ^ K ≤ 64 ^ K := Nat.pow_le_pow_left (by norm_num) K
  have hlt : 64 ^ K - 2 < 64 ^ K := by omega
  set i : Fin (64 ^ K) := ⟨64 ^ K - 2, hlt⟩ with hidef
  have hi : j0 K ≤ i := by simp only [hidef, j0]; omega
  have hidx : (i : ℕ) + 1 = 64 ^ K - 1 := by simp only [hidef]; omega
  have hE : (meanSq P fun ω => (2 - hx S K (64 ^ K - 1) ω) • e2)
      ≤ estimator P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (jumpTuple K) := by
    unfold estimator
    refine le_trans ?_ (le_add_right (le_add_left (le_iSup_of_le i le_rfl)))
    refine le_of_eq ?_
    congr 1
    funext ω
    rw [jump_residual S hK i hi ω, hidx]
  have h2 : meanSq P (tripX S K (lastStep K).castSucc)
      ≤ 2 * meanSq P (fun ω => (2 - hx S K (64 ^ K - 1) ω) • e2) + 8 := by
    unfold meanSq
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    have e : (∫⁻ ω, 2 * ‖(2 - hx S K (64 ^ K - 1) ω) • e2‖ₑ ^ 2 ∂P) + 8
        = ∫⁻ ω, (2 * ‖(2 - hx S K (64 ^ K - 1) ω) • e2‖ₑ ^ 2 + 8) ∂P := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    rw [e]
    refine lintegral_mono fun ω => ?_
    simp only [tripX, lastStep, Fin.val_castSucc]
    rw [enorm_smul_e2, enorm_smul_e2, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (hx S K (64 ^ K - 1) ω - 4)])
  exact (meanSq_tripX_ge S K').trans (h2.trans (add_le_add (mul_le_mul_right hE 2) le_rfl))

/-- For every `C > 0` there is a level `K` on which `ℰ(jumpTuple K) / C` exceeds the squared
error of `jumpTuple K` against the zero solution. -/
theorem jump_not_efficient (C : ℝ) (hC : 0 < C) :
    ∃ K : ℕ, ¬ estimator P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (jumpTuple K)
        / ENNReal.ofReal C ≤ errorSq P 1 (64 ^ K) (jumpTuple (Ω := Ω) K) 0 := by
  obtain ⟨K', -, hbig⟩ := exists_level gaussAbs_pos ((2 * C + 8) / 17) 0
  refine ⟨K' + 1, fun hle => ?_⟩
  have h1 := hle.trans (errorSq_jumpTuple_zero_le (P := P) (K' + 1))
  rw [ENNReal.div_le_iff (by simp [hC]) ENNReal.ofReal_ne_top, one_mul] at h1
  have h2 := (estimator_jump_ge S K').trans (add_le_add (mul_le_mul_right h1 2) le_rfl)
  rw [show 17 * ((2 * C + 8) / 17) = 2 * C + 8 by ring,
    ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at hbig
  exact absurd (hbig.trans_le h2) (lt_irrefl _)

end Residual

/-! ### The refutations -/

/-- Theorem 3.1 as printed, with the setting fixed first, fails on the completed Wiener space with
its augmented filtration and the Brownian grid drivers `N ↦ S.gridW 1 N`: at `L = 3`, whatever
`C`, the generator `levelGen S` with the initial value `0` breaks the bound on a grid
`π_{64^K}` for `jumpTuple K` against the zero solution. -/
theorem error_efficient_discrete_exp_setting_admissible :
    ¬ PaperSpec.error_efficient_discrete_exp_setting := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration
    (fun N => S.gridW 1 N) (fun N _ => S.isDrivingMartingale_gridW one_pos N) 3
  obtain ⟨K, hfail⟩ := jump_not_efficient S C hC
  exact hfail (hall 0 (levelGen S) (levelGen_assumptionH1 S).measurable
    (levelGen_assumptionH1 S).lipschitz (64 ^ K) (Nat.one_le_pow _ _ (by norm_num)) _
    (jumpTuple_inSN (P := P) S.filtration K _) 0
    ⟨zero_inSN P S.filtration 1 _ _, levelGen_zero_solvesScheme S _⟩)

/-- Theorem 3.1 as printed, with the setting, the initial value and the generator fixed first,
fails on the instance of `error_efficient_discrete_exp_setting_admissible`: the generator is
the same for every grid, so it may precede `C`. -/
theorem error_efficient_discrete_exp_setting_fixed_admissible :
    ¬ PaperSpec.error_efficient_discrete_exp_setting_fixed := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration
    (fun N => S.gridW 1 N) (fun N _ => S.isDrivingMartingale_gridW one_pos N) 3 0 (levelGen S)
    (levelGen_assumptionH1 S).measurable (levelGen_assumptionH1 S).lipschitz
  obtain ⟨K, hfail⟩ := jump_not_efficient S C hC
  exact hfail (hall (64 ^ K) (Nat.one_le_pow _ _ (by norm_num)) _
    (jumpTuple_inSN (P := P) S.filtration K _) 0
    ⟨zero_inSN P S.filtration 1 _ _, levelGen_zero_solvesScheme S _⟩)

/-- Theorem 3.1 as printed, read literally with one driver, with the setting fixed first, fails
on the completed Wiener space with the Brownian driver `S.W`: the step extensions of
`jumpTuple K` and of the zero tuple are members of the literal `𝒮_{64^K}`, the second a solution,
and the bound fails as in `error_efficient_discrete_exp_setting_admissible`. -/
theorem error_efficient_discrete_exp_setting_single_admissible :
    ¬ PaperSpec.error_efficient_discrete_exp_setting_single := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration
    S.W (fun N _ => S.isContinuousDriver_W one_pos N) 3
  obtain ⟨K, hfail⟩ := jump_not_efficient S C hC
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨ha, ea⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (jumpTuple_inSN (P := P) S.filtration K (S.gridW 1 _)) rfl S.W
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (zero_inSN (n := 2) (m := 1) P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))) rfl S.W
  have key := hall 0 (levelGen S) (levelGen_assumptionH1 S).measurable
    (levelGen_assumptionH1 S).lipschitz (64 ^ K) hN1 _ _ _ _ ha _ _ _ _ h0
    (by rw [e0]; exact levelGen_zero_solvesScheme S _)
  rw [ea, e0] at key
  exact hfail key

/-- Theorem 3.1 as printed, read literally with one driver, with the setting, the initial value
and the generator fixed first, fails on the instance of
`error_efficient_discrete_exp_setting_single_admissible`. -/
theorem error_efficient_discrete_exp_setting_single_fixed_admissible :
    ¬ PaperSpec.error_efficient_discrete_exp_setting_single_fixed := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration
    S.W (fun N _ => S.isContinuousDriver_W one_pos N) 3 0 (levelGen S)
    (levelGen_assumptionH1 S).measurable (levelGen_assumptionH1 S).lipschitz
  obtain ⟨K, hfail⟩ := jump_not_efficient S C hC
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨ha, ea⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (jumpTuple_inSN (P := P) S.filtration K (S.gridW 1 _)) rfl S.W
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (zero_inSN (n := 2) (m := 1) P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))) rfl S.W
  have key := hall (64 ^ K) hN1 _ _ _ _ ha _ _ _ _ h0
    (by rw [e0]; exact levelGen_zero_solvesScheme S _)
  rw [ea, e0] at key
  exact hfail key

/-- Theorem 3.1 as printed, read literally, with the setting fixed first, implies its reading with
one driver: the constant family `N ↦ W` is a family of drivers. -/
theorem error_efficient_discrete_exp_setting_single_of_literal
    (h : PaperSpec.error_efficient_discrete_exp_setting_literal) :
    PaperSpec.error_efficient_discrete_exp_setting_single := by
  intro n m d hn hm hd T hT Ω m0 P _ 𝓕 W hW L
  exact h n m d hn hm hd T hT Ω P 𝓕 (fun _ => W) hW L

/-- The fixed-generator reading of `error_efficient_discrete_exp_setting_literal` implies the one
with one driver, through the constant family `N ↦ W`. -/
theorem error_efficient_discrete_exp_setting_single_fixed_of_literal_fixed
    (h : PaperSpec.error_efficient_discrete_exp_setting_literal_fixed) :
    PaperSpec.error_efficient_discrete_exp_setting_single_fixed := by
  intro n m d hn hm hd T hT Ω m0 P _ 𝓕 W hW
  exact h n m d hn hm hd T hT Ω P 𝓕 (fun _ => W) hW

/-- Theorem 3.1 as printed, read literally, with the setting fixed first, fails on the completed
Wiener space with the constant family of Brownian drivers `N ↦ S.W`
(`error_efficient_discrete_exp_setting_single_admissible`). -/
theorem error_efficient_discrete_exp_setting_literal_admissible :
    ¬ PaperSpec.error_efficient_discrete_exp_setting_literal := fun h =>
  error_efficient_discrete_exp_setting_single_admissible
    (error_efficient_discrete_exp_setting_single_of_literal h)

/-- Theorem 3.1 as printed, read literally, with the setting, the initial value and the generator
fixed first, fails with the constant family of Brownian drivers `N ↦ S.W`. -/
theorem error_efficient_discrete_exp_setting_literal_fixed_admissible :
    ¬ PaperSpec.error_efficient_discrete_exp_setting_literal_fixed := fun h =>
  error_efficient_discrete_exp_setting_single_fixed_admissible
    (error_efficient_discrete_exp_setting_single_fixed_of_literal_fixed h)

/-! ### Partitions -/

/-- The Brownian motion sampled at the points of a partition `π` of `[0, T]`. -/
def sampledW {d : ℕ} (S : BrownianSetting P d) {T : ℝ} {N : ℕ} (π : Partition T N) :
    Fin (N + 1) → Ω → Vec d := fun i => S.W (π.t i)

/-- The Brownian motion sampled at the points of any partition of `[0, T]` is a driving
martingale on that partition. -/
theorem isDrivingMartingaleOn_sampledW {d : ℕ} (S : BrownianSetting P d) {T : ℝ} {N : ℕ}
    (π : Partition T N) : IsDrivingMartingaleOn P S.filtration π (sampledW S π) := by
  have hnn : ∀ k : Fin (N + 1), 0 ≤ π.t k := fun k => by
    rw [← π.t_zero]; exact π.strictMono.monotone (Fin.zero_le k)
  have hlt : ∀ i : Fin N, π.t i.castSucc < π.t i.succ := fun i =>
    π.strictMono (Fin.castSucc_lt_succ (i := i))
  have hmart : IsGridMartingaleOn P S.filtration π (sampledW S π) := by
    refine ⟨fun i => S.stronglyMeasurable_W _, fun i => (S.memLp_W _).integrable one_le_two,
      fun i => ?_⟩
    refine condExp_euclidean_ae_eq ((S.memLp_W _).integrable one_le_two) fun k => ?_
    exact (S.isBrownianFiltration k).condExp_eq (hnn _) (hlt i).le
  refine ⟨fun i => ⟨S.stronglyMeasurable_W _, S.memLp_W _⟩, hmart, fun i => ?_⟩
  have hint : Integrable (fun ω => Mat.outer (increment (sampledW S π) i ω)
      (increment (sampledW S π) i ω)) P := by
    have hw : MemLp (increment (sampledW S π) i) 2 P := (S.memLp_W _).sub (S.memLp_W _)
    refine Integrable.mono' hw.norm.integrable_sq
      ((continuous_outer_self d).comp_aestronglyMeasurable hw.1) (ae_of_all _ fun ω => ?_)
    simpa [sq] using norm_outer_le (increment (sampledW S π) i ω)
      (increment (sampledW S π) i ω)
  refine condExp_euclidean_ae_eq hint fun ⟨a, b⟩ => ?_
  have hentry : (fun ω => Mat.outer (increment (sampledW S π) i ω)
      (increment (sampledW S π) i ω) (a, b)) = fun ω =>
      ((S.motion.W a).W (π.t i.succ) ω - (S.motion.W a).W (π.t i.castSucc) ω) *
      ((S.motion.W b).W (π.t i.succ) ω - (S.motion.W b).W (π.t i.castSucc) ω) := rfl
  rw [hentry]
  by_cases hab : a = b
  · subst hab
    filter_upwards [S.condExp_increment_sq a (hnn _) (hlt i)] with ω hω
    rw [hω]
    simp [Mat.identity, Partition.step]
  · filter_upwards [S.condExp_increment_mul_of_ne hab (hnn _) (hlt i)] with ω hω
    rw [hω]
    simp [Mat.identity, hab]

/-- The footnote's Theorem 3.1 on partitions, with the setting fixed first, fails on the
completed Wiener space with the family of drivers `(N, π) ↦ S.W` sampled at `π`: on the uniform
partitions it is the instance of `error_efficient_discrete_exp_setting_admissible`. -/
theorem nonuniform_error_efficient_setting_admissible :
    ¬ PaperSpec.nonuniform_error_efficient_setting := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration
    (fun _ π => sampledW S π) (fun _ _ π => isDrivingMartingaleOn_sampledW S π) 3
  obtain ⟨K, hfail⟩ := jump_not_efficient S C hC
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  have key := hall 0 (levelGen S) (levelGen_assumptionH1 S).measurable
    (levelGen_assumptionH1 S).lipschitz (64 ^ K) hN1 (Partition.uniform one_pos hN1) _
    ((inSNOn_uniform one_pos hN1 _ _).2 (jumpTuple_inSN (P := P) S.filtration K _)) 0
    ((isSolutionOn_uniform one_pos hN1 _ _ _ _).2
      ⟨zero_inSN P S.filtration 1 _ _, levelGen_zero_solvesScheme S _⟩)
  rw [estimatorOn_uniform, errorSqOn_uniform] at key
  exact hfail key

/-- The footnote's Theorem 3.1 on partitions, with the setting, the initial value and the
generator fixed first, fails on the instance of `nonuniform_error_efficient_setting_admissible`. -/
theorem nonuniform_error_efficient_setting_fixed_admissible :
    ¬ PaperSpec.nonuniform_error_efficient_setting_fixed := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S.filtration
    (fun _ π => sampledW S π) (fun _ _ π => isDrivingMartingaleOn_sampledW S π) 3 0
    (levelGen S) (levelGen_assumptionH1 S).measurable (levelGen_assumptionH1 S).lipschitz
  obtain ⟨K, hfail⟩ := jump_not_efficient S C hC
  have hN1 : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  have key := hall (64 ^ K) hN1 (Partition.uniform one_pos hN1) _
    ((inSNOn_uniform one_pos hN1 _ _).2 (jumpTuple_inSN (P := P) S.filtration K _)) 0
    ((isSolutionOn_uniform one_pos hN1 _ _ _ _).2
      ⟨zero_inSN P S.filtration 1 _ _, levelGen_zero_solvesScheme S _⟩)
  rw [estimatorOn_uniform, errorSqOn_uniform] at key
  exact hfail key

/-! ### The instance -/

/-- The counterexample of the statements of this file lies in the paper's class. The space is
complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed
Brownian filtration; the coefficients of `levelGen S` are measurable jointly in
`(ω, t, θ, μ)`, satisfy the measurability of (H.1) and (H.1)(2) with `L = 3`, and are not
adapted; the Brownian motion is a driver on `[0, 1]` and on every grid; for every level `K ≥ 1`,
`jumpTuple K` lies in `𝒮_{64^K}`, the zero tuple solves (2.1) with the initial value `0`, the
squared error of `jumpTuple K` against it is at most `1`, and `(2^{K-2} 𝔼|G|)²` is at most twice
the estimator of `jumpTuple K` plus `8`, with `𝔼|G| > 0`. One space, one filtration, one driver
and one generator serve every grid. -/
theorem error_efficient_discrete_exp_setting_admissible_setting :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) => (levelGen S).g p.1 p.2.1 p.2.2)) ∧
      (levelGen S).IsMeasurable (m0 := m0) 1 ∧
      LipschitzH1 P 1 (levelGen S) 3 ∧
      ¬ (levelGen S).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, IsDrivingMartingale P S.filtration 1 N (S.gridW 1 N)) ∧
      (∀ N : ℕ, Bridges.IsContinuousDriver P S.filtration 1 N S.W) ∧
      0 < gaussAbs ∧
      ∀ K : ℕ, 1 ≤ K →
        InSN P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K)) (jumpTuple K) ∧
        IsSolution P S.filtration 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) 0 ∧
        errorSq P 1 (64 ^ K) (jumpTuple K) 0 ≤ 1 ∧
        (ENNReal.ofReal (2 ^ (K - 1) / 2) * gaussAbs) ^ 2 ≤
          2 * estimator P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (jumpTuple K) + 8 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    hiddenGrowth_jointlyMeasurable S.measurable_levelSign_uncurry,
    (levelGen_assumptionH1 S).measurable, (levelGen_assumptionH1 S).lipschitz,
    not_levelGen_isAdapted S, fun N => S.isDrivingMartingale_gridW one_pos N,
    fun N => S.isContinuousDriver_W one_pos N, gaussAbs_pos, fun K hK => ?_⟩
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  exact ⟨jumpTuple_inSN S.filtration _ _,
    ⟨zero_inSN P S.filtration 1 _ _, levelGen_zero_solvesScheme S _⟩,
    errorSq_jumpTuple_zero_le _, by simpa using estimator_jump_ge S K'⟩

/-- The hypotheses of the statements of this file hold together on the completed Wiener space:
the grid drivers `N ↦ S.gridW 1 N` and the driver `S.W` on `[0, 1]`, the generator `levelGen S`
with (H.1)(2) at `L = 3` and its measurability, and, for every `N ≥ 1`, the zero tuple in `𝒮_N`
and a solution of (2.1) with the initial value `0`, and its step extension in the literal
`𝒮_N`, a solution of (2.1) on the grid values of `S.W`. -/
theorem error_efficient_discrete_exp_setting_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      (∀ N : ℕ, 1 ≤ N → IsDrivingMartingale P S.filtration 1 N (S.gridW 1 N)) ∧
      (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P S.filtration 1 N S.W) ∧
      (levelGen S).IsMeasurable (m0 := m0) 1 ∧ LipschitzH1 P 1 (levelGen S) 3 ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN P S.filtration 1 N (S.gridW 1 N) (0 : Tuple Ω 2 1 1 N) ∧
        IsSolution P S.filtration 1 N 0 (levelGen S) (S.gridW 1 N) 0 ∧
        ∃ (X : ℝ → Ω → Vec 2) (Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1) (M : ℝ → Ω → Vec 1),
          Bridges.LiteralInSN P S.filtration 1 N S.W X Y Z M ∧
          SolvesScheme P 1 N 0 (levelGen S) (Bridges.gridValues 1 N S.W)
            (Bridges.literalTuple 1 N X Y Z M) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  refine ⟨Ω, _, P, _, S, fun N _ => S.isDrivingMartingale_gridW one_pos N,
    fun N _ => S.isContinuousDriver_W one_pos N, (levelGen_assumptionH1 S).measurable,
    (levelGen_assumptionH1 S).lipschitz, fun N hN => ⟨zero_inSN P S.filtration 1 _ _,
      ⟨zero_inSN P S.filtration 1 _ _, levelGen_zero_solvesScheme S _⟩, ?_⟩⟩
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN
    (zero_inSN (n := 2) (m := 1) P S.filtration 1 N (S.gridW 1 N)) rfl S.W
  exact ⟨_, _, _, _, h0, by rw [e0]; exact levelGen_zero_solvesScheme S _⟩

end MVFBSDE.Acceptance
