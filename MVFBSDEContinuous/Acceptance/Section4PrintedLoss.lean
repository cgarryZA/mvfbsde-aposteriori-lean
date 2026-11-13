/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4Printed
import MVFBSDEContinuous.Examples.ClipGrowth

/-!
# Remark 4.3's bound of the terminal loss without adaptedness, refuted

On the completed Wiener space, the generator `clipGrowth c` with the field `c = S.levelSign`
(`b = 0`, `σ = -z + c(ω, t) κ(x)`, `f = x`, `g = x`) satisfies (H.1) with the initial value `0`
and (H.2) with the modulus `levelModulus`, and the zero triple solves (1.1). The Deep BSDE scheme
from `y₀ = 0`, `z_i = √N 1{i = j₀}` kicks `X̂` to `-√N ΔB_{j₀}` and `Ŷ` to `√N ΔB_{j₀}` at the
start of the window of level `K` on `π_{N_K}`; then `|X̂|` grows by the drift of the field while
`X̂` keeps its sign, so `|Ŷ_N - X̂_N| ≥ |X̂_N|`. The terminal loss, and with it the estimator, is
at least `(2^{K-2} 𝔼 min(|G|, 1) 𝔼|G|)²`, while the right side of the printed bound is at most
`17 C`: `𝔼|Ŷ_0 - Y_0|² + ∑_i 𝔼|Ẑ_i - Z̄_i|² τ_N = 1`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Loss

variable (S : BrownianSetting P 1)

/-- The generator of the refutation of Remark 4.3's loss bound. -/
abbrev clipGen : Generator Ω 1 1 1 := clipGrowth S.levelSign

theorem clipGen_assumptionH1 :
    AssumptionH1 P S.filtration 1 0 (clipGen S) 1 1 0 (3 / 4) 2 :=
  clipGrowth_assumptionH1 S.measurable_levelSign (abs_levelSign_le_one S) P _ 1

theorem clipGen_timeRegularity : TimeRegularity P 1 (clipGen S) levelModulus :=
  clipGrowth_timeRegularity levelModulus_mono levelModulus_zero
    levelModulus_continuousAt_zero (fun ω t s => S.ofReal_abs_levelSign_sub_le ω t s) P 1

theorem clipGen_solves :
    SolvesMVFBSDE S 1 0 (clipGen S) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
  solves_zero_of_vanish S 1 _ (fun _ _ _ => rfl)
    (fun _ _ _ => by simp [clipGrowth, clip_zero]) (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- The trial functions `y₀ = 0` and `z_i = kickZ N i` in dimension one. -/
def kickTrial1 (N : ℕ) : Trial 1 1 1 N := ⟨fun _ => 0, fun i _ => kickZ N i⟩

/-- The family `𝒴_N = {0}` in dimension one. -/
def kickY1 : ℕ → Set (Vec 1 → Vec 1) := fun _ => {fun _ => 0}

/-- The families `𝒵_{N,i} = {kickZ N i}` in dimension one. -/
def kickZs1 : ∀ N : ℕ, Fin N → Set (Vec 1 → Mat 1 1) := fun N i => {fun _ => kickZ N i}

lemma kickTrial1_mem (N : ℕ) : kickTrial1 N ∈ trialFamily (kickY1 N) (kickZs1 N) :=
  ⟨rfl, fun _ => rfl⟩

lemma eq_kickTrial1 {N : ℕ} {c : Trial 1 1 1 N} (hc : c ∈ trialFamily (kickY1 N) (kickZs1 N)) :
    c = kickTrial1 N := by
  obtain ⟨y₀, z⟩ := c
  obtain ⟨h1, h2⟩ := hc
  change y₀ = fun _ => 0 at h1
  have h2' : z = fun i _ => kickZ N i := funext fun i => h2 i
  subst h1; subst h2'; rfl

lemma kickFamily1_admissible :
    ∀ N, ∀ c ∈ trialFamily (kickY1 N) (kickZs1 N), c.Admissible := by
  intro N c hc
  rw [eq_kickTrial1 hc]
  exact ⟨measurable_const, fun _ => measurable_const⟩

lemma kickFamily1_linearGrowth : ∀ N, ∀ c ∈ trialFamily (kickY1 N) (kickZs1 N),
    LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i) := by
  intro N c hc
  rw [eq_kickTrial1 hc]
  refine ⟨⟨0, fun x => by simp [kickTrial1]⟩, fun i => ⟨‖kickZ N i‖, fun x => ?_⟩⟩
  change ‖kickZ N i‖ ≤ _
  nlinarith [norm_nonneg x, norm_nonneg (kickZ N i)]

variable (K : ℕ)

/-- The forward output of the Deep BSDE scheme for `clipGen S` on `π_{N_K}`. -/
abbrev dX1 : Fin (64 ^ K + 1) → Ω → Vec 1 :=
  deepX P 1 (64 ^ K) 0 (clipGen S) (S.gridW 1 (64 ^ K)) (kickTrial1 (64 ^ K))

/-- The backward output of the Deep BSDE scheme for `clipGen S` on `π_{N_K}`. -/
abbrev dY1 : Fin (64 ^ K + 1) → Ω → Vec 1 :=
  deepY P 1 (64 ^ K) 0 (clipGen S) (S.gridW 1 (64 ^ K)) (kickTrial1 (64 ^ K))

/-- The forward output, indexed by `ℕ`. -/
def uK (n : ℕ) (ω : Ω) : ℝ := if h : n < 64 ^ K + 1 then dX1 S K ⟨n, h⟩ ω 0 else 0

/-- The backward output, indexed by `ℕ`. -/
def yK (n : ℕ) (ω : Ω) : ℝ := if h : n < 64 ^ K + 1 then dY1 S K ⟨n, h⟩ ω 0 else 0

lemma kickZ_apply' (i : Fin (64 ^ K)) :
    kickZ (64 ^ K) i (0, 0) = if (i : ℕ) = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0 :=
  kickZ_apply K i

lemma uK_succ {n : ℕ} (hn : n < 64 ^ K) (ω : Ω) :
    uK S K (n + 1) ω = uK S K n ω + (-(if n = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0)
      + S.levelSign ω (n / lvlN K) * clip (uK S K n ω)) * dB S K n ω := by
  have h := congrArg (fun v : Vec 1 => v 0)
    (increment_deepX P 1 0 (clipGen S) (S.gridW 1 (64 ^ K)) (kickTrial1 (64 ^ K)) ⟨n, hn⟩ ω)
  simp only [increment_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Mat.mulVec_apply, Fin.sum_univ_one] at h
  have hσ : ∀ t θ μ, ((clipGen S).σ ω t θ μ) (0, 0)
      = -θ.z (0, 0) + S.levelSign ω t * clip (θ.x 0) :=
    fun t θ μ => by simp [clipGrowth, Mat.identity]
  have hb : ∀ t θ μ, ((clipGen S).b ω t θ μ) 0 = 0 := fun _ _ _ => rfl
  rw [hb, hσ, mul_zero, zero_add] at h
  simp only [Tuple.Θ, deepTuple, Tuple.ofTriple, Triple.x_mk, Triple.z_mk, gridTime_lvl] at h
  have hz : (deepZ P 1 (64 ^ K) 0 (clipGen S) (S.gridW 1 (64 ^ K)) (kickTrial1 (64 ^ K)) ⟨n, hn⟩ ω)
      (0, 0) = if n = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0 := kickZ_apply K ⟨n, hn⟩
  have hw : (S.gridW 1 (64 ^ K) (⟨n, hn⟩ : Fin (64 ^ K)).succ ω) 0
      - (S.gridW 1 (64 ^ K) (⟨n, hn⟩ : Fin (64 ^ K)).castSucc ω) 0 = dB S K n ω :=
    increment_gridW_lvl S K ⟨n, hn⟩ ω
  rw [hz, hw] at h
  have h2 := sub_eq_iff_eq_add.1 h
  simp only [uK, dif_pos (show n + 1 < 64 ^ K + 1 by omega), dif_pos (show n < 64 ^ K + 1 by omega)]
  rw [show (⟨n + 1, by omega⟩ : Fin (64 ^ K + 1)) = (⟨n, hn⟩ : Fin (64 ^ K)).succ from rfl,
    show (⟨n, by omega⟩ : Fin (64 ^ K + 1)) = (⟨n, hn⟩ : Fin (64 ^ K)).castSucc from rfl, h2]
  ring

lemma yK_succ {n : ℕ} (hn : n < 64 ^ K) (ω : Ω) :
    yK S K (n + 1) ω = yK S K n ω - stepSize 1 (64 ^ K) * uK S K n ω
      + (if n = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0) * dB S K n ω := by
  have h := congrArg (fun v : Vec 1 => v 0)
    (increment_deepY P 1 0 (clipGen S) (S.gridW 1 (64 ^ K)) (kickTrial1 (64 ^ K)) ⟨n, hn⟩ ω)
  simp only [increment_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, Mat.mulVec_apply, Fin.sum_univ_one] at h
  have hf : ∀ t θ μ, ((clipGen S).f ω t θ μ) 0 = θ.x 0 := fun _ _ _ => rfl
  rw [hf] at h
  simp only [Tuple.Θ, deepTuple, Tuple.ofTriple, Triple.x_mk] at h
  have hz : (deepZ P 1 (64 ^ K) 0 (clipGen S) (S.gridW 1 (64 ^ K)) (kickTrial1 (64 ^ K)) ⟨n, hn⟩ ω)
      (0, 0) = if n = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0 := kickZ_apply K ⟨n, hn⟩
  have hw : (S.gridW 1 (64 ^ K) (⟨n, hn⟩ : Fin (64 ^ K)).succ ω) 0
      - (S.gridW 1 (64 ^ K) (⟨n, hn⟩ : Fin (64 ^ K)).castSucc ω) 0 = dB S K n ω :=
    increment_gridW_lvl S K ⟨n, hn⟩ ω
  rw [hz, hw] at h
  have h2 := sub_eq_iff_eq_add.1 h
  simp only [yK, uK, dif_pos (show n + 1 < 64 ^ K + 1 by omega),
    dif_pos (show n < 64 ^ K + 1 by omega)]
  rw [show (⟨n + 1, by omega⟩ : Fin (64 ^ K + 1)) = (⟨n, hn⟩ : Fin (64 ^ K)).succ from rfl,
    show (⟨n, by omega⟩ : Fin (64 ^ K + 1)) = (⟨n, hn⟩ : Fin (64 ^ K)).castSucc from rfl, h2]
  ring

lemma uK_yK_eq_zero {n : ℕ} (hn : n ≤ j0 K) (ω : Ω) : uK S K n ω = 0 ∧ yK S K n ω = 0 := by
  induction n with
  | zero => simp [uK, yK, dX1, dY1, kickTrial1]
  | succ n ih =>
    have hlt : n < 64 ^ K := by have := j0_lt K; omega
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [uK_succ S K hlt, yK_succ S K hlt, h1, h2, clip_zero, if_neg (by omega)]
    constructor <;> ring

/-- The kick: `X̂_{j₀+1} = -√N ΔB_{j₀}`, `Ŷ_{j₀+1} = √N ΔB_{j₀}`. -/
lemma uK_yK_kick (ω : Ω) :
    uK S K (j0 K + 1) ω = -(Real.sqrt ((64 ^ K : ℕ) : ℝ) * dB S K (j0 K) ω) ∧
      yK S K (j0 K + 1) ω = Real.sqrt ((64 ^ K : ℕ) : ℝ) * dB S K (j0 K) ω := by
  obtain ⟨h1, h2⟩ := uK_yK_eq_zero S K le_rfl ω
  rw [uK_succ S K (j0_lt K), yK_succ S K (j0_lt K), h1, h2, clip_zero, if_pos rfl]
  constructor <;> ring

lemma uK_after {n : ℕ} (h1 : j0 K < n) (h2 : n < 64 ^ K) (hK : 1 ≤ K) (ω : Ω) :
    uK S K (n + 1) ω = uK S K n ω + levelWeight K n * clip (uK S K n ω) * |dB S K n ω| := by
  rw [uK_succ S K h2, if_neg (by omega), neg_zero, zero_add]
  have hm := S.levelSign_mul_increment hK (j := n) (by unfold j0 at *; omega) ω
  unfold dB
  rw [mul_comm (S.levelSign ω _) (clip _), mul_assoc, hm]
  ring

lemma clip_nonpos {x : ℝ} (h : x ≤ 0) : clip x ≤ 0 := max_le (by norm_num) (min_le_of_right_le h)

lemma clip_nonneg' {x : ℝ} (h : 0 ≤ x) : 0 ≤ clip x :=
  le_max_of_le_right (le_min zero_le_one h)

/-- After the kick, `X̂` keeps the sign of `-ΔB_{j₀}` and moves away from `0`. -/
lemma uK_sign {n : ℕ} (h1 : j0 K + 1 ≤ n) (h2 : n ≤ 64 ^ K) (hK : 1 ≤ K) (ω : Ω) :
    (0 ≤ dB S K (j0 K) ω → uK S K n ω ≤ uK S K (j0 K + 1) ω ∧ uK S K (j0 K + 1) ω ≤ 0) ∧
      (dB S K (j0 K) ω ≤ 0 → uK S K (j0 K + 1) ω ≤ uK S K n ω ∧ 0 ≤ uK S K (j0 K + 1) ω) := by
  have hk := (uK_yK_kick S K ω).1
  have hs := Real.sqrt_nonneg ((64 ^ K : ℕ) : ℝ)
  induction n, h1 using Nat.le_induction with
  | base =>
    refine ⟨fun h => ⟨le_rfl, ?_⟩, fun h => ⟨le_rfl, ?_⟩⟩
    · rw [hk]; nlinarith [mul_nonneg hs h]
    · rw [hk]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h]
  | succ n hn ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [uK_after S K (n := n) (by omega) (by omega) hK]
    have he := levelWeight_nonneg K n
    have ha := abs_nonneg (dB S K n ω)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a1, a2⟩ := ih1 h
      have := clip_nonpos (a1.trans a2)
      refine ⟨?_, a2⟩
      have : levelWeight K n * clip (uK S K n ω) * |dB S K n ω| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he this) ha
      linarith
    · obtain ⟨a1, a2⟩ := ih2 h
      have := clip_nonneg' (a2.trans a1)
      refine ⟨?_, a2⟩
      have : 0 ≤ levelWeight K n * clip (uK S K n ω) * |dB S K n ω| := by positivity
      linarith

lemma yK_formula {n : ℕ} (h1 : j0 K + 1 ≤ n) (h2 : n ≤ 64 ^ K) (ω : Ω) :
    yK S K n ω = Real.sqrt ((64 ^ K : ℕ) : ℝ) * dB S K (j0 K) ω
      - stepSize 1 (64 ^ K) * ∑ l ∈ Finset.Ico (j0 K + 1) n, uK S K l ω := by
  induction n, h1 using Nat.le_induction with
  | base => simp [(uK_yK_kick S K ω).2]
  | succ n hn ih =>
    rw [yK_succ S K (by omega), ih (by omega), if_neg (by omega), Finset.sum_Ico_succ_top hn]
    ring

/-- `|Ŷ_N - X̂_N| ≥ |X̂_N|`: after the kick, `Ŷ_N` and `-X̂_N` have the sign of `ΔB_{j₀}`. -/
lemma abs_yK_sub_uK_ge (hK : 1 ≤ K) (ω : Ω) :
    |uK S K (64 ^ K) ω| ≤ |yK S K (64 ^ K) ω - uK S K (64 ^ K) ω| := by
  have hN : j0 K + 1 ≤ 64 ^ K := j0_lt K
  have hy := yK_formula S K hN le_rfl ω
  have hτ : 0 ≤ stepSize 1 (64 ^ K) := stepSize_nonneg zero_le_one _
  have hs := Real.sqrt_nonneg ((64 ^ K : ℕ) : ℝ)
  rcases le_total 0 (dB S K (j0 K) ω) with h | h
  · have hsum : ∑ l ∈ Finset.Ico (j0 K + 1) (64 ^ K), uK S K l ω ≤ 0 :=
      Finset.sum_nonpos fun l hl => by
        obtain ⟨a1, a2⟩ := (uK_sign S K (Finset.mem_Ico.1 hl).1
          (Finset.mem_Ico.1 hl).2.le hK ω).1 h
        exact a1.trans a2
    obtain ⟨a1, a2⟩ := (uK_sign S K hN le_rfl hK ω).1 h
    rw [abs_of_nonpos (a1.trans a2), abs_of_nonneg]
    · rw [hy]; nlinarith [mul_nonneg hs h, mul_nonpos_of_nonneg_of_nonpos hτ hsum]
    · rw [hy]; nlinarith [mul_nonneg hs h, mul_nonpos_of_nonneg_of_nonpos hτ hsum,
        a1.trans a2]
  · have hsum : 0 ≤ ∑ l ∈ Finset.Ico (j0 K + 1) (64 ^ K), uK S K l ω :=
      Finset.sum_nonneg fun l hl => by
        obtain ⟨a1, a2⟩ := (uK_sign S K (Finset.mem_Ico.1 hl).1
          (Finset.mem_Ico.1 hl).2.le hK ω).2 h
        exact a2.trans a1
    obtain ⟨a1, a2⟩ := (uK_sign S K hN le_rfl hK ω).2 h
    rw [abs_of_nonneg (a2.trans a1), abs_of_nonpos]
    · rw [hy]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h, mul_nonneg hτ hsum]
    · rw [hy]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h, mul_nonneg hτ hsum, a2.trans a1]

/-- After the kick, `|X̂|` gains `e_l min(|X̂_{j₀+1}|, 1) |ΔB_l|` at each step. -/
lemma abs_uK_ge {n : ℕ} (h1 : j0 K + 1 ≤ n) (h2 : n ≤ 64 ^ K) (hK : 1 ≤ K) (ω : Ω) :
    |uK S K (j0 K + 1) ω| + ∑ l ∈ Finset.Ico (j0 K + 1) n,
        levelWeight K l * min |uK S K (j0 K + 1) ω| 1 * |dB S K l ω| ≤ |uK S K n ω| := by
  induction n, h1 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ih := ih (by omega)
    have hsum0 : 0 ≤ ∑ l ∈ Finset.Ico (j0 K + 1) n,
        levelWeight K l * min |uK S K (j0 K + 1) ω| 1 * |dB S K l ω| :=
      Finset.sum_nonneg fun l _ => by
        have := levelWeight_nonneg K l
        have : 0 ≤ min |uK S K (j0 K + 1) ω| 1 := le_min (abs_nonneg _) zero_le_one
        positivity
    have hmin : min |uK S K (j0 K + 1) ω| 1 ≤ |clip (uK S K n ω)| := by
      rw [abs_clip]; exact min_le_min_right _ (by linarith)
    rw [uK_after S K (n := n) (by omega) (by omega) hK, abs_add_clip (levelWeight_nonneg K n)
      (abs_nonneg _), Finset.sum_Ico_succ_top (by omega)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (levelWeight_nonneg K n))
      (abs_nonneg (dB S K n ω))
    linarith

/-- `∑_i |kickZ_i|² τ_N = N τ_N = 1`. -/
lemma sum_kickZ_sq :
    ∑ i : Fin (64 ^ K), ‖kickZ (64 ^ K) i‖ₑ ^ 2 * ENNReal.ofReal (stepSize 1 (64 ^ K)) = 1 := by
  set j : Fin (64 ^ K) := ⟨j0 K, j0_lt K⟩
  rw [Finset.sum_eq_single j]
  · rw [kickZ_lvl, if_pos rfl, enorm_smul, ← ofReal_norm E00, norm_E00, ENNReal.ofReal_one,
      mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), stepSize, mul_one_div_cancel (by positivity),
      ENNReal.ofReal_one]
  · intro i _ hi
    rw [kickZ_lvl, if_neg fun h => hi (Fin.ext h)]
    simp
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The terminal loss of the Deep BSDE output of level `K = K' + 1` is at least
`(2^{K'-1} 𝔼 min(|G|, 1) 𝔼|G|)²`. -/
lemma terminalLoss1_ge (K' : ℕ) :
    (ENNReal.ofReal (2 ^ K' / 2) * gaussMin * gaussAbs) ^ 2
      ≤ terminalLoss P 1 (64 ^ (K' + 1)) 0 (clipGen S) (S.gridW 1 (64 ^ (K' + 1)))
        (kickTrial1 (64 ^ (K' + 1))) := by
  have hK : 1 ≤ K' + 1 := by omega
  have hidx := (window_index K' 0 (by positivity)).2.1
  have hpt : ∀ ω, ∑ i ∈ Finset.range (8 * 32 ^ K'),
      ENNReal.ofReal (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1)
      * ENNReal.ofReal (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)
      ≤ ENNReal.ofReal |uK S (K' + 1) (64 ^ (K' + 1)) ω| := fun ω => by
    have hm : 0 ≤ min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1 := le_min (abs_nonneg _) zero_le_one
    have hw := window_sum_le_gen K'
      (fun l => min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1 * |dB S (K' + 1) l ω|)
      fun l => mul_nonneg hm (abs_nonneg _)
    have hv := abs_uK_ge S (K' + 1) (n := 64 ^ (K' + 1)) (by omega) le_rfl hK ω
    have hsub : ∑ l ∈ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1),
        levelWeight (K' + 1) l * min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
          * |dB S (K' + 1) l ω|
        ≤ ∑ l ∈ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1)),
        levelWeight (K' + 1) l * min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
          * |dB S (K' + 1) l ω| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun l _ _ => by have := levelWeight_nonneg (K' + 1) l; positivity
    have hA := (lvlAmp_pos (K' + 1)).le
    calc _ = ∑ i ∈ Finset.range (8 * 32 ^ K'), ENNReal.ofReal
          (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
            * (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)) :=
          Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul hm).symm
      _ = ENNReal.ofReal (∑ i ∈ Finset.range (8 * 32 ^ K'),
          min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
            * (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : ∑ i ∈ Finset.range (8 * 32 ^ K'),
              min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                * (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)
              = ∑ i ∈ Finset.range (8 * 32 ^ K'), lvlAmp (K' + 1)
                * (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                  * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|) :=
            Finset.sum_congr rfl fun i _ => by ring
          have e2 : ∑ l ∈ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1),
              levelWeight (K' + 1) l * (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                * |dB S (K' + 1) l ω|)
              = ∑ l ∈ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1),
                levelWeight (K' + 1) l * min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                  * |dB S (K' + 1) l ω| :=
            Finset.sum_congr rfl fun l _ => by ring
          rw [e1]
          rw [e2] at hw
          linarith [abs_nonneg (uK S (K' + 1) (j0 (K' + 1) + 1) ω)]
  have hN := lvlN_pos (K' + 1)
  have hs : (0 : ℝ) ≤ (j0 (K' + 1) : ℝ) / lvlN (K' + 1) := by positivity
  have hst : (j0 (K' + 1) : ℝ) / lvlN (K' + 1) < (j0 (K' + 1) + 1) / lvlN (K' + 1) := by
    rw [div_lt_div_iff_of_pos_right hN]; linarith
  have hFeq : (fun ω => ENNReal.ofReal (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1))
      = fun ω => ENNReal.ofReal (min (|S.B ((j0 (K' + 1) + 1) / lvlN (K' + 1)) ω
        - S.B (j0 (K' + 1) / lvlN (K' + 1)) ω|
          / Real.sqrt ((j0 (K' + 1) + 1) / lvlN (K' + 1) - j0 (K' + 1) / lvlN (K' + 1))) 1) := by
    funext ω
    rw [(uK_yK_kick S (K' + 1) ω).1, abs_neg, sqrt_lvlN_mul,
      show ((j0 (K' + 1) : ℝ) + 1) / lvlN (K' + 1)
      - j0 (K' + 1) / lvlN (K' + 1) = 1 / lvlN (K' + 1) by ring]
    rfl
  have hF : Measurable[S.filtration ((j0 (K' + 1) + 1 : ℕ) / lvlN (K' + 1))]
      (fun ω => ENNReal.ofReal (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1)) := by
    have hcast : ((j0 (K' + 1) + 1 : ℕ) : ℝ) = (j0 (K' + 1) : ℝ) + 1 := by push_cast; ring
    rw [hFeq, hcast]
    exact ENNReal.measurable_ofReal.comp (((measurable_abs.comp
      ((measurable_B_filtration S le_rfl).sub (measurable_B_filtration S hst.le))).div_const
        _).min measurable_const)
  have hFint : ∫⁻ ω, ENNReal.ofReal (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1) ∂P = gaussMin := by
    rw [hFeq]; exact S.lintegral_min_increment hs hst
  have hg : Measurable fun ω => ∑ i ∈ Finset.range (8 * 32 ^ K'),
      ENNReal.ofReal (min |uK S (K' + 1) (j0 (K' + 1) + 1) ω| 1)
      * ENNReal.ofReal (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|) :=
    Finset.measurable_sum _ fun i _ => (hF.mono (S.filtration.le _) le_rfl).mul
      (ENNReal.measurable_ofReal.comp ((measurable_abs.comp ((S.measurable_B _).sub
        (S.measurable_B _))).const_mul _))
  have hwin := lintegral_window S K' hF
  rw [hFint] at hwin
  have h2 := lintegral_sq_le P hg.aemeasurable
  rw [measure_univ, one_mul, hwin] at h2
  refine h2.trans (lintegral_mono fun ω => ?_)
  refine pow_le_pow_left₀ bot_le ((hpt ω).trans ?_) 2
  have hv := abs_yK_sub_uK_ge S (K' + 1) hK ω
  have := abs_coord_le (deepY P 1 (64 ^ (K' + 1)) 0 (clipGen S) (S.gridW 1 (64 ^ (K' + 1)))
      (kickTrial1 (64 ^ (K' + 1))) (Fin.last (64 ^ (K' + 1))) ω
    - (clipGen S).g ω (deepX P 1 (64 ^ (K' + 1)) 0 (clipGen S) (S.gridW 1 (64 ^ (K' + 1)))
      (kickTrial1 (64 ^ (K' + 1))) (Fin.last (64 ^ (K' + 1))) ω)
      (law P (deepX P 1 (64 ^ (K' + 1)) 0 (clipGen S) (S.gridW 1 (64 ^ (K' + 1)))
        (kickTrial1 (64 ^ (K' + 1))) (Fin.last (64 ^ (K' + 1))))))
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (hv.trans (le_trans (le_of_eq ?_) this))
  simp [uK, yK, clipGrowth]
  rfl

end Loss

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, as printed,
fails on the completed Wiener space with its augmented filtration. For `clipGen S` (with (H.1),
(H.2) and the zero solution of (1.1)) and the trial families `y₀ = 0`, `z_i = √N 1{i = j₀}`
(one trial on each grid), the estimator of the Deep BSDE output on `π_{N_K}` is at least its
terminal loss `(2^{K-2} 𝔼 min(|G|, 1) 𝔼|G|)²`, while the right side is at most `17 C`. -/
theorem rmk43_loss_admissible : ¬ PaperSpec.rmk43_loss := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S 0
    (clipGen S) 1 1 0 (3 / 4) 2 (clipGen_assumptionH1 S) levelModulus (clipGen_timeRegularity S)
    kickY1 kickZs1 kickFamily1_admissible kickFamily1_linearGrowth _ _ _ (clipGen_solves S)
  obtain ⟨K', hN₀, hbig⟩ := exists_level gaussMin_mul_gaussAbs_pos C N₀
  have key := (hall (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) hN₀).2
  have hlow : (ENNReal.ofReal (2 ^ K' / 2) * gaussMin * gaussAbs) ^ 2
      ≤ ⨅ c ∈ trialFamily (kickY1 (64 ^ (K' + 1))) (kickZs1 (64 ^ (K' + 1))),
          estimator P 1 (64 ^ (K' + 1)) 0 (clipGen S) (S.gridW 1 (64 ^ (K' + 1)))
            (deepTuple P 1 (64 ^ (K' + 1)) 0 (clipGen S) (S.gridW 1 (64 ^ (K' + 1))) c) := by
    refine le_iInf₂ fun c hc => ?_
    rw [eq_kickTrial1 hc]
    refine (terminalLoss1_ge S K').trans ?_
    unfold estimator
    exact le_add_right (le_add_right (le_add_left le_rfl))
  have hinf : (⨅ c ∈ trialFamily (kickY1 (64 ^ (K' + 1))) (kickZs1 (64 ^ (K' + 1))),
      (meanSq P (fun ω => deepY P 1 (64 ^ (K' + 1)) 0 (clipGen S) (S.gridW 1 (64 ^ (K' + 1))) c 0 ω
          - (fun _ _ => (0 : Vec 1)) 0 ω)
        + ∑ i : Fin (64 ^ (K' + 1)), meanSq P (fun ω => deepZ P 1 (64 ^ (K' + 1)) 0 (clipGen S)
            (S.gridW 1 (64 ^ (K' + 1))) c i ω
            - zBar P S.filtration 1 (64 ^ (K' + 1)) (fun _ _ => (0 : Mat 1 1)) i ω)
          * ENNReal.ofReal (stepSize 1 (64 ^ (K' + 1))))) ≤ 1 := by
    refine (iInf₂_le (kickTrial1 _) (kickTrial1_mem _)).trans (le_of_eq ?_)
    have hz : ∀ i, zBar P S.filtration 1 (64 ^ (K' + 1)) (fun _ _ => (0 : Mat 1 1)) i = 0 :=
      fun i => zBar_zero S.filtration 1 _ i
    simp only [hz, Pi.zero_apply, sub_zero]
    rw [← sum_kickZ_sq (K' + 1)]
    have h0 : (meanSq P fun ω => deepY P 1 (64 ^ (K' + 1)) 0 (clipGen S)
        (S.gridW 1 (64 ^ (K' + 1))) (kickTrial1 (64 ^ (K' + 1))) 0 ω) = 0 := by
      simp [meanSq, kickTrial1]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∫⁻ _ : Ω, ‖kickZ (64 ^ (K' + 1)) i‖ₑ ^ 2 ∂P) * _ = _
    rw [lintegral_const, measure_univ, mul_one]
  have hup := key.trans (rhs_le C _ _ (by simp [pathRegularity, zBar_zero, meanSq]) hinf _)
  rw [← mul_assoc] at hbig
  exact absurd (hbig.trans_le (hlow.trans hup)) (lt_irrefl _)

/-- The coefficients of `clipGen S` are not adapted: `σ(·, 33/64, x = 1, y = z = 0, δ₀)` is
`sgn⁺(B_{34/64} - B_{33/64}) / 2`, which no function measurable for `𝔽_{33/64}` equals almost
surely. -/
theorem not_clipGen_isAdapted {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : BrownianSetting P 1) :
    ¬ (clipGen S).IsAdapted S.filtration 1 := by
  intro h
  set t : ℝ := 33 / 64
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have hm := (h.σ t ht (Measure.dirac 0) dirac_zero_mem_P2).comp
    (measurable_prodMk_right (m := S.filtration t)
      (y := Triple.mk (EuclideanSpace.single 0 1) 0 0))
  have hF := (BrownianSetting.measurable_coord_of_stronglyMeasurable'' hm.stronglyMeasurable
    (0, 0)).const_mul 2
  refine S.not_aeEq_incSign (s := t) (t := 34 / 64) (u := t) (by norm_num [t]) (by norm_num [t])
    le_rfl hF (ae_of_all _ fun ω => ?_)
  simp only [Function.comp, clipGrowth, Triple.x_mk, Triple.z_mk, PiLp.single_apply, if_true,
    clip_of_one_le le_rfl, mul_one, neg_zero, zero_add, PiLp.smul_apply, smul_eq_mul,
    Mat.identity, Mat.ofMatrix_apply, Matrix.one_apply_eq, t, levelSign_33]
  ring

/-- The counterexample of `rmk43_loss_admissible` lies in the paper's class: on the setting of
`section4_printed_setting`, the coefficients of `clipGen S` are measurable jointly in
`(ω, t, θ, μ)`, satisfy (H.1) with the initial value `0` and (H.2), and are not adapted, and the
zero triple solves (1.1). -/
theorem section4_printed_loss_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧ S.filtration.IsRightContinuous ∧ S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (clipGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (clipGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (clipGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => (clipGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 0 (clipGen S) 1 1 0 (3 / 4) 2 ∧
      TimeRegularity P 1 (clipGen S) levelModulus ∧
      SolvesMVFBSDE S 1 0 (clipGen S) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
      ¬ (clipGen S).IsAdapted S.filtration 1 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    clipGrowth_jointlyMeasurable S.measurable_levelSign_uncurry, clipGen_assumptionH1 S,
    clipGen_timeRegularity S, clipGen_solves S, not_clipGen_isAdapted S⟩

end MVFBSDE.Acceptance
