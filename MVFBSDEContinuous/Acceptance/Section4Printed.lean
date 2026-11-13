/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4
import MVFBSDEContinuous.Acceptance.Section4Refutations
import MVFBSDEContinuous.Acceptance.Section4Witnesses
import MVFBSDEContinuous.Examples.LevelSign
import MVFBSDEContinuous.Examples.HiddenGrowth
import MVFBSDEContinuous.Examples.BrownianTerminal
import MVFBSDEContinuous.Acceptance.PrintedRefutations

/-!
# The printed a posteriori bounds of Section 4 without adaptedness, refuted

On the completed Wiener space with the augmented Brownian filtration, the generator
`hiddenGrowth c` with the field `c = S.levelSign` (`Examples/LevelSign.lean`) satisfies (H.1)
with the initial value `0`, `G = (1 0)`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 3`, and (H.2) with the
modulus `levelModulus`; the zero triple solves (1.1), and its path regularity is `0`. The field
is bounded by `1/2`, continuous in time with a deterministic modulus, and on the grid `π_N`,
`N = N_K = 64^K`, it reads the sign of the increment of the current step at the odd grid times of
the window `[1 - 2^{-K}, 1 - 2^{-K-1})`, with the amplitude `2^{-K}`, and vanishes at the later
grid times. So the second forward component, which (H.1)(1) does not see, gains the drift
`2^{-K} 𝔼|ΔB_j| = 2^{-K} √τ_N 𝔼|G|` at each of `2^{5K-2}` steps, `2^{K-2} 𝔼|G|` in all, while
nothing on the right side of the printed bounds grows.

* `efficient_T_admissible`: Theorem 4.2, `ERR ≤ C (ω̄(τ)² + R_π + ℰ_π)`, fails for the adapted
  triple that jumps to `1` at the start of the window and then follows the drift exactly: its
  estimator is at most `1`, its error at least `(2^{K-2} 𝔼|G|)²`.
* `a_posterior_conts_errGrid_admissible`: the same triple, with `ERR_π`.
* `deep_bsde_admissible`, `deep_bsde_constant_dependence_admissible`: Corollary 4.3 and its
  constant. The trial functions `y₀ = 0`, `z_i = √N 1{i = j₀}` kick the hidden component by
  `√N ΔB_{j₀}` at the start of the window; the terminal loss is `1`, the error at least
  `(2^{K-2} 𝔼 min(|G|, 1) 𝔼|G|)²`.
* `rmk43_euler_admissible`: Remark 4.3's stability of the Euler scheme, for the same output
  against the zero solution of (2.1), whose right side is `C ∑_i 𝔼|Ẑ_i|² τ_N = C`.
* `section4_printed_setting`: the instance lies in the paper's class.

Remark 4.3's bound of the terminal loss needs a forward component that `g` sees; it is refuted
with a one-dimensional generator in `Section4PrintedLoss.lean`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The zero triple -/

lemma tripleMk_zero {n m d : ℕ} : Triple.mk (0 : Vec n) (0 : Vec m) (0 : Mat m d) = 0 := by
  ext i
  rcases i with i | i | i <;> simp [Triple.mk]

/-- The zero triple solves (1.1) with the initial value `0` for every generator whose
coefficients vanish at the origin. -/
lemma solves_zero_of_vanish {n m d : ℕ} (S : BrownianSetting P d) (T : ℝ)
    (gen : Generator Ω n m d)
    (hb : ∀ ω s μ, gen.b ω s 0 μ = 0) (hσ : ∀ ω s μ, gen.σ ω s 0 μ = 0)
    (hf : ∀ ω s μ, gen.f ω s 0 μ = 0) (hg : ∀ ω ν, gen.g ω 0 ν = 0) :
    SolvesMVFBSDE S T 0 gen (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  have htp : ∀ s ω, tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec n))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec m))
      (fun (_ : ℝ) (_ : Ω) => (0 : Mat m d)) s ω = 0 := fun s ω => tripleMk_zero
  have hσ0 : (fun s ω => gen.σ ω s
      (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec n))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec m))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat m d)) s ω)
      (law P (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec n))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec m))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat m d)) s))) = fun _ _ => 0 := by
    funext s ω; rw [htp, hσ]
  have hσmem : IsItoIntegrand P S.filtration T fun s ω => gen.σ ω s
      (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec n))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec m))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat m d)) s ω)
      (law P (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec n))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec m))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat m d)) s)) := by
    rw [hσ0]; exact isItoIntegrand_zero _ _
  refine
    { X_mem := inM2_zero _ _
      Y_mem := inM2_zero _ _
      Z_mem := isItoIntegrand_zero _ _
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => by simp only [htp, hb]; exact integrableOn_zero
      f_integrable := ae_of_all _ fun ω => by simp only [htp, hf]; exact integrableOn_zero
      forward := fun t _ => ?_
      backward := fun t _ => ?_ }
  · filter_upwards [itoIntegral_ae_zero S hσmem (fun s ω => congrFun (congrFun hσ0 s) ω) t]
      with ω hω
    rw [hω]
    simp [htp, hb]
  · filter_upwards [itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T)
        (fun _ _ => rfl) t,
      itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T) (fun _ _ => rfl) T]
      with ω hω hωT
    rw [hω, hωT]
    simp [htp, hf, hg]

omit [IsProbabilityMeasure P] in
/-- The zero tuple solves (2.1) with the initial value `0` for every generator whose coefficients
vanish at the origin. -/
lemma zero_solvesScheme_of_vanish {n m d N : ℕ} (T : ℝ) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d)
    (hb : ∀ ω s μ, gen.b ω s 0 μ = 0) (hσ : ∀ ω s μ, gen.σ ω s 0 μ = 0)
    (hf : ∀ ω s μ, gen.f ω s 0 μ = 0) (hg : ∀ ω ν, gen.g ω 0 ν = 0) :
    SolvesScheme P T N 0 gen W 0 where
  forward i := ae_of_all _ fun ω => by
    have h0 : (0 : Tuple Ω n m d N).Θ i ω = 0 := tripleMk_zero
    rw [h0, hb, hσ]
    simp [increment]
  backward i := ae_of_all _ fun ω => by
    have h0 : (0 : Tuple Ω n m d N).Θ i ω = 0 := tripleMk_zero
    rw [h0, hf]
    simp [increment]
  initial := ae_of_all _ fun ω => rfl
  terminal := ae_of_all _ fun ω => (hg ω _).symm

/-! ### The instance -/

section Instance

variable (S : BrownianSetting P 1)

/-- The generator of the counterexamples: `hiddenGrowth` with the field `S.levelSign`. -/
abbrev levelGen : Generator Ω 2 1 1 := hiddenGrowth S.levelSign

lemma abs_levelSign_le_one (ω : Ω) (t : ℝ) : |S.levelSign ω t| ≤ 1 :=
  (S.abs_levelSign_le ω t).trans (by norm_num)

/-- `levelGen S` satisfies (H.1) with the initial value `0`, `G = (1 0)`, `α = 0`, `β₁ = 1`,
`β₂ = 0`, `L = 3`. -/
theorem levelGen_assumptionH1 :
    AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 :=
  hiddenGrowth_assumptionH1 S.measurable_levelSign (abs_levelSign_le_one S) P _ 1

/-- `levelGen S` satisfies (H.2) with the modulus `levelModulus`. -/
theorem levelGen_timeRegularity : TimeRegularity P 1 (levelGen S) levelModulus :=
  hiddenGrowth_timeRegularity levelModulus_mono levelModulus_zero
    levelModulus_continuousAt_zero (fun ω t s => S.ofReal_abs_levelSign_sub_le ω t s) P 1

lemma leftMul_hgGt_zero : Mat.leftMul hgG.transpose (0 : Mat 1 1) = 0 := by
  rw [← Mat.leftMulL_apply, map_zero]

lemma levelGen_b_zero (ω : Ω) (s : ℝ) (μ : Measure (Triple 2 1 1)) :
    (levelGen S).b ω s 0 μ = 0 := by
  simp [hiddenGrowth]

lemma levelGen_σ_zero (ω : Ω) (s : ℝ) (μ : Measure (Triple 2 1 1)) :
    (levelGen S).σ ω s 0 μ = 0 := by
  simp [hiddenGrowth, clip_zero, leftMul_hgGt_zero]

/-- The zero triple solves (1.1) for `levelGen S` with the initial value `0`. -/
theorem levelGen_solves :
    SolvesMVFBSDE S 1 0 (levelGen S) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
  solves_zero_of_vanish S 1 _ (levelGen_b_zero S) (levelGen_σ_zero S) (fun _ _ _ => rfl)
    (fun _ _ => rfl)

lemma pathRegularity_zero' (N : ℕ) :
    pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 2)) (fun _ _ => (0 : Vec 1))
      (fun _ _ => (0 : Mat 1 1)) = 0 := by
  simp [pathRegularity, zBar_zero, meanSq]

end Instance

/-! ### The grid of level `K` -/

/-- The first grid index `N_K ℓ_K = 64^K - 32^K` of the window of level `K` on `π_{N_K}`. -/
def j0 (K : ℕ) : ℕ := 64 ^ K - 32 ^ K

/-- The second unit vector of `ℝ²`. -/
def e2 : Vec 2 := EuclideanSpace.single 1 1

lemma lvlN_cast (K : ℕ) : (((64 ^ K : ℕ) : ℝ)) = lvlN K := by simp [lvlN]

lemma gridTime_lvl (K j : ℕ) : gridTime 1 (64 ^ K) j = j / lvlN K := by
  rw [gridTime_one_eq_div, lvlN_cast]

section Grid

variable (S : BrownianSetting P 1)

/-- The increment `B_{t_{l+1}} - B_{t_l}` of `π_{N_K}`. -/
def dB (K l : ℕ) (ω : Ω) : ℝ := S.B ((l + 1) / lvlN K) ω - S.B (l / lvlN K) ω

lemma increment_gridW_lvl (K : ℕ) (i : Fin (64 ^ K)) (ω : Ω) :
    increment (S.gridW 1 (64 ^ K)) i ω 0 = dB S K i ω := by
  simp only [increment_apply, BrownianSetting.gridW, PiLp.sub_apply, BrownianSetting.W_apply,
    dB, gridTime_lvl, Fin.val_succ, Fin.val_castSucc]
  push_cast
  rfl

/-- The second component of the triple of `efficient_T_admissible`: `0` up to `j₀`, then
`1 + ∑_{j₀ < l < i} e_l |ΔB_l|`. -/
def hx (K i : ℕ) (ω : Ω) : ℝ :=
  if i ≤ j0 K then 0 else 1 + ∑ l ∈ Finset.Ico (j0 K + 1) i, levelWeight K l * |dB S K l ω|

lemma hx_nonneg (K i : ℕ) (ω : Ω) : 0 ≤ hx S K i ω := by
  unfold hx
  split_ifs
  · exact le_rfl
  · have := Finset.sum_nonneg fun l (_ : l ∈ Finset.Ico (j0 K + 1) i) =>
      mul_nonneg (levelWeight_nonneg K l) (abs_nonneg (dB S K l ω))
    linarith

lemma one_le_hx {K i : ℕ} (h : j0 K < i) (ω : Ω) : 1 ≤ hx S K i ω := by
  unfold hx
  rw [if_neg (by omega)]
  have := Finset.sum_nonneg fun l (_ : l ∈ Finset.Ico (j0 K + 1) i) =>
    mul_nonneg (levelWeight_nonneg K l) (abs_nonneg (dB S K l ω))
  linarith

lemma clip_of_one_le {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  unfold clip; rw [min_eq_left h]; norm_num

/-- The step of the triple: `hx_{j+1} - hx_j - c(t_j) κ(hx_j) ΔB_j` is `1` at `j = j₀` and `0`
elsewhere. -/
lemma hx_step {K : ℕ} (hK : 1 ≤ K) (j : ℕ) (ω : Ω) :
    hx S K (j + 1) ω - hx S K j ω - S.levelSign ω (j / lvlN K) * clip (hx S K j ω) * dB S K j ω
      = if j = j0 K then 1 else 0 := by
  rcases lt_trichotomy j (j0 K) with hj | hj | hj
  · have h1 : hx S K (j + 1) ω = 0 := by unfold hx; rw [if_pos (by omega)]
    have h2 : hx S K j ω = 0 := by unfold hx; rw [if_pos hj.le]
    rw [h1, h2, clip_zero, if_neg hj.ne]; ring
  · subst hj
    have h1 : hx S K (j0 K + 1) ω = 1 := by unfold hx; rw [if_neg (by omega)]; simp
    have h2 : hx S K (j0 K) ω = 0 := by unfold hx; rw [if_pos le_rfl]
    rw [h1, h2, clip_zero, if_pos rfl]; ring
  · have h1 : hx S K (j + 1) ω = hx S K j ω + levelWeight K j * |dB S K j ω| := by
      unfold hx
      rw [if_neg (by omega), if_neg (by omega), Finset.sum_Ico_succ_top (by omega)]
      ring
    have hmul := S.levelSign_mul_increment hK (j := j) (by unfold j0 at hj; omega) ω
    rw [h1, clip_of_one_le (one_le_hx S hj ω), if_neg hj.ne', mul_one, mul_comm _ (dB S K j ω)]
    unfold dB at hmul ⊢
    rw [mul_comm (S.B _ ω - _), hmul]
    ring

end Grid

section Triple

variable (S : BrownianSetting P 1)

lemma measurable_B_filtration {t u : ℝ} (h : t ≤ u) : Measurable[S.filtration u] (S.B t) :=
  ((S.isBrownianFiltration 0).measurable t).mono (S.filtration.mono h) le_rfl

lemma memLp_dB (K l : ℕ) : MemLp (dB S K l) 2 P := S.memLp_increment 0 _ _

lemma div_lvlN_le {K a b : ℕ} (h : a ≤ b) : (a : ℝ) / lvlN K ≤ b / lvlN K :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (lvlN_pos K).le

lemma measurable_hx (K i : ℕ) : Measurable[S.filtration (i / lvlN K)] (hx S K i) := by
  unfold hx
  split_ifs with h
  · exact measurable_const
  · refine Measurable.const_add (Finset.measurable_sum _ fun l hl => ?_) _
    have hl' : l + 1 ≤ i := (Finset.mem_Ico.1 hl).2
    have h1 : ((l : ℝ) + 1) / lvlN K ≤ i / lvlN K := by
      have := div_lvlN_le (K := K) hl'; push_cast at this; exact this
    have h2 : (l : ℝ) / lvlN K ≤ i / lvlN K := div_lvlN_le (K := K) (by omega)
    exact (measurable_abs.comp ((measurable_B_filtration S h1).sub
      (measurable_B_filtration S h2))).const_mul _

lemma memLp_hx (K i : ℕ) : MemLp (hx S K i) 2 P := by
  unfold hx
  split_ifs with h
  · exact memLp_const _
  · have hs : MemLp (fun ω => ∑ l ∈ Finset.Ico (j0 K + 1) i, levelWeight K l * |dB S K l ω|) 2 P :=
      memLp_finsetSum (f := fun l ω => levelWeight K l * |dB S K l ω|) _
        fun l _ => ((memLp_dB S K l).abs).const_mul _
    exact (memLp_const (1 : ℝ)).add hs

/-- The forward component of the triple: `X̂_i = (0, hx_i)`. -/
def tripX (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 2 := fun i ω => hx S K i ω • e2

/-- The triple `(X̂, 0, 0)` lies in `𝒮_N^0` for `N = N_K`. -/
lemma tripX_inSN0 (K : ℕ) :
    InSN0 P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))
      (Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))) := by
  have hc : ∀ {k : ℕ} {E : Type} [NormedAddCommGroup E] (U : Fin k → E),
      GridAdaptedL2 P S.filtration 1 (64 ^ K) (fun i (_ : Ω) => U i) :=
    fun U i => ⟨stronglyMeasurable_const, memLp_const (U i)⟩
  have h0 := MVFBSDE.zero_inSN (n := 2) (m := 1) (d := 1) P S.filtration 1 (64 ^ K)
    (S.gridW 1 (64 ^ K))
  refine ⟨⟨fun i => ⟨?_, ?_⟩, hc (fun _ => 0), hc (fun _ => 0), h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩, fun _ => ae_of_all _ fun _ => rfl⟩
  · rw [gridTime_lvl]
    exact ((measurable_hx S K i).smul_const e2).stronglyMeasurable
  · exact (memLp_top_const e2).smul (memLp_hx S K i)

end Triple

section Estimator

variable (S : BrownianSetting P 1)

lemma meanSq_fun_const {E : Type} [NormedAddCommGroup E] (a : E) :
    (meanSq P fun _ : Ω => a) = ‖a‖ₑ ^ 2 := by
  simp [meanSq]

lemma mulVec_smul_hgE (a : ℝ) (w : Vec 1) : Mat.mulVec (a • hgE) w = (a * w 0) • e2 := by
  ext k
  fin_cases k <;> simp [Mat.mulVec_apply, hgE, e2]

lemma e2_one : e2 1 = 1 := by simp [e2]

lemma levelGen_b_y0 (ω : Ω) (t : ℝ) (x : Vec 2) (μ : Measure (Triple 2 1 1)) :
    (levelGen S).b ω t (Triple.mk x 0 0) μ = 0 := by
  simp [hiddenGrowth, Triple.y_mk]

lemma levelGen_σ_y0 (ω : Ω) (t : ℝ) (x : Vec 2) (μ : Measure (Triple 2 1 1)) :
    (levelGen S).σ ω t (Triple.mk x 0 0) μ = (S.levelSign ω t * clip (x 1)) • hgE := by
  simp [hiddenGrowth, Triple.x_mk, Triple.z_mk, leftMul_hgGt_zero]

/-- The estimator of the triple `(X̂, 0, 0)` on `π_{N_K}` is at most `1`. -/
lemma estimator_tripX_le {K : ℕ} (hK : 1 ≤ K) :
    estimator P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K))
      (Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)) ≤ 1 := by
  unfold estimator
  have hX0 : ∀ ω, tripX S K 0 ω = 0 := fun ω => by
    simp [tripX, hx]
  have hres : ∀ (i : Fin (64 ^ K)) (ω : Ω),
      tripX S K i.succ ω - tripX S K 0 ω
        - ∑ j ∈ Finset.Iic i, (stepSize 1 (64 ^ K) • (levelGen S).b ω (gridTime 1 (64 ^ K) j)
            ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j ω)
            (law P ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j))
          + Mat.mulVec ((levelGen S).σ ω (gridTime 1 (64 ^ K) j)
            ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j ω)
            (law P ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j)))
            (increment (S.gridW 1 (64 ^ K)) j ω))
      = (∑ j ∈ Finset.Iic i, if (j : ℕ) = j0 K then (1 : ℝ) else 0) • e2 := by
    intro i ω
    rw [← Fin.sum_Iic_sub i (fun k => tripX S K k ω), ← Finset.sum_sub_distrib,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Tuple.Θ, Tuple.ofTriple, levelGen_b_y0, levelGen_σ_y0, smul_zero, zero_add,
      mulVec_smul_hgE, increment_gridW_lvl, tripX, ← sub_smul, gridTime_lvl]
    rw [PiLp.smul_apply, e2_one, smul_eq_mul, mul_one, Fin.val_succ, Fin.val_castSucc,
      ← hx_step S hK j ω]
  have hcnt : ∀ i : Fin (64 ^ K),
      (∑ j ∈ Finset.Iic i, if (j : ℕ) = j0 K then (1 : ℝ) else 0) ≤ 1 := by
    intro i
    rw [Finset.sum_boole]
    have : (Finset.filter (fun j : Fin (64 ^ K) => (j : ℕ) = j0 K) (Finset.Iic i)).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => Fin.ext ((Finset.mem_filter.1 ha).2.trans
        (Finset.mem_filter.1 hb).2.symm)
    exact_mod_cast this
  have hnn : ∀ i : Fin (64 ^ K),
      0 ≤ (∑ j ∈ Finset.Iic i, if (j : ℕ) = j0 K then (1 : ℝ) else 0) :=
    fun i => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have h3 : (⨆ i : Fin (64 ^ K), meanSq P fun ω => tripX S K i.succ ω - tripX S K 0 ω
      - ∑ j ∈ Finset.Iic i, (stepSize 1 (64 ^ K) • (levelGen S).b ω (gridTime 1 (64 ^ K) j)
          ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j ω)
          (law P ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j))
        + Mat.mulVec ((levelGen S).σ ω (gridTime 1 (64 ^ K) j)
          ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j ω)
          (law P ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j)))
          (increment (S.gridW 1 (64 ^ K)) j ω))) ≤ 1 := by
    refine iSup_le fun i => ?_
    simp only [hres, meanSq_fun_const, enorm_smul, e2]
    rw [← ofReal_norm, ← ofReal_norm, PiLp.norm_single, norm_one, ENNReal.ofReal_one, mul_one,
      Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sq_abs]
    nlinarith [hcnt i, hnn i]
  have h4 : ∀ (i : Fin (64 ^ K)) (ω : Ω),
      (Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))).Y i.succ ω
      - (Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))).Y 0 ω
      + ∑ j ∈ Finset.Iic i, (stepSize 1 (64 ^ K) • (levelGen S).f ω (gridTime 1 (64 ^ K) j)
          ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j ω)
          (law P ((Tuple.ofTriple (tripX S K) (fun _ _ => 0) (fun _ _ => 0)).Θ j))
        - Mat.mulVec ((Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1))
          (fun _ _ => (0 : Mat 1 1))).Z j ω) (increment (S.gridW 1 (64 ^ K)) j ω))
      - (Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))).M
          i.succ ω = 0 := by
    intro i ω
    have hmv : ∀ w : Vec 1, Mat.mulVec (0 : Mat 1 1) w = 0 := fun w => by
      ext k; simp
    simp [Tuple.ofTriple, hiddenGrowth, hmv]
  simp only [h4]
  have e1 : (meanSq P fun ω => (Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1))
      (fun _ _ => (0 : Mat 1 1))).X 0 ω - (0 : Ω → Vec 2) ω) = 0 := by
    simp [Tuple.ofTriple, hX0, meanSq]
  have e2' : (meanSq P fun ω => (Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1))
      (fun _ _ => (0 : Mat 1 1))).Y (Fin.last (64 ^ K)) ω
      - (levelGen S).g ω ((Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1))
        (fun _ _ => (0 : Mat 1 1))).X (Fin.last (64 ^ K)) ω)
        (law P ((Tuple.ofTriple (tripX S K) (fun _ _ => (0 : Vec 1))
          (fun _ _ => (0 : Mat 1 1))).X (Fin.last (64 ^ K))))) = 0 := by
    simp [Tuple.ofTriple, hiddenGrowth, meanSq]
  have e4 : (⨆ _ : Fin (64 ^ K), meanSq P fun _ : Ω => (0 : Vec 1)) = 0 := by
    simp [meanSq]
  rw [e1, e2', e4, zero_add, zero_add, add_zero]
  exact h3

end Estimator

section Lower

variable (S : BrownianSetting P 1)

/-- The odd grid indices `j₀ + 2i + 1`, `i < 8 · 32^{K'}`, of the window of level `K' + 1` lie
before `N - 1` and carry the weight `2^{-K}`. -/
lemma window_index (K' i : ℕ) (hi : i < 8 * 32 ^ K') :
    j0 (K' + 1) + 1 ≤ j0 (K' + 1) + 2 * i + 1 ∧ j0 (K' + 1) + 2 * i + 1 < 64 ^ (K' + 1) - 1 ∧
      levelWeight (K' + 1) (j0 (K' + 1) + 2 * i + 1) = lvlAmp (K' + 1) := by
  have hab : 32 ^ K' ≤ 64 ^ K' := Nat.pow_le_pow_left (by norm_num) K'
  have hb : 1 ≤ 32 ^ K' := Nat.one_le_pow _ _ (by norm_num)
  have e64 : 64 ^ (K' + 1) = 64 * 64 ^ K' := by ring
  have e32 : 32 ^ (K' + 1) = 32 * 32 ^ K' := by ring
  unfold j0
  rw [e64, e32]
  refine ⟨by omega, by omega, ?_⟩
  unfold levelWeight
  rw [e64, e32, if_pos ⟨by omega, ⟨32 * 64 ^ K' - 16 * 32 ^ K' + i, by omega⟩⟩]

lemma window_sum_le_gen (K' : ℕ) (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) :
    ∑ i ∈ Finset.range (8 * 32 ^ K'), lvlAmp (K' + 1) * g (j0 (K' + 1) + 2 * i + 1)
      ≤ ∑ l ∈ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1), levelWeight (K' + 1) l * g l := by
  have hinj : Set.InjOn (fun i => j0 (K' + 1) + 2 * i + 1) (Finset.range (8 * 32 ^ K')) :=
    fun a _ b _ h => by simp only at h; omega
  have hsub : (Finset.range (8 * 32 ^ K')).image (fun i => j0 (K' + 1) + 2 * i + 1)
      ⊆ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1) := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
    have := window_index K' i (Finset.mem_range.1 hi)
    exact Finset.mem_Ico.2 ⟨this.1, this.2.1⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun l => levelWeight (K' + 1) l * g l)
    (fun l _ _ => mul_nonneg (levelWeight_nonneg _ _) (hg l))
  rw [Finset.sum_image hinj] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h1
  rw [(window_index K' i (Finset.mem_range.1 hi)).2.2]

lemma window_sum_le_hx (K' : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (8 * 32 ^ K'),
        lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|
      ≤ hx S (K' + 1) (64 ^ (K' + 1) - 1) ω := by
  have hlt : j0 (K' + 1) < 64 ^ (K' + 1) - 1 :=
    lt_of_lt_of_le (by omega) (window_index K' 0 (by positivity)).2.1.le
  unfold hx
  rw [if_neg (by omega)]
  have hinj : Set.InjOn (fun i => j0 (K' + 1) + 2 * i + 1) (Finset.range (8 * 32 ^ K')) :=
    fun a _ b _ h => by simp only at h; omega
  have hsub : (Finset.range (8 * 32 ^ K')).image (fun i => j0 (K' + 1) + 2 * i + 1)
      ⊆ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1) := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
    have := window_index K' i (Finset.mem_range.1 hi)
    exact Finset.mem_Ico.2 ⟨this.1, this.2.1⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun l =>
    levelWeight (K' + 1) l * |dB S (K' + 1) l ω|)
    (fun l _ _ => mul_nonneg (levelWeight_nonneg _ _) (abs_nonneg _))
  rw [Finset.sum_image hinj] at h1
  have h2 : ∑ i ∈ Finset.range (8 * 32 ^ K'),
      lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|
      = ∑ i ∈ Finset.range (8 * 32 ^ K'), levelWeight (K' + 1) (j0 (K' + 1) + 2 * i + 1)
        * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω| :=
    Finset.sum_congr rfl fun i hi => by rw [(window_index K' i (Finset.mem_range.1 hi)).2.2]
  rw [h2]
  linarith

lemma sqrt_inv_lvlN (K : ℕ) : Real.sqrt (1 / lvlN K) = (1 / 8) ^ K := by
  have h : ((1 / 8 : ℝ) ^ K) ^ 2 = 1 / lvlN K := by
    unfold lvlN
    rw [← pow_mul, mul_comm, pow_mul, one_div_pow, one_div_pow]
    norm_num
  rw [← h, Real.sqrt_sq (by positivity)]

lemma window_count (K' : ℕ) :
    ((8 * 32 ^ K' : ℕ) : ℝ) * lvlAmp (K' + 1) * Real.sqrt (1 / lvlN (K' + 1)) = 2 ^ K' / 2 := by
  rw [sqrt_inv_lvlN]
  unfold lvlAmp
  push_cast
  have : (32 : ℝ) ^ K' * (1 / 2) ^ K' * (1 / 8) ^ K' = 2 ^ K' := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [pow_succ, pow_succ]
  linear_combination (1 / 2 : ℝ) * this

/-- The mean of `F ∑_i 2^{-K} |ΔB_{j₀+2i+1}|` over the odd steps of the window, for `F`
measurable for `𝔽_{t_{j₀+1}}`, is `2^{K'-1} 𝔼F 𝔼|G|`. -/
lemma lintegral_window (K' : ℕ) {F : Ω → ℝ≥0∞}
    (hF : Measurable[S.filtration ((j0 (K' + 1) + 1 : ℕ) / lvlN (K' + 1))] F) :
    ∫⁻ ω, ∑ i ∈ Finset.range (8 * 32 ^ K'), F ω
        * ENNReal.ofReal (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|) ∂P
      = ENNReal.ofReal (2 ^ K' / 2) * (∫⁻ ω, F ω ∂P) * gaussAbs := by
  set K := K' + 1
  have hN := lvlN_pos K
  have hterm : ∀ i ∈ Finset.range (8 * 32 ^ K'),
      ∫⁻ ω, F ω * ENNReal.ofReal (lvlAmp K * |dB S K (j0 K + 2 * i + 1) ω|) ∂P
        = ENNReal.ofReal (lvlAmp K * Real.sqrt (1 / lvlN K)) * ((∫⁻ ω, F ω ∂P) * gaussAbs) := by
    intro i _
    set l := j0 K + 2 * i + 1
    have hs : (0 : ℝ) ≤ l / lvlN K := by positivity
    have hst : (l : ℝ) / lvlN K < (l + 1) / lvlN K := by
      rw [div_lt_div_iff_of_pos_right hN]; linarith
    have hFm : Measurable[S.filtration (l / lvlN K)] F :=
      hF.mono (S.filtration.mono (by
        have := div_lvlN_le (K := K) (show j0 K + 1 ≤ l by omega); exact this)) le_rfl
    have e1 : (fun ω => F ω * ENNReal.ofReal (lvlAmp K * |dB S K l ω|))
        = fun ω => ENNReal.ofReal (lvlAmp K) * (F ω * ENNReal.ofReal |S.B ((l + 1) / lvlN K) ω
          - S.B (l / lvlN K) ω|) := by
      funext ω
      rw [ENNReal.ofReal_mul (lvlAmp_pos K).le, dB]
      ring
    rw [e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      S.lintegral_mul_abs_increment hs hst hFm, S.lintegral_abs_increment hs hst,
      show (l + 1 : ℝ) / lvlN K - l / lvlN K = 1 / lvlN K by ring,
      ENNReal.ofReal_mul (lvlAmp_pos K).le]
    ring
  have hmeas : ∀ i ∈ Finset.range (8 * 32 ^ K'), AEMeasurable
      (fun ω => F ω * ENNReal.ofReal (lvlAmp K * |dB S K (j0 K + 2 * i + 1) ω|)) P :=
    fun i _ => ((hF.mono (S.filtration.le _) le_rfl).mul
      (ENNReal.measurable_ofReal.comp ((measurable_abs.comp ((S.measurable_B _).sub
        (S.measurable_B _))).const_mul _))).aemeasurable
  rw [lintegral_finsetSum' (f := fun i ω => F ω
      * ENNReal.ofReal (lvlAmp K * |dB S K (j0 K + 2 * i + 1) ω|)) _ hmeas,
    Finset.sum_congr rfl hterm,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← window_count K']
  have hA := (lvlAmp_pos K).le
  have e : ENNReal.ofReal (((8 * 32 ^ K' : ℕ) : ℝ) * lvlAmp K * Real.sqrt (1 / lvlN K))
      = ((8 * 32 ^ K' : ℕ) : ℝ≥0∞) * ENNReal.ofReal (lvlAmp K * Real.sqrt (1 / lvlN K)) := by
    rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [e]
  ring

end Lower

section Refutations

variable (S : BrownianSetting P 1)

lemma enorm_smul_e2 (a : ℝ) : ‖a • e2‖ₑ = ENNReal.ofReal |a| := by
  have : ‖e2‖ₑ = 1 := by rw [e2, ← ofReal_norm, PiLp.norm_single, norm_one, ENNReal.ofReal_one]
  rw [enorm_smul, this, mul_one, Real.enorm_eq_ofReal_abs]

/-- The last grid index `N - 1` of `π_{N_K}` as an index of the steps. -/
def lastStep (K : ℕ) : Fin (64 ^ K) := ⟨64 ^ K - 1, Nat.sub_lt (by positivity) one_pos⟩

omit [IsProbabilityMeasure P] in
/-- A lower bound by the mean square of `X̂_{N-1}` of `ERR` for the zero solution. -/
lemma meanSq_le_errCont (K : ℕ) (Xh : Fin (64 ^ K + 1) → Ω → Vec 2)
    (Yh : Fin (64 ^ K + 1) → Ω → Vec 1) (Zh : Fin (64 ^ K) → Ω → Mat 1 1) :
    meanSq P (Xh (lastStep K).castSucc)
      ≤ errCont P 1 (64 ^ K) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) Xh Yh Zh := by
  unfold errCont
  refine le_trans ?_ (le_add_right (le_iSup_of_le (lastStep K) (le_iSup₂_of_le
    (gridTime 1 (64 ^ K) (lastStep K)) ⟨le_rfl, gridTime_one_monotone (by omega)⟩ le_rfl)))
  refine le_trans (le_of_eq ?_) (le_add_right le_rfl)
  simp [meanSq]

/-- A lower bound by the mean square of `X̂_{N-1}` of `ERR_π` for the zero solution. -/
lemma meanSq_le_errGrid (K : ℕ) (Xh : Fin (64 ^ K + 1) → Ω → Vec 2)
    (Yh : Fin (64 ^ K + 1) → Ω → Vec 1) (Zh : Fin (64 ^ K) → Ω → Mat 1 1) :
    meanSq P (Xh (lastStep K).castSucc)
      ≤ errGrid P S.filtration 1 (64 ^ K) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
        Xh Yh Zh := by
  unfold errGrid
  refine le_trans ?_ (le_add_right (le_iSup_of_le (lastStep K).castSucc le_rfl))
  refine le_trans (le_of_eq ?_) (le_add_right le_rfl)
  simp [meanSq]

/-- `𝔼|X̂_{N-1}|² ≥ (2^{K'-1} 𝔼|G|)²` for the triple of level `K = K' + 1`. -/
lemma meanSq_tripX_ge (K' : ℕ) :
    (ENNReal.ofReal (2 ^ K' / 2) * gaussAbs) ^ 2
      ≤ meanSq P (tripX S (K' + 1) (lastStep (K' + 1)).castSucc) := by
  set K := K' + 1
  have hpt : ∀ ω, ∑ i ∈ Finset.range (8 * 32 ^ K'), (1 : ℝ≥0∞)
      * ENNReal.ofReal (lvlAmp K * |dB S K (j0 K + 2 * i + 1) ω|)
      ≤ ENNReal.ofReal (hx S K (64 ^ K - 1) ω) := fun ω => by
    simp only [one_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (lvlAmp_pos K).le (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (window_sum_le_hx S K' ω)
  have h1 := (lintegral_window S K' (F := fun _ => 1) measurable_const).symm.trans_le
    (lintegral_mono hpt)
  rw [lintegral_const, measure_univ, mul_one, mul_one] at h1
  have h2 := lintegral_sq_le P ((ENNReal.measurable_ofReal.comp
    ((measurable_hx S K (64 ^ K - 1)).mono (S.filtration.le _) le_rfl)).aemeasurable)
  rw [measure_univ, one_mul] at h2
  refine (pow_le_pow_left₀ bot_le h1 2).trans (h2.trans (le_of_eq ?_))
  unfold meanSq tripX lastStep
  refine lintegral_congr fun ω => ?_
  rw [enorm_smul_e2, abs_of_nonneg (hx_nonneg S K _ ω)]
  rfl

/-- For every `g > 0`, `C` and `N₀` there is a level `K = K' + 1` with `N₀ ≤ N_K` and
`17 C < (2^{K'-1} g)²`. -/
lemma exists_level {g : ℝ≥0∞} (hg : 0 < g) (C : ℝ) (N₀ : ℕ) :
    ∃ K' : ℕ, N₀ ≤ 64 ^ (K' + 1) ∧
      ENNReal.ofReal (17 * C) < (ENNReal.ofReal (2 ^ K' / 2) * g) ^ 2 := by
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hg
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (4 * (17 * |C| + 1) / r ^ 2)
    (by norm_num : (1 : ℝ) < 4)
  refine ⟨max N₀ n₁, ?_, ?_⟩
  · have h1 : max N₀ n₁ + 1 < 64 ^ (max N₀ n₁ + 1) := Nat.lt_pow_self (by norm_num)
    omega
  · set K' := max N₀ n₁
    have h4 : (4 : ℝ) ^ n₁ ≤ 4 ^ K' := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have hsq : (2 ^ K' / 2 : ℝ) ^ 2 = 4 ^ K' / 4 := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hreal : 17 * C < (2 ^ K' / 2 * r) ^ 2 := by
      rw [mul_pow, hsq]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < r ^ 2)).1 (hn₁.trans_le h4)
      have hC : C ≤ |C| := le_abs_self C
      nlinarith [sq_nonneg r]
    calc ENNReal.ofReal (17 * C) < ENNReal.ofReal ((2 ^ K' / 2 * r) ^ 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
      _ = (ENNReal.ofReal (2 ^ K' / 2) * ENNReal.ofReal r) ^ 2 := by
          rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      _ ≤ (ENNReal.ofReal (2 ^ K' / 2) * g) ^ 2 := by gcongr

lemma rhs_le (C : ℝ) (R E : ℝ≥0∞) (hR : R = 0) (hE : E ≤ 1) (τ : ℝ≥0∞) :
    ENNReal.ofReal C * (levelModulus τ ^ 2 + R + E) ≤ ENNReal.ofReal (17 * C) := by
  have hρ : levelModulus τ ^ 2 ≤ 16 := by
    have := levelModulus_le_four τ
    calc levelModulus τ ^ 2 ≤ 4 ^ 2 := by gcongr
      _ = 16 := by norm_num
  rcases le_or_gt C 0 with hC | hC
  · rw [ENNReal.ofReal_of_nonpos hC, zero_mul]; exact bot_le
  rw [hR, add_zero, ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal 17)]
  refine mul_le_mul_right ((add_le_add hρ hE).trans (le_of_eq ?_)) _
  rw [ENNReal.ofReal_ofNat]; norm_num

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) as printed
fails on the completed Wiener space with its augmented filtration. The generator
`levelGen S = hiddenGrowth S.levelSign` satisfies (H.1) with the initial value `0` and (H.2)
with the modulus `levelModulus`, and the zero triple solves (1.1); for every `C` and `N₀` the
triple `tripX` on `π_{N_K}` with `N_K ≥ N₀` has estimator at most `1` and `ERR` above
`17 C`. -/
theorem efficient_T_admissible : ¬ PaperSpec.efficient_T := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S 0
    (levelGen S) hgG 0 1 0 3 (levelGen_assumptionH1 S) levelModulus (levelGen_timeRegularity S)
    _ _ _ (levelGen_solves S)
  obtain ⟨K', hN₀, hbig⟩ := exists_level gaussAbs_pos C N₀
  have key := hall (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) hN₀ (tripX S (K' + 1))
    (fun _ _ => 0) (fun _ _ => 0) (tripX_inSN0 S (K' + 1))
  have hlow := (meanSq_tripX_ge S K').trans (meanSq_le_errCont (K' + 1) (tripX S (K' + 1))
    (fun _ _ => 0) (fun _ _ => 0))
  have hup := key.trans (rhs_le C _ _ (pathRegularity_zero' S _) (estimator_tripX_le S
    (by omega)) _)
  exact absurd (hbig.trans_le (hlow.trans hup)) (lt_irrefl _)

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version) as printed fails on
the completed Wiener space: its bound of `ERR_π` by the estimator fails at the instance of
`efficient_T_admissible`. -/
theorem a_posterior_conts_errGrid_admissible : ¬ PaperSpec.a_posterior_conts_errGrid := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S 0
    (levelGen S) hgG 0 1 0 3 (levelGen_assumptionH1 S) levelModulus (levelGen_timeRegularity S)
    _ _ _ (levelGen_solves S)
  obtain ⟨K', hN₀, hbig⟩ := exists_level gaussAbs_pos C N₀
  have key := (hall (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) hN₀ (tripX S (K' + 1))
    (fun _ _ => 0) (fun _ _ => 0) (tripX_inSN0 S (K' + 1))).1
  have hlow := (meanSq_tripX_ge S K').trans (meanSq_le_errGrid S (K' + 1) (tripX S (K' + 1))
    (fun _ _ => 0) (fun _ _ => 0))
  have hup := key.trans (rhs_le C _ _ (pathRegularity_zero' S _) (estimator_tripX_le S
    (by omega)) _)
  exact absurd (hbig.trans_le (hlow.trans hup)) (lt_irrefl _)

/-! ### The trial family of the Deep BSDE refutations -/

/-- The kick index `N - 32^{⌊log_64 N⌋}`, which is `j₀ = 64^K - 32^K` on `π_{N_K}`. -/
def kick (N : ℕ) : ℕ := N - 32 ^ Nat.log 64 N

lemma kick_lvl (K : ℕ) : kick (64 ^ K) = j0 K := by
  simp [kick, j0, Nat.log_pow (by norm_num : 1 < 64)]

/-- The unit matrix of `ℝ^{1×1}`. -/
def E00 : Mat 1 1 := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) 1

/-- The trial control: `√N` times the unit at the kick index, `0` elsewhere. -/
def kickZ (N : ℕ) (i : Fin N) : Mat 1 1 := if (i : ℕ) = kick N then Real.sqrt N • E00 else 0

/-- The trial functions `y₀ = 0` and `z_i = kickZ N i`, constant in the state. -/
def kickTrial (N : ℕ) : Trial 2 1 1 N := ⟨fun _ => 0, fun i _ => kickZ N i⟩

/-- The family `𝒴_N = {0}`. -/
def kickY : ℕ → Set (Vec 2 → Vec 1) := fun _ => {fun _ => 0}

/-- The families `𝒵_{N,i} = {kickZ N i}`. -/
def kickZs : ∀ N : ℕ, Fin N → Set (Vec 2 → Mat 1 1) := fun N i => {fun _ => kickZ N i}

lemma kickTrial_mem (N : ℕ) : kickTrial N ∈ trialFamily (kickY N) (kickZs N) :=
  ⟨rfl, fun _ => rfl⟩

lemma kickFamily_admissible :
    ∀ N, ∀ c ∈ trialFamily (kickY N) (kickZs N), c.Admissible := by
  intro N c hc
  refine ⟨?_, fun i => ?_⟩
  · rw [show c.y₀ = fun _ => 0 from hc.1]; exact measurable_const
  · rw [show c.z i = fun _ => kickZ N i from hc.2 i]; exact measurable_const

lemma kickFamily_linearGrowth : ∀ N, ∀ c ∈ trialFamily (kickY N) (kickZs N),
    LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i) := by
  intro N c hc
  refine ⟨⟨0, fun x => ?_⟩, fun i => ⟨‖kickZ N i‖, fun x => ?_⟩⟩
  · rw [show c.y₀ = fun _ => 0 from hc.1]; simp
  · rw [show c.z i = fun _ => kickZ N i from hc.2 i]
    nlinarith [norm_nonneg x, norm_nonneg (kickZ N i)]

lemma norm_E00 : ‖E00‖ = 1 := by rw [E00, PiLp.norm_single, norm_one]

lemma mulVec_smul_E00 (a : ℝ) (w : Vec 1) :
    Mat.mulVec (a • E00) w = (a * w 0) • EuclideanSpace.single 0 1 := by
  ext k; fin_cases k; simp [Mat.mulVec_apply, E00]

section Deep

variable (S : BrownianSetting P 1) (K : ℕ)

/-- The forward output `X̂` of the Deep BSDE scheme for `levelGen S` on `π_{N_K}` from the trial
functions `kickTrial`. -/
abbrev deepXk : Fin (64 ^ K + 1) → Ω → Vec 2 :=
  deepX P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K))

/-- The backward output `Ŷ` of the Deep BSDE scheme. -/
abbrev deepYk : Fin (64 ^ K + 1) → Ω → Vec 1 :=
  deepY P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K))

lemma deepZk_eq (i : Fin (64 ^ K)) (ω : Ω) :
    deepZ P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) i ω
      = kickZ (64 ^ K) i := rfl

lemma kickZ_lvl (i : Fin (64 ^ K)) :
    kickZ (64 ^ K) i = if (i : ℕ) = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) • E00 else 0 := by
  simp only [kickZ, kick_lvl]

/-- `Ŷ_j = √N ΔB_{j₀}` after the kick and `0` before. -/
lemma deepYk_eq (j : Fin (64 ^ K + 1)) (ω : Ω) :
    deepYk S K j ω = (if j0 K < (j : ℕ) then Real.sqrt ((64 ^ K : ℕ) : ℝ) * dB S K (j0 K) ω
      else 0) • EuclideanSpace.single 0 1 := by
  induction j using Fin.induction with
  | zero => simp [deepYk, kickTrial]
  | succ i ih =>
    have h := increment_deepY P 1 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) i ω
    rw [increment_apply, deepZk_eq, kickZ_lvl] at h
    simp only [hiddenGrowth, smul_zero, neg_zero, zero_add] at h
    have h2 : deepYk S K i.succ ω = Mat.mulVec (if (i : ℕ) = j0 K then
        Real.sqrt ((64 ^ K : ℕ) : ℝ) • E00 else 0) (increment (S.gridW 1 (64 ^ K)) i ω)
        + deepYk S K i.castSucc ω := sub_eq_iff_eq_add.1 h
    rw [h2, ih, Fin.val_succ, Fin.val_castSucc]
    rcases lt_trichotomy (i : ℕ) (j0 K) with hi | hi | hi
    · rw [if_neg (show ¬ ((i : ℕ) = j0 K) from hi.ne),
        if_neg (show ¬ (j0 K < (i : ℕ)) by omega), if_neg (show ¬ (j0 K < (i : ℕ) + 1) by omega)]
      ext k; simp
    · rw [if_pos hi, if_neg (show ¬ (j0 K < (i : ℕ)) by omega),
        if_pos (show j0 K < (i : ℕ) + 1 by omega), mulVec_smul_E00, increment_gridW_lvl, hi]
      simp
    · rw [if_neg (show ¬ ((i : ℕ) = j0 K) from hi.ne'), if_pos hi,
        if_pos (show j0 K < (i : ℕ) + 1 by omega)]
      ext k; simp

lemma hgGt_apply_one (y : Vec 1) : Matrix.toEuclideanLin hgG.transpose y 1 = 0 := by
  simp [hgG, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma hgE_apply (i : Fin 2) (j : Fin 1) : hgE (i, j) = if i = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [hgE]

lemma kickZ_apply (i : Fin (64 ^ K)) :
    kickZ (64 ^ K) i (0, 0) = if (i : ℕ) = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0 := by
  rw [kickZ_lvl]; split_ifs <;> simp [E00]

/-- The second forward component of the Deep BSDE scheme:
`v_{i+1} = v_i + (c(t_i) κ(v_i) + [i = j₀] √N) ΔB_i`. -/
lemma deepXk_succ_one (i : Fin (64 ^ K)) (ω : Ω) :
    deepXk S K i.succ ω 1 = deepXk S K i.castSucc ω 1
      + (S.levelSign ω (i / lvlN K) * clip (deepXk S K i.castSucc ω 1)
        + (if (i : ℕ) = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0)) * dB S K i ω := by
  have h := congrArg (fun v : Vec 2 => v 1)
    (increment_deepX P 1 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) i ω)
  simp only [increment_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Mat.mulVec_apply, Fin.sum_univ_one] at h
  have hb : ∀ θ μ, (levelGen S).b ω (gridTime 1 (64 ^ K) i) θ μ 1 = 0 := fun θ μ => by
    simp only [hiddenGrowth, PiLp.neg_apply, hgGt_apply_one, neg_zero]
  rw [hb, mul_zero, zero_add] at h
  simp only [hiddenGrowth, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    leftMul_hgGt_apply, hgE_apply, if_true, mul_one, one_ne_zero, if_false, neg_zero,
    zero_add, Tuple.Θ, deepTuple, Tuple.ofTriple, Triple.x_mk, Triple.z_mk, gridTime_lvl] at h
  have hz : (deepZ P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) i ω)
      (0, 0) = if (i : ℕ) = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0 := kickZ_apply K i
  have hw : (S.gridW 1 (64 ^ K) i.succ ω) 0 - (S.gridW 1 (64 ^ K) i.castSucc ω) 0
      = dB S K i ω := increment_gridW_lvl S K i ω
  have h2 : deepXk S K i.succ ω 1 = (S.levelSign ω ((i : ℕ) / lvlN K)
      * clip (deepXk S K i.castSucc ω 1)
      + (deepZ P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) i ω) (0, 0))
      * ((S.gridW 1 (64 ^ K) i.succ ω) 0 - (S.gridW 1 (64 ^ K) i.castSucc ω) 0)
      + deepXk S K i.castSucc ω 1 := sub_eq_iff_eq_add.1 h
  rw [h2, hz, hw]
  ring

/-- The second forward component of the Deep BSDE scheme, indexed by `ℕ`. -/
def vK (n : ℕ) (ω : Ω) : ℝ := if h : n < 64 ^ K + 1 then deepXk S K ⟨n, h⟩ ω 1 else 0

lemma vK_succ {n : ℕ} (hn : n < 64 ^ K) (ω : Ω) :
    vK S K (n + 1) ω = vK S K n ω + (S.levelSign ω (n / lvlN K) * clip (vK S K n ω)
      + (if n = j0 K then Real.sqrt ((64 ^ K : ℕ) : ℝ) else 0)) * dB S K n ω := by
  have h := deepXk_succ_one S K ⟨n, hn⟩ ω
  simp only [vK, dif_pos (show n + 1 < 64 ^ K + 1 by omega), dif_pos (show n < 64 ^ K + 1 by omega)]
  exact h

lemma j0_lt (K : ℕ) : j0 K < 64 ^ K := by
  unfold j0
  have := Nat.one_le_pow K 32 (by norm_num)
  have : 32 ^ K ≤ 64 ^ K := Nat.pow_le_pow_left (by norm_num) K
  omega

lemma vK_eq_zero {n : ℕ} (hn : n ≤ j0 K) (ω : Ω) : vK S K n ω = 0 := by
  induction n with
  | zero => simp [vK, deepXk]
  | succ n ih =>
    rw [vK_succ S K (by have := j0_lt K; omega), ih (by omega), clip_zero,
      if_neg (by omega)]
    ring

lemma vK_kick (ω : Ω) : vK S K (j0 K + 1) ω = Real.sqrt ((64 ^ K : ℕ) : ℝ) * dB S K (j0 K) ω := by
  rw [vK_succ S K (j0_lt K), vK_eq_zero S K le_rfl, clip_zero, if_pos rfl]
  ring

lemma abs_add_clip {x e a : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) :
    |x + e * clip x * a| = |x| + e * |clip x| * a := by
  unfold clip
  rcases le_total 0 x with hx | hx
  · have h1 : 0 ≤ max (-1) (min 1 x) := le_max_of_le_right (le_min zero_le_one hx)
    rw [abs_of_nonneg hx, abs_of_nonneg h1, abs_of_nonneg (by positivity)]
  · have h1 : max (-1) (min 1 x) ≤ 0 := max_le (by norm_num) (min_le_of_right_le hx)
    rw [abs_of_nonpos hx, abs_of_nonpos h1, abs_of_nonpos]
    · ring
    · have := mul_nonpos_of_nonneg_of_nonpos he h1
      nlinarith [mul_nonpos_of_nonpos_of_nonneg this ha]

lemma abs_clip (x : ℝ) : |clip x| = min |x| 1 := by
  unfold clip
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (le_max_of_le_right (le_min zero_le_one hx))]
    rcases le_total x 1 with h | h
    · rw [min_eq_right h, min_eq_left h, max_eq_right (by linarith)]
    · rw [min_eq_left h, min_eq_right h]; norm_num
  · rw [abs_of_nonpos hx, abs_of_nonpos (max_le (by norm_num) (min_le_of_right_le hx))]
    rcases le_total (-1) x with h | h
    · rw [min_eq_right (by linarith), max_eq_right h, min_eq_left (by linarith)]
    · rw [max_eq_left (le_trans (min_le_right _ _) h), min_eq_right (by linarith)]
      norm_num

/-- After the kick, `|v|` gains `e_l min(|v_{j₀+1}|, 1) |ΔB_l|` at each step. -/
lemma abs_vK_ge {n : ℕ} (h1 : j0 K + 1 ≤ n) (h2 : n ≤ 64 ^ K) (hK : 1 ≤ K) (ω : Ω) :
    |vK S K (j0 K + 1) ω| + ∑ l ∈ Finset.Ico (j0 K + 1) n,
        levelWeight K l * min |vK S K (j0 K + 1) ω| 1 * |dB S K l ω| ≤ |vK S K n ω| := by
  induction n, h1 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : n < 64 ^ K := by omega
    have ih := ih (by omega)
    have hstep : vK S K (n + 1) ω
        = vK S K n ω + levelWeight K n * clip (vK S K n ω) * |dB S K n ω| := by
      rw [vK_succ S K hn', if_neg (by omega), add_zero]
      have hm := S.levelSign_mul_increment hK (j := n) (by unfold j0 at *; omega) ω
      unfold dB
      rw [mul_comm (S.levelSign ω _) (clip _), mul_assoc, hm]
      ring
    have hsum0 : 0 ≤ ∑ l ∈ Finset.Ico (j0 K + 1) n,
        levelWeight K l * min |vK S K (j0 K + 1) ω| 1 * |dB S K l ω| :=
      Finset.sum_nonneg fun l _ => by
        have := levelWeight_nonneg K l
        have : 0 ≤ min |vK S K (j0 K + 1) ω| 1 := le_min (abs_nonneg _) zero_le_one
        positivity
    have hmin : min |vK S K (j0 K + 1) ω| 1 ≤ |clip (vK S K n ω)| := by
      rw [abs_clip]; exact min_le_min_right _ (by linarith)
    rw [hstep, abs_add_clip (levelWeight_nonneg K n) (abs_nonneg _),
      Finset.sum_Ico_succ_top (by omega)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (levelWeight_nonneg K n))
      (abs_nonneg (dB S K n ω))
    linarith

lemma sqrt_lvlN_mul (K : ℕ) (x : ℝ) :
    |Real.sqrt ((64 ^ K : ℕ) : ℝ) * x| = |x| / Real.sqrt (1 / lvlN K) := by
  rw [lvlN_cast, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div' _ (lvlN_pos K).le,
    Real.sqrt_one, div_div_eq_mul_div, div_one, mul_comm]

/-- `𝔼|X̂_{N-1}|² ≥ (2^{K'-1} 𝔼 min(|G|, 1) 𝔼|G|)²` for the Deep BSDE output of level
`K = K' + 1`. -/
lemma meanSq_deepXk_ge (K' : ℕ) :
    (ENNReal.ofReal (2 ^ K' / 2) * gaussMin * gaussAbs) ^ 2
      ≤ meanSq P (deepXk S (K' + 1) (lastStep (K' + 1)).castSucc) := by
  have hK : 1 ≤ K' + 1 := by omega
  have hidx := (window_index K' 0 (by positivity)).2.1
  have hpt : ∀ ω, ∑ i ∈ Finset.range (8 * 32 ^ K'),
      ENNReal.ofReal (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1)
      * ENNReal.ofReal (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)
      ≤ ENNReal.ofReal |vK S (K' + 1) (64 ^ (K' + 1) - 1) ω| := fun ω => by
    have hm : 0 ≤ min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1 := le_min (abs_nonneg _) zero_le_one
    have hw := window_sum_le_gen K'
      (fun l => min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1 * |dB S (K' + 1) l ω|)
      fun l => mul_nonneg hm (abs_nonneg _)
    have hv := abs_vK_ge S (K' + 1) (n := 64 ^ (K' + 1) - 1) (by omega) (by omega) hK ω
    have hA := (lvlAmp_pos (K' + 1)).le
    calc _ = ∑ i ∈ Finset.range (8 * 32 ^ K'), ENNReal.ofReal
          (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
            * (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)) :=
          Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul hm).symm
      _ = ENNReal.ofReal (∑ i ∈ Finset.range (8 * 32 ^ K'),
          min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
            * (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : ∑ i ∈ Finset.range (8 * 32 ^ K'),
              min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                * (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)
              = ∑ i ∈ Finset.range (8 * 32 ^ K'), lvlAmp (K' + 1)
                * (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                  * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|) :=
            Finset.sum_congr rfl fun i _ => by ring
          have e2 : ∑ l ∈ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1),
              levelWeight (K' + 1) l * (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                * |dB S (K' + 1) l ω|)
              = ∑ l ∈ Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1),
                levelWeight (K' + 1) l * min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1
                  * |dB S (K' + 1) l ω| :=
            Finset.sum_congr rfl fun l _ => by ring
          rw [e1]
          rw [e2] at hw
          linarith [abs_nonneg (vK S (K' + 1) (j0 (K' + 1) + 1) ω)]
  have hN := lvlN_pos (K' + 1)
  have hs : (0 : ℝ) ≤ (j0 (K' + 1) : ℝ) / lvlN (K' + 1) := by positivity
  have hst : (j0 (K' + 1) : ℝ) / lvlN (K' + 1) < (j0 (K' + 1) + 1) / lvlN (K' + 1) := by
    rw [div_lt_div_iff_of_pos_right hN]; linarith
  have hFeq : (fun ω => ENNReal.ofReal (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1))
      = fun ω => ENNReal.ofReal (min (|S.B ((j0 (K' + 1) + 1) / lvlN (K' + 1)) ω
        - S.B (j0 (K' + 1) / lvlN (K' + 1)) ω|
          / Real.sqrt ((j0 (K' + 1) + 1) / lvlN (K' + 1) - j0 (K' + 1) / lvlN (K' + 1))) 1) := by
    funext ω
    rw [vK_kick, sqrt_lvlN_mul, show ((j0 (K' + 1) : ℝ) + 1) / lvlN (K' + 1)
      - j0 (K' + 1) / lvlN (K' + 1) = 1 / lvlN (K' + 1) by ring]
    rfl
  have hF : Measurable[S.filtration ((j0 (K' + 1) + 1 : ℕ) / lvlN (K' + 1))]
      (fun ω => ENNReal.ofReal (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1)) := by
    have hcast : ((j0 (K' + 1) + 1 : ℕ) : ℝ) = (j0 (K' + 1) : ℝ) + 1 := by push_cast; ring
    rw [hFeq, hcast]
    exact ENNReal.measurable_ofReal.comp (((measurable_abs.comp
      ((measurable_B_filtration S le_rfl).sub (measurable_B_filtration S hst.le))).div_const
        _).min measurable_const)
  have hFint : ∫⁻ ω, ENNReal.ofReal (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1) ∂P = gaussMin := by
    rw [hFeq]; exact S.lintegral_min_increment hs hst
  have hg : Measurable fun ω => ∑ i ∈ Finset.range (8 * 32 ^ K'),
      ENNReal.ofReal (min |vK S (K' + 1) (j0 (K' + 1) + 1) ω| 1)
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
  have := abs_coord_two_le (deepXk S (K' + 1) (lastStep (K' + 1)).castSucc ω) 1
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) this)
  simp [vK, lastStep]

lemma lintegral_dB_sq (K l : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (dB S K l ω ^ 2) ∂P = ENNReal.ofReal (1 / lvlN K) := by
  have hN := lvlN_pos K
  have hs : (0 : ℝ) ≤ (l : ℝ) / lvlN K := by positivity
  have hst : (l : ℝ) / lvlN K < (l + 1) / lvlN K := by
    rw [div_lt_div_iff_of_pos_right hN]; linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_dB S K l).integrable_sq
    (ae_of_all _ fun ω => sq_nonneg _)]
  unfold dB BrownianSetting.B
  rw [S.integral_increment_sq 0 hs hst]
  congr 1; ring

lemma enorm_smul_single1 (a : ℝ) : ‖a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ₑ
    = ENNReal.ofReal |a| := by
  rw [enorm_smul, ← ofReal_norm (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), PiLp.norm_single,
    norm_one, ENNReal.ofReal_one, mul_one, Real.enorm_eq_ofReal_abs]

/-- The terminal loss of the Deep BSDE output is `𝔼|√N ΔB_{j₀}|² = 1`. -/
lemma terminalLoss_kick (K : ℕ) :
    terminalLoss P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) = 1 := by
  unfold terminalLoss meanSq
  have hlast : j0 K < ((Fin.last (64 ^ K) : Fin (64 ^ K + 1)) : ℕ) := by
    simp only [Fin.val_last]; exact j0_lt K
  have hpt : ∀ ω, ‖deepY P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K))
      (Fin.last (64 ^ K)) ω - (levelGen S).g ω (deepX P 1 (64 ^ K) 0 (levelGen S)
        (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) (Fin.last (64 ^ K)) ω)
        (law P (deepX P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K))
          (Fin.last (64 ^ K))))‖ₑ ^ 2
      = ENNReal.ofReal (lvlN K) * ENNReal.ofReal (dB S K (j0 K) ω ^ 2) := fun ω => by
    have := deepYk_eq S K (Fin.last (64 ^ K)) ω
    rw [if_pos hlast] at this
    change ‖deepYk S K (Fin.last (64 ^ K)) ω - 0‖ₑ ^ 2 = _
    rw [sub_zero, this, enorm_smul_single1, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), lvlN_cast, ENNReal.ofReal_mul (lvlN_pos K).le]
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_dB_sq,
    ← ENNReal.ofReal_mul (lvlN_pos K).le, mul_one_div_cancel (lvlN_pos K).ne', ENNReal.ofReal_one]

/-- The right side of Remark 4.3's Euler stability bound for the Deep BSDE output against the zero
solution is `∑_i 𝔼|Ẑ_i|² τ_N = N τ_N = 1`. -/
lemma euler_rhs_kick (K : ℕ) :
    meanSq P (fun ω => deepY P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K))
          (kickTrial (64 ^ K)) 0 ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).Y 0 ω)
      + ∑ i : Fin (64 ^ K), meanSq P (fun ω => deepZ P 1 (64 ^ K) 0 (levelGen S)
          (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) i ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).Z i ω)
          * ENNReal.ofReal (stepSize 1 (64 ^ K))
      + meanSq P ((0 : Tuple Ω 2 1 1 (64 ^ K)).M (Fin.last (64 ^ K))) = 1 := by
  have h0 : meanSq P (fun ω => deepY P 1 (64 ^ K) 0 (levelGen S) (S.gridW 1 (64 ^ K))
      (kickTrial (64 ^ K)) 0 ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).Y 0 ω) = 0 := by
    simp [meanSq, kickTrial]
  have hM : meanSq P ((0 : Tuple Ω 2 1 1 (64 ^ K)).M (Fin.last (64 ^ K))) = 0 := by
    simp [meanSq]
  set j : Fin (64 ^ K) := ⟨j0 K, j0_lt K⟩
  have hsum : ∑ i : Fin (64 ^ K), meanSq P (fun ω => deepZ P 1 (64 ^ K) 0 (levelGen S)
      (S.gridW 1 (64 ^ K)) (kickTrial (64 ^ K)) i ω - (0 : Tuple Ω 2 1 1 (64 ^ K)).Z i ω)
      * ENNReal.ofReal (stepSize 1 (64 ^ K))
      = ‖kickZ (64 ^ K) j‖ₑ ^ 2 * ENNReal.ofReal (stepSize 1 (64 ^ K)) := by
    rw [Finset.sum_eq_single j]
    · simp [meanSq, deepZk_eq]
    · intro i _ hi
      have : kickZ (64 ^ K) i = 0 := by
        rw [kickZ_lvl, if_neg fun h => hi (Fin.ext h)]
      simp [meanSq, deepZk_eq, this]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h0, hM, hsum, zero_add, add_zero, kickZ_lvl, if_pos rfl, enorm_smul, ← ofReal_norm E00,
    norm_E00, ENNReal.ofReal_one, mul_one, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _), stepSize]
  rw [mul_one_div_cancel (by positivity), ENNReal.ofReal_one]

end Deep

lemma gaussMin_mul_gaussAbs_pos : 0 < gaussMin * gaussAbs :=
  ENNReal.mul_pos gaussMin_pos.ne' gaussAbs_pos.ne'

/-- Corollary 4.3 (Corollary 4.5 of the journal version) as printed fails on the completed
Wiener space with its augmented filtration. For `levelGen S` (with (H.1), (H.2) and the zero
solution of (1.1)) and the trial families `y₀ = 0`, `z_i = √N 1{i = j₀}` (measurable, of linear
growth), the Deep BSDE output on `π_{N_K}` kicks the hidden component by `√N ΔB_{j₀}` and then
grows by the drift of the field: its terminal loss is `1`, its error at least
`(2^{K-2} 𝔼 min(|G|, 1) 𝔼|G|)²`. -/
theorem deep_bsde_admissible : ¬ PaperSpec.deep_bsde := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S 0
    (levelGen S) hgG 0 1 0 3 (levelGen_assumptionH1 S) levelModulus (levelGen_timeRegularity S)
    kickY kickZs kickFamily_admissible kickFamily_linearGrowth _ _ _ (levelGen_solves S)
  obtain ⟨K', hN₀, hbig⟩ := exists_level gaussMin_mul_gaussAbs_pos C N₀
  have key := hall (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) hN₀ _
    (kickTrial_mem (64 ^ (K' + 1)))
  have hlow := (meanSq_deepXk_ge S K').trans (meanSq_le_errCont (K' + 1) (deepXk S (K' + 1))
    (deepYk S (K' + 1))
    (deepZ P 1 (64 ^ (K' + 1)) 0 (levelGen S) (S.gridW 1 (64 ^ (K' + 1)))
      (kickTrial (64 ^ (K' + 1)))))
  have hup := key.trans (rhs_le C _ _ (pathRegularity_zero' S _)
    (terminalLoss_kick S (K' + 1)).le _)
  rw [← mul_assoc] at hbig
  exact absurd (hbig.trans_le (hlow.trans hup)) (lt_irrefl _)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 as printed fails: for the
constants of `deep_bsde_admissible` no `C` serves its instance. -/
theorem deep_bsde_constant_dependence_admissible : ¬ PaperSpec.deep_bsde_constant_dependence := by
  intro h
  obtain ⟨C, -, hall⟩ := h 1 one_pos 0 1 0 3 (specNorm hgG) 0
    (specNorm ((hgG * hgG.transpose)⁻¹ * hgG))
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, hall⟩ := hall 2 1 1 (by norm_num) one_pos one_pos hgG rfl
    (fun h => absurd h (by norm_num)) (fun _ => rfl) Ω P S 0 (levelGen S)
    (levelGen_assumptionH1 S) levelModulus (levelGen_timeRegularity S) kickY kickZs
    kickFamily_admissible kickFamily_linearGrowth _ _ _ (levelGen_solves S)
  obtain ⟨K', hN₀, hbig⟩ := exists_level gaussMin_mul_gaussAbs_pos C N₀
  have key := hall (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) hN₀ _
    (kickTrial_mem (64 ^ (K' + 1)))
  have hlow := (meanSq_deepXk_ge S K').trans (meanSq_le_errCont (K' + 1) (deepXk S (K' + 1))
    (deepYk S (K' + 1))
    (deepZ P 1 (64 ^ (K' + 1)) 0 (levelGen S) (S.gridW 1 (64 ^ (K' + 1)))
      (kickTrial (64 ^ (K' + 1)))))
  have hup := key.trans (rhs_le C _ _ (pathRegularity_zero' S _)
    (terminalLoss_kick S (K' + 1)).le _)
  rw [← mul_assoc] at hbig
  exact absurd (hbig.trans_le (hlow.trans hup)) (lt_irrefl _)

/-- Remark 4.3 (Remark 4.6 of the journal version), the stability of the Euler scheme, as printed
fails on the completed Wiener space. At the instance of `deep_bsde_admissible`, against the zero
solution of (2.1), the right side is `C ∑_i 𝔼|Ẑ_i|² τ_N = C`, while `𝔼|X̂_{N-1}|²` exceeds every
bound on the grids `π_{N_K}`. -/
theorem rmk43_euler_admissible : ¬ PaperSpec.rmk43_euler := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S 0
    (levelGen S) hgG 0 1 0 3 (levelGen_assumptionH1 S) levelModulus (levelGen_timeRegularity S)
    kickY kickZs kickFamily_admissible kickFamily_linearGrowth
  obtain ⟨K', -, hbig⟩ := exists_level gaussMin_mul_gaussAbs_pos C 0
  have hsol : IsSolution P S.filtration 1 (64 ^ (K' + 1)) 0 (levelGen S)
      (S.gridW 1 (64 ^ (K' + 1))) 0 :=
    ⟨zero_inSN _ _ _ _ _, zero_solvesScheme_of_vanish 1 _ _ (levelGen_b_zero S)
      (levelGen_σ_zero S) (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  have key := hall (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) _
    (kickTrial_mem (64 ^ (K' + 1))) 0 hsol
  rw [euler_rhs_kick S (K' + 1), mul_one] at key
  have hlow : meanSq P (deepXk S (K' + 1) (lastStep (K' + 1)).castSucc)
      ≤ ⨆ i : Fin (64 ^ (K' + 1) + 1),
          meanSq P (fun ω => deepXk S (K' + 1) i ω - (0 : Tuple Ω 2 1 1 _).X i ω)
            + meanSq P (fun ω => deepYk S (K' + 1) i ω - (0 : Tuple Ω 2 1 1 _).Y i ω) :=
    le_iSup_of_le (lastStep (K' + 1)).castSucc (le_add_right (le_of_eq (by simp [meanSq])))
  have h17 : ENNReal.ofReal C ≤ ENNReal.ofReal (17 * C) := by
    rcases le_or_gt C 0 with hC | hC
    · rw [ENNReal.ofReal_of_nonpos hC]; exact bot_le
    · exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [← mul_assoc] at hbig
  exact absurd (hbig.trans_le ((meanSq_deepXk_ge S K').trans (hlow.trans (key.trans h17))))
    (lt_irrefl _)

end Refutations

/-! ### The setting -/

section Setting

variable (S : BrownianSetting P 1)

/-- At the odd grid time `33/64` of the window of level `1`, the field is
`sgn⁺(B_{34/64} - B_{33/64}) / 2`. -/
lemma levelSign_33 (ω : Ω) : S.levelSign ω (33 / 64) = 1 / 2 * S.incSign (33 / 64) (34 / 64) ω := by
  have hin : InLevel 1 (33 / 64) := ⟨le_rfl, by norm_num [lvlLo], by norm_num [lvlLo]⟩
  unfold BrownianSetting.levelSign
  rw [level_eq hin, S.levelPart_of_level le_rfl (level_eq hin)]
  have ht : tri 1 (33 / 64) = 1 := by
    unfold tri lvlN
    rw [show Real.pi * ((64 : ℝ) ^ 1 * (33 / 64) / 2)
        = Real.pi / 2 + ((16 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
    simp
  have hc : cellIdx 1 (33 / 64) = 16 := by
    unfold cellIdx lvlN; rw [Int.floor_eq_iff]; norm_num
  rw [ht, hc]
  unfold BrownianSetting.pairSign BrownianSetting.incSign lvlAmp lvlN
  norm_num

/-- The coefficients of `levelGen S` are not adapted: `σ(·, 33/64, x = (0, 1), y = z = 0, δ₀)`
has the entry `sgn⁺(B_{34/64} - B_{33/64}) / 2`, which no function measurable for `𝔽_{33/64}`
equals almost surely. -/
theorem not_levelGen_isAdapted : ¬ (levelGen S).IsAdapted S.filtration 1 := by
  intro h
  set t : ℝ := 33 / 64
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have hm := (h.σ t ht (Measure.dirac 0) dirac_zero_mem_P2).comp
    (measurable_prodMk_right (m := S.filtration t) (y := Triple.mk e2 0 0))
  have hF : Measurable[S.filtration t] fun ω =>
      2 * ((levelGen S).σ ω t (Triple.mk e2 0 0) (Measure.dirac 0)) (1, 0) :=
    (((EuclideanSpace.proj ((1 : Fin 2), (0 : Fin 1)) :
      Mat 2 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        hm.stronglyMeasurable).measurable).const_mul 2
  refine S.not_aeEq_incSign (s := t) (t := 34 / 64) (u := t) (by norm_num [t]) (by norm_num [t])
    le_rfl hF (ae_of_all _ fun ω => ?_)
  have hσ : ((levelGen S).σ ω t (Triple.mk e2 0 0) (Measure.dirac 0)) (1, 0)
      = S.levelSign ω t := by
    rw [levelGen_σ_y0, PiLp.smul_apply, hgE_apply, if_pos rfl, smul_eq_mul, mul_one, e2_one,
      clip_of_one_le le_rfl, mul_one]
  simp only [hσ, t, levelSign_33]
  ring

/-- The counterexamples of this file lie in the paper's class. The space is complete, every `𝔽_t`
contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; the
field `c = S.levelSign` is measurable jointly in `(ω, t)`, bounded by `1/2`, has the deterministic
modulus `levelModulus` (monotone, `0` at `0`, continuous there) and, on every grid `π_{N_K}`,
reads the increment of the current step from the window of level `K` on; the coefficients of
`levelGen S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1) with the initial value `0`
and (H.2), and are not adapted; the zero triple solves (1.1); the Brownian grid is a driving
martingale on every grid. One space, one filtration and one generator serve every `N`. -/
theorem section4_printed_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      (Measurable fun x : Ω × ℝ => S.levelSign x.1 x.2) ∧
      (∀ ω t, |S.levelSign ω t| ≤ 1 / 2) ∧
      Monotone levelModulus ∧ levelModulus 0 = 0 ∧ ContinuousAt levelModulus 0 ∧
      (∀ ω t s, ENNReal.ofReal |S.levelSign ω t - S.levelSign ω s|
        ≤ levelModulus (ENNReal.ofReal |t - s|)) ∧
      (∀ K : ℕ, 1 ≤ K → ∀ j : ℕ, 64 ^ K - 32 ^ K ≤ j → ∀ ω,
        S.levelSign ω (j / lvlN K) * (S.B ((j + 1) / lvlN K) ω - S.B (j / lvlN K) ω)
          = levelWeight K j * |S.B ((j + 1) / lvlN K) ω - S.B (j / lvlN K) ω|) ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) => (levelGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 ∧
      TimeRegularity P 1 (levelGen S) levelModulus ∧
      SolvesMVFBSDE S 1 0 (levelGen S) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
      ¬ (levelGen S).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, IsDrivingMartingale P S.filtration 1 N (S.gridW 1 N)) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    S.measurable_levelSign_uncurry, S.abs_levelSign_le, levelModulus_mono, levelModulus_zero,
    levelModulus_continuousAt_zero, fun ω t s => S.ofReal_abs_levelSign_sub_le ω t s,
    fun K hK j hj ω => S.levelSign_mul_increment hK hj ω,
    hiddenGrowth_jointlyMeasurable S.measurable_levelSign_uncurry, levelGen_assumptionH1 S,
    levelGen_timeRegularity S, levelGen_solves S, not_levelGen_isAdapted S,
    fun N => S.isDrivingMartingale_gridW one_pos N⟩

end Setting

end MVFBSDE.Acceptance
