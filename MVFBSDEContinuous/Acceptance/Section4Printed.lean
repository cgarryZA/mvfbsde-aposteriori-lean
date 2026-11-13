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
`2^{-K} 𝔼|ΔB_j| = 2^{-K} √τ_N 𝔼|G|` at each of `2^{5K-2}` steps, `2^{K-1} 𝔼|G|` in all, while
nothing on the right side of the printed bounds grows.

* `efficient_T_admissible`: Theorem 4.2, `ERR ≤ C (ω̄(τ)² + R_π + ℰ_π)`, fails for the adapted
  triple that jumps to `1` at the start of the window and then follows the drift exactly: its
  estimator is `1`, its error at least `(2^{K-1} 𝔼|G|)²`.
* `a_posterior_conts_errGrid_admissible`: the same triple, with `ERR_π`.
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

/-- For every `C` and `N₀` there is a level `K = K' + 1` with `N₀ ≤ N_K` and
`17 C < (2^{K'-1} 𝔼|G|)²`. -/
lemma exists_level (C : ℝ) (N₀ : ℕ) :
    ∃ K' : ℕ, N₀ ≤ 64 ^ (K' + 1) ∧
      ENNReal.ofReal (17 * C) < (ENNReal.ofReal (2 ^ K' / 2) * gaussAbs) ^ 2 := by
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 gaussAbs_pos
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
      _ ≤ (ENNReal.ofReal (2 ^ K' / 2) * gaussAbs) ^ 2 := by gcongr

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
  obtain ⟨K', hN₀, hbig⟩ := exists_level C N₀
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
  obtain ⟨K', hN₀, hbig⟩ := exists_level C N₀
  have key := (hall (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) hN₀ (tripX S (K' + 1))
    (fun _ _ => 0) (fun _ _ => 0) (tripX_inSN0 S (K' + 1))).1
  have hlow := (meanSq_tripX_ge S K').trans (meanSq_le_errGrid S (K' + 1) (tripX S (K' + 1))
    (fun _ _ => 0) (fun _ _ => 0))
  have hup := key.trans (rhs_le C _ _ (pathRegularity_zero' S _) (estimator_tripX_le S
    (by omega)) _)
  exact absurd (hbig.trans_le (hlow.trans hup)) (lt_irrefl _)

end Refutations

end MVFBSDE.Acceptance
