/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.LemmaA3Printed
import MVFBSDEContinuous.Acceptance.UniquenessSingleSetting
import MVFBSDEContinuous.Acceptance.AppendixA3
import MVFBSDEContinuous.PaperSpec.AppendixA3Literal

/-!
# Lemma A.3 read literally

Lemma A.3 with the solution space of Definition 2.1 read literally on `[0, T]`
(`PaperSpec.a_prior_time_error_literal`) is refuted on the completed Wiener space with its
augmented filtration, by a solution of the scheme whose orthogonal martingale is `0`; with
adapted coefficients it holds (`a_prior_time_error_literal_adapted`).

For a level `K ≥ 1` and `N = 64^K` the generator is `meanClipGen S K` in dimension one:
`b = -y`, `σ = -z + c(ω, t) κ(𝔼_μ[y])`, `f = 0`, `g(x, ν) = 𝔼_ν[x]`, with `c` the field of level
`K` alone and `κ` the clip to `[-1, 1]`. The coefficients see the backward component through
its mean only, and the forward component only through the terminal mean.

* (H.1) holds with `ξ₀ = 0`, `G = 1`, `α = 0`, `β₁ = 1/2`, `β₂ = 0`, `L = 1`, and (H.2) with the
  modulus `levelModulus`; the zero triple solves (1.1), so `R_π = 0`.
* On `π_N` the scheme has the solution `X_i = -y* t_i - S_i`, `Y_i = y*`, `Z = 0`, `M = 0`, with
  `S_i = ∑_{l<i} e_l |ΔB_l|` and `y* = -𝔼 S_N / 2`, as soon as `𝔼 S_N ≥ 2`: then `κ(y*) = -1`,
  the field reads the increment of the current step, `c(t_i) ΔB_i = e_i |ΔB_i|`, and
  `g(X_N, ℙ_{X_N}) = 𝔼 X_N = -y* - 𝔼 S_N = y*`. Its step extension is a literal member of `𝒮_N`.

The left side of the inequality is at least `β₁ ∑_i |y*|² τ_N = (𝔼 S_N)² / 8`, of order `4^K`;
the right side is at most `(𝔼 S_N)²/32` plus a small multiple of `4^K` and `16 C`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE.Acceptance

open Bridges

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean `ν ↦ ∫ x ∂ν` is measurable on the measures on `ℝ¹`. -/
lemma measurable_integral_vec :
    Measurable fun ν : Measure (Vec 1) => ∫ x, x ∂ν := by
  let κ : Kernel (Measure (Vec 1)) (Vec 1) := ⟨fun μ => μ, measurable_id⟩
  exact (continuous_id.stronglyMeasurable.integral_kernel (κ := κ)).measurable

lemma dirac_mem_P2 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (x : E) : Measure.dirac x ∈ P2 E := by
  refine ⟨inferInstance, ?_⟩
  rw [lintegral_dirac' _ (by fun_prop)]
  exact ENNReal.pow_lt_top enorm_lt_top

/-! ### The generator -/

section Generator

variable (S : BrownianSetting P 1)

/-- The generator of level `K`: `b = -y`, `σ = -z + c(ω, t) κ(𝔼_μ[y])`, `f = 0`,
`g(x, ν) = 𝔼_ν[x]`, with `c` the field of level `K` and `κ` the clip to `[-1, 1]`. -/
def meanClipGen (K : ℕ) : Generator Ω 1 1 1 where
  b _ _ θ _ := -θ.y
  σ ω t θ μ := -θ.z + (S.levelPart K ω t * clip ((∫ θ', θ'.y ∂μ) 0)) • Mat.identity 1
  f _ _ _ _ := 0
  g _ _ ν := ∫ x, x ∂ν

lemma meanClipGen_isMeasurable (K : ℕ) (T : ℝ) :
    (meanClipGen S K).IsMeasurable (m0 := ‹MeasurableSpace Ω›) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ t _ μ _ := by
    change Measurable fun p : Ω × Triple 1 1 1 =>
      -p.2.z + (S.levelPart K p.1 t * clip ((∫ θ', θ'.y ∂μ) 0)) • Mat.identity 1
    exact (Triple.continuous_z.measurable.comp measurable_snd).neg.add
      ((((measurable_levelPart_fix S K t).comp measurable_fst).mul_const _).smul_const _)
  f _ _ _ _ := measurable_const
  g _ _ := measurable_const

/-- The constants `G = 1`, `α = 0`, `β₁ = 1/2`, `β₂ = 0` satisfy the conditions of (H.1)(1). -/
lemma meanClip_monotonicityConstants :
    MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 2) 0 where
  rank := by simp
  alpha_nonneg := le_rfl
  beta₁_nonneg := by norm_num
  beta₂_nonneg := le_rfl
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt h := absurd h (lt_irrefl 1)
  alpha_pos_of_gt h := absurd h (lt_irrefl 1)
  beta₂_pos_of_gt h := absurd h (lt_irrefl 1)

/-- (H.1)(1) for `meanClipGen S K` with `G = 1`, `α = 0`, `β₁ = 1/2`, `β₂ = 0`. -/
lemma meanClipGen_monotone (K : ℕ) (T : ℝ) :
    MonotonicityH1 P T (meanClipGen S K) 1 0 (1 / 2) 0 where
  constants := meanClip_monotonicityConstants
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [meanClipGen, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one, neg_zero, add_zero, inner_zero_left,
      integral_zero, zero_mul, sub_zero]
    rw [integral_y_law hX₁ hY₁ hZ₁, integral_y_law hX₂ hY₂ hZ₂]
    set c : Ω → ℝ := fun ω => S.levelPart K ω t with hc
    set u := ∫ ω, Y₁ ω ∂P - ∫ ω, Y₂ ω ∂P with hu_def
    set a : ℝ := clip ((∫ ω, Y₁ ω ∂P) 0) - clip ((∫ ω, Y₂ ω ∂P) 0) with ha_def
    set I := Mat.identity 1
    have hδY := hY₁.sub hY₂
    have hδZ := hZ₁.sub hZ₂
    have hu : u = ∫ ω, Y₁ ω - Y₂ ω ∂P :=
      (integral_sub (hY₁.integrable (by norm_num)) (hY₂.integrable (by norm_num))).symm
    have eA : ∀ ω, ⟪-Y₁ ω - -Y₂ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have eB : ∀ ω, ⟪-Z₁ ω + (c ω * clip ((∫ ω, Y₁ ω ∂P) 0)) • I
        - (-Z₂ ω + (c ω * clip ((∫ ω, Y₂ ω ∂P) 0)) • I), Z₁ ω - Z₂ ω⟫_ℝ
        = -‖Z₁ ω - Z₂ ω‖ ^ 2 + (c ω * a) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      have e : -Z₁ ω + (c ω * clip ((∫ ω, Y₁ ω ∂P) 0)) • I
          - (-Z₂ ω + (c ω * clip ((∫ ω, Y₂ ω ∂P) 0)) • I)
          = -(Z₁ ω - Z₂ ω) + (c ω * a) • I := by
        rw [ha_def, mul_sub, sub_smul]; abel
      rw [e, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    simp only [eA, eB]
    have hcm : Measurable c := measurable_levelPart_fix S K t
    have hcb : ∀ ω, |c ω| ≤ 1 := fun ω => abs_levelPart_le_one S K ω t
    have iY : Integrable (fun ω => ‖Y₁ ω - Y₂ ω‖ ^ 2) P := hδY.integrable_norm_pow (by norm_num)
    have iZ : Integrable (fun ω => ‖Z₁ ω - Z₂ ω‖ ^ 2) P := hδZ.integrable_norm_pow (by norm_num)
    have iB0 : Integrable (fun ω => ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P :=
      (hδZ.integrable (by norm_num)).const_inner _
    have iB : Integrable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2 + (c ω * a) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P :=
      iZ.neg.add (iB0.bdd_mul (c := |a|) (hcm.mul_const _).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hcb ω)))
    have hpt : ∀ ω, -‖Z₁ ω - Z₂ ω‖ ^ 2 + (c ω * a) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ
        ≤ -(1 / 2) * ‖Z₁ ω - Z₂ ω‖ ^ 2 + 1 / 2 * a ^ 2 := fun ω => by
      have h1 : |⟪I, Z₁ ω - Z₂ ω⟫_ℝ| ≤ ‖Z₁ ω - Z₂ ω‖ := by
        have := abs_real_inner_le_norm I (Z₁ ω - Z₂ ω)
        rwa [norm_identity_one, one_mul] at this
      have h2 : |(c ω * a) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ| ≤ |a| * ‖Z₁ ω - Z₂ ω‖ := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (hcb ω)) h1 (abs_nonneg _)
          (abs_nonneg _)
      have h3 := abs_le.1 h2
      nlinarith [sq_nonneg (|a| - ‖Z₁ ω - Z₂ ω‖), sq_abs a]
    have hIB := integral_mono iB ((iZ.const_mul _).add (integrable_const _)) hpt
    rw [integral_add (iZ.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul] at hIB
    have ha : a ^ 2 ≤ ∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P := by
      have h1 : |a| ≤ ‖u‖ := by
        rw [ha_def]
        refine (abs_clip_sub_le _ _).trans ?_
        rw [← PiLp.sub_apply, ← hu_def, ← norm_vecOne_eq u]
      have h2 : ‖u‖ ^ 2 ≤ ∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P := by
        rw [hu]; exact norm_integral_sq_le hδY
      nlinarith [sq_abs a, abs_nonneg a, norm_nonneg u]
    rw [integral_neg]
    have hz0 : 0 ≤ ∫ ω, ‖Z₁ ω - Z₂ ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
    nlinarith
  terminal X₁ X₂ hX₁ hX₂ := by
    simp only [meanClipGen, toEuclideanLin_one_apply, zero_mul]
    have hm1 := hX₁.1.aemeasurable
    have hm2 := hX₂.1.aemeasurable
    rw [integral_law hm1 continuous_id, integral_law hm2 continuous_id]
    simp only [id]
    rw [integral_inner (hX₁.sub hX₂ |>.integrable (by norm_num)), ← integral_sub
      (hX₁.integrable (by norm_num)) (hX₂.integrable (by norm_num))]
    exact real_inner_self_nonneg

end Generator

end MVFBSDE.Acceptance
