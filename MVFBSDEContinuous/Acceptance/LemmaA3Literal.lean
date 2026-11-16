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
`K` alone and `κ` the clip to `[-1, 1]`. The driver and the terminal function see the forward
component only through its mean, so the backward equation of the scheme has deterministic data.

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
    set u := ∫ ω, Y₁ ω ∂P - ∫ ω, Y₂ ω ∂P with hu_def
    set a : ℝ := clip ((∫ ω, Y₁ ω ∂P) 0) - clip ((∫ ω, Y₂ ω ∂P) 0) with ha_def
    set I := Mat.identity 1
    have hδY := hY₁.sub hY₂
    have hδZ := hZ₁.sub hZ₂
    have hu : u = ∫ ω, Y₁ ω - Y₂ ω ∂P :=
      (integral_sub (hY₁.integrable (by norm_num)) (hY₂.integrable (by norm_num))).symm
    have eA : ∀ ω, ⟪-Y₁ ω - -Y₂ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have eB : ∀ ω, ⟪-Z₁ ω + (S.levelPart K ω t * clip ((∫ ω, Y₁ ω ∂P) 0)) • I
        - (-Z₂ ω + (S.levelPart K ω t * clip ((∫ ω, Y₂ ω ∂P) 0)) • I), Z₁ ω - Z₂ ω⟫_ℝ
        = -‖Z₁ ω - Z₂ ω‖ ^ 2 + (S.levelPart K ω t * a) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      have e : -Z₁ ω + (S.levelPart K ω t * clip ((∫ ω, Y₁ ω ∂P) 0)) • I
          - (-Z₂ ω + (S.levelPart K ω t * clip ((∫ ω, Y₂ ω ∂P) 0)) • I)
          = -(Z₁ ω - Z₂ ω) + (S.levelPart K ω t * a) • I := by
        rw [ha_def, mul_sub, sub_smul]; abel
      rw [e, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    simp only [eA, eB]
    set c : Ω → ℝ := fun ω => S.levelPart K ω t with hc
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
    have hIB := integral_mono iB (g := fun ω => -(1 / 2) * ‖Z₁ ω - Z₂ ω‖ ^ 2 + 1 / 2 * a ^ 2)
      ((iZ.const_mul _).add (integrable_const _)) hpt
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
    rw [integral_law hm1 (φ := fun x => x) continuous_id,
      integral_law hm2 (φ := fun x => x) continuous_id]
    have i1 : Integrable (fun ω => X₁ ω - X₂ ω) P := (hX₁.sub hX₂).integrable (by norm_num)
    rw [integral_inner i1, integral_sub (hX₁.integrable (by norm_num))
      (hX₂.integrable (by norm_num))]
    exact real_inner_self_nonneg


/-- (H.1)(2) for `meanClipGen S K` with `L = 1`. -/
lemma meanClipGen_lipschitz (K : ℕ) (T : ℝ) : LipschitzH1 P T (meanClipGen S K) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ h₁ μ₂ h₂ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ h₁ ν₂ h₂ => ?_⟩
    · have hy := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖-θ₁.y - -θ₂.y‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev, ← Triple.y_sub]
      linarith
    · have hm := norm_integral_sub_le_wasserstein2 h₁ h₂ Triple.yL Triple.norm_y_le
      simp only [Triple.yL_apply] at hm
      have hz := Triple.norm_z_le (θ₁ - θ₂)
      have hw := hW μ₁ μ₂
      have hc := abs_levelPart_le_one S K ω t
      have ha : |clip ((∫ θ', θ'.y ∂μ₁) 0) - clip ((∫ θ', θ'.y ∂μ₂) 0)|
          ≤ ‖∫ θ', θ'.y ∂μ₁ - ∫ θ', θ'.y ∂μ₂‖ := by
        refine (abs_clip_sub_le _ _).trans ?_
        rw [← PiLp.sub_apply, ← norm_vecOne_eq]
      have heq : (-θ₁.z + (S.levelPart K ω t * clip ((∫ θ', θ'.y ∂μ₁) 0)) • Mat.identity 1)
          - (-θ₂.z + (S.levelPart K ω t * clip ((∫ θ', θ'.y ∂μ₂) 0)) • Mat.identity 1)
          = -(θ₁ - θ₂).z + (S.levelPart K ω t * (clip ((∫ θ', θ'.y ∂μ₁) 0)
            - clip ((∫ θ', θ'.y ∂μ₂) 0))) • Mat.identity 1 := by
        simp only [Triple.z_sub, mul_sub, sub_smul]; abel
      change ‖(-θ₁.z + (S.levelPart K ω t * clip ((∫ θ', θ'.y ∂μ₁) 0)) • Mat.identity 1)
          - (-θ₂.z + (S.levelPart K ω t * clip ((∫ θ', θ'.y ∂μ₂) 0)) • Mat.identity 1)‖ ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, norm_identity_one, mul_one, Real.norm_eq_abs, abs_mul]
      have : |S.levelPart K ω t| * |clip ((∫ θ', θ'.y ∂μ₁) 0) - clip ((∫ θ', θ'.y ∂μ₂) 0)|
          ≤ (wasserstein2 μ₁ μ₂).toReal :=
        (mul_le_of_le_one_left (abs_nonneg _) hc).trans (ha.trans hm)
      linarith
    · have := hW μ₁ μ₂
      change ‖(0 : Vec 1) - 0‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · have hm := norm_integral_sub_le_wasserstein2 h₁ h₂ (ContinuousLinearMap.id ℝ (Vec 1))
        (fun x => le_rfl)
      simp only [ContinuousLinearMap.id_apply] at hm
      change ‖∫ x, x ∂ν₁ - ∫ x, x ∂ν₂‖ ≤ _
      nlinarith [norm_nonneg (x₁ - x₂)]

lemma integral_y_dirac (θ : Triple 1 1 1) : ∫ θ', θ'.y ∂(Measure.dirac θ) = θ.y :=
  integral_dirac _ _

/-- The part of (H.1)(3) on the coefficients holds for `meanClipGen S K` and every filtration:
its coefficients vanish at `(0, δ₀)`. -/
lemma meanClipGen_coeffIntegrability (K : ℕ) (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (meanClipGen S K) where
  b := fun _ _ => by simpa [meanClipGen] using memL2At_const (P := P) (0 : Vec 1)
  σ := fun _ _ => by
    simpa [meanClipGen, integral_y_dirac, clip_zero] using
      memL2At_const (P := P) (0 : Mat 1 1)
  f := fun _ _ => memL2At_const _
  g := memL2At_const _

/-- `meanClipGen S K` satisfies (H.1) with the initial value `0`, `G = 1`, `α = 0`, `β₁ = 1/2`,
`β₂ = 0` and `L = 1`, for every filtration. -/
theorem meanClipGen_assumptionH1 (K : ℕ) (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    AssumptionH1 P 𝓕 T 0 (meanClipGen S K) 1 0 (1 / 2) 0 1 where
  measurable := meanClipGen_isMeasurable S K T
  monotone := meanClipGen_monotone S K T
  lipschitz := meanClipGen_lipschitz S K T
  integrable := ⟨memL2At_const (0 : Vec 1), meanClipGen_coeffIntegrability S K 𝓕 T⟩

/-- `meanClipGen S K` satisfies (H.2) with the modulus `levelModulus`. -/
theorem meanClipGen_timeRegularity (K : ℕ) (T : ℝ) :
    TimeRegularity P T (meanClipGen S K) levelModulus where
  monotone := levelModulus_mono
  map_zero := levelModulus_zero
  continuousAt_zero := levelModulus_continuousAt_zero
  ae := ae_of_all _ fun ω t _ s _ θ μ _ => by
    refine ⟨by simp [meanClipGen], ?_, by simp [meanClipGen]⟩
    have heq : (meanClipGen S K).σ ω t θ μ - (meanClipGen S K).σ ω s θ μ
        = ((S.levelPart K ω t - S.levelPart K ω s) * clip ((∫ θ', θ'.y ∂μ) 0))
          • Mat.identity 1 := by
      simp only [meanClipGen]
      rw [sub_mul, sub_smul]
      abel
    rw [heq, enorm_smul, ← ofReal_norm (x := Mat.identity 1), norm_identity_one,
      ENNReal.ofReal_one, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_mul]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_abs_levelPart_sub_le S K ω t s)
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_clip_le_one _)

lemma meanClipGen_b_zero (K : ℕ) (ω : Ω) (s : ℝ) (μ : Measure (Triple 1 1 1)) :
    (meanClipGen S K).b ω s 0 μ = 0 := by
  simp [meanClipGen]

lemma law_const_zero : law P (fun _ : Ω => (0 : Triple 1 1 1)) = Measure.dirac 0 := by
  rw [law, Measure.map_const, measure_univ, one_smul]

/-- The zero triple solves (1.1) for `meanClipGen S K` with the initial value `0`. -/
theorem meanClipGen_solves (K : ℕ) (T : ℝ) :
    SolvesMVFBSDE S T 0 (meanClipGen S K) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  have htp : ∀ s, tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1)) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s
      = fun _ => 0 := fun s => funext fun _ => tripleMk_zero
  have hσ0 : (fun s ω => (meanClipGen S K).σ ω s
      (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1)) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1)) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s)))
      = fun _ _ => 0 := by
    funext s ω
    rw [htp, law_const_zero]
    simp [meanClipGen, clip_zero]
  have hσmem : IsItoIntegrand P S.filtration T fun s ω => (meanClipGen S K).σ ω s
      (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1)) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1)) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s)) := by
    rw [hσ0]; exact isItoIntegrand_zero _ _
  refine
    { X_mem := inM2_zero _ _
      Y_mem := inM2_zero _ _
      Z_mem := isItoIntegrand_zero _ _
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => by
        simp only [htp, meanClipGen_b_zero]; exact integrableOn_zero
      f_integrable := ae_of_all _ fun ω => integrableOn_zero
      forward := fun t _ => ?_
      backward := fun t _ => ?_ }
  · filter_upwards [itoIntegral_ae_zero S hσmem (fun s ω => congrFun (congrFun hσ0 s) ω) t]
      with ω hω
    rw [hω]
    simp [htp, meanClipGen_b_zero]
  · filter_upwards [itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T)
        (fun _ _ => rfl) t,
      itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T) (fun _ _ => rfl) T]
      with ω hω hωT
    rw [hω, hωT]
    have hl : law P (fun (_ : Ω) => (0 : Vec 1)) = Measure.dirac 0 := by
      rw [law, Measure.map_const, measure_univ, one_smul]
    simp [meanClipGen, hl]

lemma pathRegularity_zero_one (N : ℕ) :
    pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
      (fun _ _ => (0 : Mat 1 1)) = 0 := by
  simp [pathRegularity, zBar_zero, meanSq]

end Generator

/-! ### The solution of the scheme on the grid of level `K` -/

section Scheme

variable (S : BrownianSetting P 1)

/-- The backward value `y* = -𝔼 S_N / 2` of the solution of the scheme on `π_{N_K}`. -/
def mcY (K : ℕ) : ℝ := -a3mu S K / 2

/-- The forward component `X_i = -y* t_i - S_i` of the solution of the scheme on `π_{N_K}`. -/
def mcTX (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 1 :=
  fun i ω => (-mcY S K * (((i : ℕ) : ℝ) / lvlN K) - a3S S K i ω) • dcE

/-- The solution `(X, y*, 0, 0)` of the scheme on `π_{N_K}`. -/
def mcTuple (K : ℕ) : Tuple Ω 1 1 1 (64 ^ K) :=
  ⟨mcTX S K, fun _ _ => mcY S K • dcE, fun _ _ => 0, fun _ _ => 0⟩

lemma memLp_mcTX (K : ℕ) (i : Fin (64 ^ K + 1)) : MemLp (mcTX S K i) 2 P :=
  (memLp_top_const dcE).smul ((memLp_const _).sub (memLp_a3S S K i))

lemma integral_a3S (K i : ℕ) :
    ∫ ω, a3S S K i ω ∂P = ∑ l ∈ Finset.range i, detW K l * a3m S K l := by
  unfold a3S
  rw [integral_finsetSum _ fun l _ => (integrable_abs_dB S K l).const_mul _]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

lemma integral_a3S_last (K : ℕ) : ∫ ω, a3S S K (64 ^ K) ω ∂P = a3mu S K := integral_a3S S K _

/-- The tuple `mcTuple S K` lies in `𝒮_N` for the Brownian grid. -/
lemma mcTuple_inSN (K : ℕ) :
    InSN P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K)) (mcTuple S K) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K))
  refine ⟨fun i => ⟨?_, memLp_mcTX S K i⟩, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩
  rw [gridTime_lvl]
  exact ((measurable_const.sub (measurable_a3S S K i)).smul_const dcE).stronglyMeasurable

lemma mcTuple_Θ (K : ℕ) (i : Fin (64 ^ K)) :
    (mcTuple S K).Θ i = fun ω => Triple.mk (mcTX S K i.castSucc ω)
      ((fun _ => mcY S K • dcE : Ω → Vec 1) ω) ((fun _ => 0 : Ω → Mat 1 1) ω) := rfl

lemma integral_y_law_mcTuple (K : ℕ) (i : Fin (64 ^ K)) :
    ∫ θ', θ'.y ∂(law P ((mcTuple S K).Θ i)) = mcY S K • dcE := by
  rw [mcTuple_Θ, integral_y_law (memLp_mcTX S K _) (memLp_const _) (memLp_const _),
    integral_const, probReal_univ, one_smul]

/-- On the grid `π_{N_K}`, `K ≥ 1`, with `𝔼 S_N ≥ 2`, the tuple `(X, y*, 0, 0)` solves the scheme
(2.1) for `meanClipGen S K`, the initial value `0` and the Brownian driver. -/
theorem mcTuple_solvesScheme {K : ℕ} (hK : 1 ≤ K) (hμ : 2 ≤ a3mu S K) :
    SolvesScheme P 1 (64 ^ K) 0 (meanClipGen S K) (S.gridW 1 (64 ^ K)) (mcTuple S K) where
  forward i := ae_of_all _ fun ω => by
    have hy : mcY S K ≤ -1 := by unfold mcY; linarith
    have hτ : stepSize 1 (64 ^ K) = 1 / lvlN K := by unfold stepSize; rw [lvlN_cast]
    have hσ : (meanClipGen S K).σ ω (gridTime 1 (64 ^ K) i) ((mcTuple S K).Θ i ω)
        (law P ((mcTuple S K).Θ i)) = (S.levelPart K ω (i / lvlN K) * (-1)) • Mat.identity 1 := by
      change -((mcTuple S K).Θ i ω).z + (S.levelPart K ω (gridTime 1 (64 ^ K) i)
        * clip ((∫ θ', θ'.y ∂(law P ((mcTuple S K).Θ i))) 0)) • Mat.identity 1 = _
      rw [integral_y_law_mcTuple, smul_dcE_apply, clip_of_le_neg_one hy, gridTime_lvl]
      have hz : ((mcTuple S K).Θ i ω).z = 0 := rfl
      rw [hz, neg_zero, zero_add]
    have hb : (meanClipGen S K).b ω (gridTime 1 (64 ^ K) i) ((mcTuple S K).Θ i ω)
        (law P ((mcTuple S K).Θ i)) = -(mcY S K • dcE) := rfl
    rw [hb, hσ, mulVec_smul_identity, increment_gridW_lvl, hτ]
    change mcTX S K i.succ ω - mcTX S K i.castSucc ω = _
    unfold mcTX
    rw [Fin.val_succ, Fin.val_castSucc, a3S_succ, ← sub_smul, smul_neg, smul_smul, ← neg_smul,
      ← add_smul]
    congr 1
    have hl := levelPart_mul_dB S hK i ω
    have hN := (lvlN_pos K).ne'
    push_cast
    field_simp
    linear_combination (lvlN K) * hl
  backward i := ae_of_all _ fun ω => by
    change mcY S K • dcE - mcY S K • dcE = -(stepSize 1 (64 ^ K) • (0 : Vec 1))
      + Mat.mulVec 0 (increment (S.gridW 1 (64 ^ K)) i ω) + ((0 : Vec 1) - 0)
    simp [Mat.mulVec_zero_left]
  initial := ae_of_all _ fun ω => by
    change mcTX S K 0 ω = 0
    simp [mcTX, a3S]
  terminal := ae_of_all _ fun ω => by
    change mcY S K • dcE = ∫ x, x ∂(law P (mcTX S K (Fin.last (64 ^ K))))
    rw [integral_law (memLp_mcTX S K _).1.aemeasurable (φ := fun x => x) continuous_id]
    have e : (fun ω => mcTX S K (Fin.last (64 ^ K)) ω)
        = fun ω => (-mcY S K - a3S S K (64 ^ K) ω) • dcE := by
      funext ω
      simp only [mcTX, Fin.val_last]
      rw [lvlN_cast, div_self (lvlN_pos K).ne', mul_one]
    rw [e, integral_smul_const, integral_sub (integrable_const _)
      ((memLp_a3S S K _).integrable one_le_two), integral_const, probReal_univ, one_smul,
      integral_a3S_last]
    congr 1
    unfold mcY
    ring

end Scheme

/-! ### The inequality fails -/

section Refutation

variable (S : BrownianSetting P 1)

/-- `𝔼 S_N ≥ 2^{K'-1} 𝔼|G|` on the grid of level `K' + 1`. -/
lemma a3mu_ge (K' : ℕ) {g : ℝ} (hg_eq : gaussAbs = ENNReal.ofReal g) :
    2 ^ K' / 2 * g ≤ a3mu S (K' + 1) := by
  have hpt : ∀ ω, ∑ i ∈ Finset.range (8 * 32 ^ K'), (1 : ℝ≥0∞)
      * ENNReal.ofReal (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)
      ≤ ENNReal.ofReal (a3S S (K' + 1) (64 ^ (K' + 1)) ω) := fun ω => by
    simp only [one_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (lvlAmp_pos _).le (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := window_sum_le_detW S K' ω
    have h2 : ∑ l ∈ Finset.Ico (j0 (K' + 1)) (64 ^ (K' + 1)),
        detW (K' + 1) l * |dB S (K' + 1) l ω| ≤ a3S S (K' + 1) (64 ^ (K' + 1)) ω :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => Finset.mem_range.2 (Finset.mem_Ico.1 hl).2)
        fun _ _ _ => mul_nonneg (detW_nonneg _ _) (abs_nonneg _)
    linarith
  have h1 := (lintegral_window S K' (F := fun _ => 1) measurable_const).symm.trans_le
    (lintegral_mono hpt)
  rw [lintegral_const, measure_univ, mul_one, mul_one] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_a3S S _ _).integrable one_le_two)
    (ae_of_all _ fun ω => a3S_nonneg S _ _ ω), integral_a3S_last, hg_eq,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (a3mu_nonneg S _)).1 h1

omit [IsProbabilityMeasure P] in
lemma sum_const_mul_stepSize {N : ℕ} (hN : 1 ≤ N) (b : ℝ≥0∞) :
    ∑ _i : Fin N, b * ENNReal.ofReal (stepSize 1 N) = b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  unfold stepSize
  rw [mul_one_div_cancel hN'.ne', ENNReal.ofReal_one, mul_one]

lemma mc_δX_le (K : ℕ) (i : Fin (64 ^ K + 1)) (ω : Ω) :
    ‖(fun (_ : ℝ) (_ : Ω) => (0 : Vec 1)) (gridTime 1 (64 ^ K) i) ω - (mcTuple S K).X i ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * a3v S K ω + 2 * mcY S K ^ 2) := by
  change ‖(0 : Vec 1) - mcTX S K i ω‖ₑ ^ 2 ≤ _
  unfold mcTX
  rw [zero_sub, ← neg_smul, enorm_sq_smul_dcE]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold a3v
  have hi : (i : ℕ) ≤ 64 ^ K := Nat.lt_succ_iff.1 i.isLt
  have hS0 := a3S_nonneg S K i ω
  have hS1 := a3S_mono S K hi ω
  have ht0 : 0 ≤ ((i : ℕ) : ℝ) / lvlN K := div_nonneg (Nat.cast_nonneg _) (lvlN_pos K).le
  have ht1 : ((i : ℕ) : ℝ) / lvlN K ≤ 1 := by
    rw [div_le_one (lvlN_pos K), ← lvlN_cast]; exact_mod_cast hi
  set t := ((i : ℕ) : ℝ) / lvlN K
  set y := mcY S K
  have hyt : (y * t) ^ 2 ≤ y ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  nlinarith [sq_nonneg (y * t - a3S S K i ω), sq_nonneg (1 + a3S S K (64 ^ K) ω)]

lemma mc_δY (K : ℕ) (i : Fin (64 ^ K + 1)) (ω : Ω) :
    ‖(fun (_ : ℝ) (_ : Ω) => (0 : Vec 1)) (gridTime 1 (64 ^ K) i) ω - (mcTuple S K).Y i ω‖ₑ ^ 2
      = ENNReal.ofReal (mcY S K ^ 2) := by
  change ‖(0 : Vec 1) - mcY S K • dcE‖ₑ ^ 2 = _
  rw [zero_sub, ← neg_smul, enorm_sq_smul_dcE, neg_sq]

lemma mc_δZ (K : ℕ) (i : Fin (64 ^ K)) (ω : Ω) :
    ‖zBar P S.filtration 1 (64 ^ K) (fun _ _ => (0 : Mat 1 1)) i ω - (mcTuple S K).Z i ω‖ₑ ^ 2
      = 0 := by
  simp [zBar_zero, mcTuple]

lemma pow_eighth_mul_le (K' : ℕ) : (1 / 8 : ℝ) ^ (K' + 1) * (2 ^ K') ^ 2 ≤ 1 / 8 := by
  have e : (1 / 8 : ℝ) ^ (K' + 1) * (2 ^ K') ^ 2 = 1 / 8 * (1 / 2) ^ K' := by
    rw [← pow_mul, mul_comm K' 2, pow_mul, pow_succ, mul_comm _ (1 / 8 : ℝ), mul_assoc,
      ← mul_pow]
    norm_num
  rw [e]
  have : (1 / 2 : ℝ) ^ K' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- The inequality of Lemma A.3 fails for the zero solution of (1.1) and the solution of the
scheme of level `K' + 1`, for `ε₁ = 1/8`, `ε₂ = g²/320` with `g = 𝔼|G|`, once
`g² 4^{K'} > 128 (1 + 18 C)`. -/
lemma mc_bound_fails (K' : ℕ) {C g : ℝ} (hC : 0 < C) (hg : 0 < g) (hg1 : g ≤ 1)
    (hg_eq : gaussAbs = ENNReal.ofReal g) (hK : 128 * (1 + 18 * C) < g ^ 2 * (2 ^ K') ^ 2) :
    ¬ PaperSpec.AprioriTimeErrorBound P S.filtration 1 (64 ^ (K' + 1))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 2) 0 (1 / 8) (g ^ 2 / 320) C levelModulus
      (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))
      (mcTuple S (K' + 1)) := by
  intro key
  unfold PaperSpec.AprioriTimeErrorBound at key
  dsimp only at key
  simp only [Matrix.transpose_one, toEuclideanLin_one_apply, Mat.leftMul_one] at key
  have hN1 : 1 ≤ 64 ^ (K' + 1) := Nat.one_le_pow _ _ (by norm_num)
  set q := a3q S (K' + 1) with hq
  set μ := a3mu S (K' + 1) with hμ
  set y := mcY S (K' + 1) with hy
  set A : ℝ := (2 ^ K') ^ 2 with hA
  set s : ℝ := (1 / 8) ^ (K' + 1) with hs_def
  have hτ : stepSize 1 (64 ^ (K' + 1)) = 1 / lvlN (K' + 1) := by
    unfold stepSize; rw [lvlN_cast]
  have hs : Real.sqrt (stepSize 1 (64 ^ (K' + 1))) = s := by rw [hτ, sqrt_inv_lvlN]
  have hq0 : 0 ≤ q := a3q_nonneg S _
  have hμ0 : 0 ≤ μ := a3mu_nonneg S _
  have hqle : q ≤ 2 + 2 * A := a3q_le S K'
  have hμle : μ ≤ 2 ^ K' := a3mu_le S K'
  have hμge : 2 ^ K' / 2 * g ≤ μ := a3mu_ge S K' hg_eq
  have hy2 : y ^ 2 = μ ^ 2 / 4 := by rw [hy, mcY]; ring
  have hA0 : 0 ≤ A := by positivity
  have hyA : y ^ 2 ≤ A / 4 := by
    rw [hy2, hA]; nlinarith [pow_le_pow_left₀ hμ0 hμle 2]
  have hyA' : g ^ 2 * A / 16 ≤ y ^ 2 := by
    rw [hy2, hA]
    have h0 : 0 ≤ 2 ^ K' / 2 * g := by positivity
    have := pow_le_pow_left₀ h0 hμge 2
    nlinarith
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 8 := by
    rw [hs_def, pow_succ]
    have : (1 / 8 : ℝ) ^ K' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hsA : s * A ≤ 1 / 8 := pow_eighth_mul_le K'
  have hg2 : 0 < g ^ 2 := by positivity
  have hg21 : g ^ 2 ≤ 1 := by nlinarith
  -- the three bounds on the right side, as real numbers
  set r1 : ℝ := 2 * (g ^ 2 / 320) * q + (1 / 8 * y ^ 2 + 2 * (g ^ 2 / 320) * y ^ 2) with hr1
  set r3 : ℝ := C * s * (2 * q + 3 * y ^ 2) with hr3
  have hr1nn : 0 ≤ r1 := by rw [hr1]; positivity
  have hr3nn : 0 ≤ r3 := by rw [hr3]; positivity
  have hreal : r1 + 16 * C + r3 < y ^ 2 / 2 := by
    have a1 : g ^ 2 * q ≤ g ^ 2 * (2 + 2 * A) := mul_le_mul_of_nonneg_left hqle hg2.le
    have a2 : g ^ 2 * y ^ 2 ≤ g ^ 2 * (A / 4) := mul_le_mul_of_nonneg_left hyA hg2.le
    have a3 : C * s * q ≤ C * s * (2 + 2 * A) := mul_le_mul_of_nonneg_left hqle (by positivity)
    have a4 : C * s * y ^ 2 ≤ C * s * (A / 4) := mul_le_mul_of_nonneg_left hyA (by positivity)
    have a5 : C * s ≤ C * (1 / 8) := mul_le_mul_of_nonneg_left hs1 hC.le
    have a6 : C * (s * A) ≤ C * (1 / 8) := mul_le_mul_of_nonneg_left hsA hC.le
    rw [hr1, hr3]
    nlinarith
  have hDU : ENNReal.ofReal (r1 + 16 * C + r3) < ENNReal.ofReal (y ^ 2 / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hreal
  have hsum : ENNReal.ofReal r1 + ENNReal.ofReal (16 * C) + ENNReal.ofReal r3
      = ENNReal.ofReal (r1 + 16 * C + r3) := by
    rw [← ENNReal.ofReal_add hr1nn (by positivity), ← ENNReal.ofReal_add (by positivity) hr3nn]
  refine absurd (le_trans ?_ (key.trans (le_trans (add_le_add (add_le_add
    (?_ : _ ≤ ENNReal.ofReal r1) (?_ : _ ≤ ENNReal.ofReal (16 * C)))
    (?_ : _ ≤ ENNReal.ofReal r3)) (le_of_eq hsum)))) (not_le.2 hDU)
  · -- the left side
    refine le_trans ?_ le_add_self
    rw [← sum_const_mul_stepSize hN1 (ENNReal.ofReal (y ^ 2 / 2))]
    refine Finset.sum_le_sum fun i _ => mul_le_mul' ?_ le_rfl
    calc ENNReal.ofReal (y ^ 2 / 2) = ∫⁻ _, ENNReal.ofReal (y ^ 2 / 2) ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun ω => by
          rw [mc_δY, mc_δZ, add_zero, ENNReal.ofReal_zero, zero_mul, zero_add,
            ← ENNReal.ofReal_mul (by norm_num)]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · -- the terms with `ε₁`, `ε₂`
    refine sum_mul_stepSize_le hN1 _ fun i => ?_
    refine le_trans (lintegral_mono fun ω => ?_) (le_of_eq (lintegral_affine_a3v S (K' + 1)
      (a := 2 * (g ^ 2 / 320)) (b := 1 / 8 * y ^ 2 + 2 * (g ^ 2 / 320) * y ^ 2)
      (by positivity) (by positivity)))
    rw [mc_δY, mc_δZ, add_zero]
    refine le_trans (add_le_add le_rfl (mul_le_mul' le_rfl (mc_δX_le S (K' + 1) i.castSucc ω)))
      (le_of_eq ?_)
    have hv := a3v_nonneg S (K' + 1) ω
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · -- the term with `ω̄(τ)² + R_π`
    have hρ : levelModulus (ENNReal.ofReal (stepSize 1 (64 ^ (K' + 1)))) ^ 2 ≤ 16 := by
      calc levelModulus (ENNReal.ofReal (stepSize 1 (64 ^ (K' + 1)))) ^ 2 ≤ 4 ^ 2 := by
            gcongr; exact levelModulus_le_four _
        _ = 16 := by norm_num
    rw [pathRegularity_zero_one, add_zero, show (16 : ℝ) * C = C * 16 by ring,
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl hρ
  · -- the term with `τ^{1/2}`
    have hM : meanSq P ((mcTuple S (K' + 1)).M (Fin.last (64 ^ (K' + 1)))) = 0 := by
      simp [meanSq, mcTuple]
    have e : ENNReal.ofReal r3 = ENNReal.ofReal C
        * ENNReal.ofReal (Real.sqrt (stepSize 1 (64 ^ (K' + 1))))
        * ENNReal.ofReal (2 * q + 3 * y ^ 2) := by
      rw [hs, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity), hr3]
    rw [e, hM, add_zero]
    refine mul_le_mul' le_rfl (sum_mul_stepSize_le hN1 _ fun i => ?_)
    refine le_trans (lintegral_mono fun ω => ?_) (le_of_eq (lintegral_affine_a3v S (K' + 1)
      (a := 2) (b := 3 * y ^ 2) (by norm_num) (by positivity)))
    rw [mc_δY, mc_δZ, add_zero]
    refine le_trans (add_le_add (mc_δX_le S (K' + 1) i.castSucc ω) le_rfl) (le_of_eq ?_)
    have hv := a3v_nonneg S (K' + 1) ω
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- For `g > 0` and `C` there is `K'` with `128 (1 + 18 C) < g² 4^{K'}`. -/
lemma exists_mc_level {g : ℝ} (hg : 0 < g) (C : ℝ) :
    ∃ K' : ℕ, 128 * (1 + 18 * C) < g ^ 2 * (2 ^ K') ^ 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (128 * (1 + 18 * C) / g ^ 2)
    (by norm_num : (1 : ℝ) < 4)
  refine ⟨n, ?_⟩
  have e : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  have := (div_lt_iff₀ hg2).1 hn
  linarith

/-- Lemma A.3 as printed, read literally with the solution space of Definition 2.1 on `[0, T]`,
fails on the completed Wiener space with its augmented filtration. For `ε₁ = 1/8`,
`ε₂ = g²/320`, `g = 𝔼|G|`, and every `C`, there is a level `K` such that the generator
`meanClipGen S K` satisfies (H.1) with `ξ₀ = 0`, `G = I_1`, `α = 0`, `β₁ = 1/2`, `β₂ = 0`, `L = 1`
and (H.2), the zero triple solves (1.1), the scheme (2.1) on `π_{64^K}` has a solution whose step
extension lies in the literal `𝒮_N` with `M = 0`, and the inequality of the lemma fails. -/
theorem a_prior_time_error_literal_admissible : ¬ PaperSpec.a_prior_time_error_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have hg1 : gaussAbs ≤ 1 := gaussAbs_le_one S
  have hgtop : gaussAbs ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hg1
  have hg_eq : gaussAbs = ENNReal.ofReal gaussAbs.toReal := (ENNReal.ofReal_toReal hgtop).symm
  have hg : 0 < gaussAbs.toReal := ENNReal.toReal_pos gaussAbs_pos.ne' hgtop
  have hg1' : gaussAbs.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact hg1)
  obtain ⟨C, hC, hall⟩ := h 1 1 one_pos one_pos 1 one_pos 1 0 (1 / 2) 0 1
    (1 / 8) (gaussAbs.toReal ^ 2 / 320) (by norm_num) (by positivity)
  obtain ⟨K', hK⟩ := exists_mc_level hg C
  have hN1 : 1 ≤ 64 ^ (K' + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hμ2 : 2 ≤ a3mu S (K' + 1) := by
    have h1 := a3mu_ge S K' hg_eq
    have h2 : (2 ^ K' / 2 * gaussAbs.toReal) ^ 2 = gaussAbs.toReal ^ 2 * (2 ^ K') ^ 2 / 4 := by
      ring
    have h3 : 0 ≤ 2 ^ K' / 2 * gaussAbs.toReal := by positivity
    nlinarith [pow_le_pow_left₀ h3 h1 2]
  obtain ⟨hlit, e⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (mcTuple_inSN S (K' + 1)) rfl S.W
  have key := hall 1 one_pos Ω P S 0 (meanClipGen S (K' + 1))
    (meanClipGen_assumptionH1 S (K' + 1) _ 1) levelModulus
    (meanClipGen_timeRegularity S (K' + 1) 1) (64 ^ (K' + 1)) hN1 _ _ _
    (meanClipGen_solves S (K' + 1) 1) _ _ _ _ hlit
    (by rw [e]; exact mcTuple_solvesScheme S (by omega) hμ2)
  rw [e] at key
  exact mc_bound_fails S K' hC hg hg1' hg_eq hK key

end Refutation

/-! ### Adapted coefficients -/

/-- Lemma A.3 read literally, with adapted coefficients: the grid tuple of a member of the
literal `𝒮_N` lies in the Lean `𝒮_N`, where `a_prior_time_error_adapted` applies. -/
theorem a_prior_time_error_literal_adapted : PaperSpec.a_prior_time_error_literal_adapted := by
  intro n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  obtain ⟨C, hC, hall⟩ := a_prior_time_error_adapted n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  refine ⟨C, hC, ?_⟩
  intro d hd Ω _ P _ S ξ₀ gen hH had ρ hρ N hN X Y Z hsol Xπ Yπ Zπ Mπ hlit hs
  exact hall d hd Ω P S ξ₀ gen hH had ρ hρ N hN X Y Z hsol _ ⟨hlit.inSN hT.le hN, hs⟩

/-! ### Witnesses and the setting -/

/-- The hypotheses of Lemma A.3 read literally with adapted coefficients,
`a_prior_time_error_literal_adapted`, hold together at the instance of
`a_prior_time_error_adapted_hypotheses`: on every grid the step extension of the solution
`termTuple S 1 N` of (2.1), whose `M` is `0`, is a member of the literal `𝒮_N`. -/
theorem a_prior_time_error_literal_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 N S.W (stepExtension 1 N (termTuple S 1 N).X)
          (stepExtension 1 N (termTuple S 1 N).Y)
          (stepExtension 1 N (Fin.snoc (termTuple S 1 N).Z 0))
          (stepExtension 1 N (termTuple S 1 N).M) ∧
        SolvesScheme P 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (literalTuple 1 N (stepExtension 1 N (termTuple S 1 N).X)
            (stepExtension 1 N (termTuple S 1 N).Y)
            (stepExtension 1 N (Fin.snoc (termTuple S 1 N).Z 0))
            (stepExtension 1 N (termTuple S 1 N).M)) := by
  obtain ⟨Ω, _, P, _, S, hc, hH, had, hρ, hsol, hY, hu⟩ := a_prior_time_error_adapted_hypotheses
  refine ⟨Ω, _, P, inferInstance, S, hc, hH, had, hρ, hsol, hY, fun N hN => ?_⟩
  obtain ⟨hlit, e⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN (hu N hN).1 rfl S.W
  exact ⟨hlit, by rw [e]; exact (hu N hN).2⟩

/-- The hypotheses of Lemma A.3 as printed read literally, `a_prior_time_error_literal`, hold
together at the instance of `a_prior_time_error_literal_adapted_hypotheses`. -/
theorem a_prior_time_error_literal_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 N S.W (stepExtension 1 N (termTuple S 1 N).X)
          (stepExtension 1 N (termTuple S 1 N).Y)
          (stepExtension 1 N (Fin.snoc (termTuple S 1 N).Z 0))
          (stepExtension 1 N (termTuple S 1 N).M) ∧
        SolvesScheme P 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (literalTuple 1 N (stepExtension 1 N (termTuple S 1 N).X)
            (stepExtension 1 N (termTuple S 1 N).Y)
            (stepExtension 1 N (Fin.snoc (termTuple S 1 N).Z 0))
            (stepExtension 1 N (termTuple S 1 N).M)) := by
  obtain ⟨Ω, _, P, _, S, hc, hH, -, hρ, hsol, hY, hu⟩ :=
    a_prior_time_error_literal_adapted_hypotheses
  exact ⟨Ω, _, P, inferInstance, S, hc, hH, hρ, hsol, hY, hu⟩

section Setting

variable (S : BrownianSetting P 1)

/-- The coefficients of `meanClipGen S K` are measurable jointly in `(ω, t, θ, μ)`. -/
theorem meanClipGen_jointlyMeasurable (K : ℕ) :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (meanClipGen S K).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (meanClipGen S K).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (meanClipGen S K).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => (meanClipGen S K).g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hωt : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hμ0 : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      (∫ θ', θ'.y ∂p.2.2.2) 0 :=
    ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.measurable).comp
      (measurable_integral_y.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine ⟨(Triple.continuous_y.measurable.comp hθ).neg, ?_, measurable_const,
    measurable_integral_vec.comp (measurable_snd.comp measurable_snd)⟩
  change Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
    -p.2.2.1.z + (S.levelPart K p.1 p.2.1 * clip ((∫ θ', θ'.y ∂p.2.2.2) 0)) • Mat.identity 1
  exact (Triple.continuous_z.measurable.comp hθ).neg.add
    ((((S.measurable_levelPart K).comp hωt).mul
      (continuous_clip.measurable.comp hμ0)).smul_const _)

/-- The coefficients of `meanClipGen S 1` are not adapted: `σ(·, 33/64, 0, μ)` with `𝔼_μ[y] = -1`
is `-sgn⁺(B_{34/64} - B_{33/64}) / 2`, which no function measurable for `𝔽_{33/64}` equals almost
surely. -/
theorem not_meanClipGen_isAdapted : ¬ (meanClipGen S 1).IsAdapted S.filtration 1 := by
  intro h
  set t : ℝ := 33 / 64
  set μ₀ : Measure (Triple 1 1 1) := Measure.dirac (Triple.mk 0 ((-1 : ℝ) • dcE) 0)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have hm := (h.σ t ht μ₀ (dirac_mem_P2 _)).comp
    (measurable_prodMk_right (m := S.filtration t) (y := (0 : Triple 1 1 1)))
  have hF : Measurable[S.filtration t] fun ω =>
      -2 * ((meanClipGen S 1).σ ω t 0 μ₀) (0, 0) :=
    (((EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) :
      Mat 1 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        hm.stronglyMeasurable).measurable).const_mul (-2)
  refine S.not_aeEq_incSign (s := t) (t := 34 / 64) (u := t) (by norm_num [t]) (by norm_num [t])
    le_rfl hF (ae_of_all _ fun ω => ?_)
  have hin : InLevel 1 t := ⟨le_rfl, by norm_num [lvlLo, t], by norm_num [lvlLo, t]⟩
  have hpart : S.levelPart 1 ω t = S.levelSign ω t := by
    unfold BrownianSetting.levelSign; rw [level_eq hin]
  have hσ : ((meanClipGen S 1).σ ω t 0 μ₀) (0, 0) = -S.levelSign ω t := by
    change (-(0 : Triple 1 1 1).z + (S.levelPart 1 ω t * clip ((∫ θ', θ'.y ∂μ₀) 0))
      • Mat.identity 1) (0, 0) = _
    rw [integral_y_dirac, Triple.y_mk, smul_dcE_apply, clip_of_le_neg_one le_rfl, hpart]
    simp [Mat.identity]
  simp only [hσ, t, levelSign_33]
  ring

/-- `𝔼 S_N ≥ 2` on every grid of level `K` from some level on. -/
lemma exists_a3mu_ge_two : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 2 ≤ a3mu S K := by
  have hg1 : gaussAbs ≤ 1 := gaussAbs_le_one S
  have hgtop : gaussAbs ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hg1
  have hg_eq : gaussAbs = ENNReal.ofReal gaussAbs.toReal := (ENNReal.ofReal_toReal hgtop).symm
  have hg : 0 < gaussAbs.toReal := ENNReal.toReal_pos gaussAbs_pos.ne' hgtop
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / gaussAbs.toReal) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, fun K hK => ?_⟩
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have h1 := a3mu_ge S K' hg_eq
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ K' := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 := (div_lt_iff₀ hg).1 (hn.trans_le h2)
  nlinarith

/-- The counterexample of this file lies in the paper's class. The space is complete, every
`𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration;
for every level `K ≥ 1` the coefficients of `meanClipGen S K` are measurable jointly in
`(ω, t, θ, μ)` and satisfy (H.1) with the initial value `0` and (H.2), the zero triple solves
(1.1), and, once `𝔼 S_N ≥ 2` (which holds from some level on), the scheme (2.1) on `π_{64^K}`
has a solution whose step extension, with `M = 0`, is a member of the literal `𝒮_N` for the
Brownian motion; the coefficients of level `1` are not adapted. The generator depends on the
level: the constant of Lemma A.3 comes before it. -/
theorem lemmaA3_literal_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ¬ (meanClipGen S 1).IsAdapted S.filtration 1 ∧
      (∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 2 ≤ a3mu S K) ∧
      ∀ K : ℕ, 1 ≤ K →
        ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (meanClipGen S K).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (meanClipGen S K).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (meanClipGen S K).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
            (meanClipGen S K).g p.1 p.2.1 p.2.2)) ∧
        AssumptionH1 P S.filtration 1 0 (meanClipGen S K) 1 0 (1 / 2) 0 1 ∧
        TimeRegularity P 1 (meanClipGen S K) levelModulus ∧
        SolvesMVFBSDE S 1 0 (meanClipGen S K) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
        (2 ≤ a3mu S K →
          LiteralInSN P S.filtration 1 (64 ^ K) S.W (stepExtension 1 (64 ^ K) (mcTuple S K).X)
            (stepExtension 1 (64 ^ K) (mcTuple S K).Y)
            (stepExtension 1 (64 ^ K) (Fin.snoc (mcTuple S K).Z 0))
            (stepExtension 1 (64 ^ K) (mcTuple S K).M) ∧
          SolvesScheme P 1 (64 ^ K) 0 (meanClipGen S K) (S.gridW 1 (64 ^ K))
            (literalTuple 1 (64 ^ K) (stepExtension 1 (64 ^ K) (mcTuple S K).X)
              (stepExtension 1 (64 ^ K) (mcTuple S K).Y)
              (stepExtension 1 (64 ^ K) (Fin.snoc (mcTuple S K).Z 0))
              (stepExtension 1 (64 ^ K) (mcTuple S K).M))) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    not_meanClipGen_isAdapted S, exists_a3mu_ge_two S, fun K hK =>
      ⟨meanClipGen_jointlyMeasurable S K, meanClipGen_assumptionH1 S K _ 1,
        meanClipGen_timeRegularity S K 1, meanClipGen_solves S K 1, fun hμ => ?_⟩⟩
  have hN : 1 ≤ 64 ^ K := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hlit, e⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN (mcTuple_inSN S K) rfl S.W
  exact ⟨hlit, by rw [e]; exact mcTuple_solvesScheme S hK hμ⟩

end Setting

end MVFBSDE.Acceptance
