/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.FutureGrowth
import MVFBSDEContinuous.Examples.HiddenGrowth

/-!
# A diffusion coefficient with a random factor and a clipped state

In dimensions `n = m = d = 1`, for a random field `c : Ω → ℝ → ℝ` with `|c| ≤ 1`, the generator
`clipGrowth c` has `b = 0`, `σ(ω, t, x, y, z, μ) = -z + c(ω, t) κ(x)`, `f = x` and `g = x`, with
`κ` the clip to `[-1, 1]`. It is `cGrowthGenerator` of `MVFBSDE.Examples.FutureGrowth` with the
state clipped, so that its time oscillation `|c(t) - c(s)| |κ(x)|` is bounded uniformly in the
state, as (H.2) asks.

* `clipGrowth_assumptionH1`: (H.1) with the initial value `0`, `G = I_1`, `α = 1`, `β₁ = 0`,
  `β₂ = 3/4`, `L = 2`, on every probability space and for every filtration.
* `clipGrowth_timeRegularity`: (H.2) with a modulus that bounds the time oscillation of `c`.
* `clipGrowth_jointlyMeasurable`: joint measurability in `(ω, t, θ, μ)`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The generator in dimension one with `b = 0`, `σ = -z + c(ω, t) κ(x)`, `f = x`, `g = x`. -/
def clipGrowth (c : Ω → ℝ → ℝ) : Generator Ω 1 1 1 where
  b _ _ _ _ := 0
  σ ω t θ _ := -θ.z + (c ω t * clip (θ.x 0)) • Mat.identity 1
  f _ _ θ _ := θ.x
  g _ x _ := x

variable {c : Ω → ℝ → ℝ}

omit [MeasurableSpace Ω] in
lemma abs_mul_clip_sub_le (habs : ∀ ω t, |c ω t| ≤ 1) (ω : Ω) (t : ℝ) (u v : Vec 1) :
    |c ω t * (clip (u 0) - clip (v 0))| ≤ ‖u - v‖ := by
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (habs ω t)).trans ((abs_clip_sub_le _ _).trans ?_)
  have := abs_coord_le (u - v)
  simpa using this

/-- `clipGrowth c` is measurable in `(ω, θ)` when every `c(·, t)` is measurable. -/
lemma clipGrowth_isMeasurable (hc : ∀ t, Measurable fun ω => c ω t) (T : ℝ) :
    (clipGrowth c).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ := measurable_const
  σ t _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg.add
    (Measurable.smul_const (((hc t).comp measurable_fst).mul (continuous_clip.measurable.comp
      (continuous_coord.measurable.comp (Triple.continuous_x.measurable.comp measurable_snd)))) _)
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

/-- `clipGrowth c` satisfies (H.1)(2) with `L = 2` when `|c| ≤ 1`. -/
lemma clipGrowth_lipschitz (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (clipGrowth c) 2 where
  nonneg := zero_le_two
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := hW μ₁ μ₂
      change ‖(0 : Vec 1) - 0‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · have hz := Triple.norm_z_le (θ₁ - θ₂)
      have hx := Triple.norm_x_le (θ₁ - θ₂)
      have hcx := abs_mul_clip_sub_le habs ω t θ₁.x θ₂.x
      rw [← Triple.x_sub] at hcx
      have := hW μ₁ μ₂
      have heq : (-θ₁.z + (c ω t * clip (θ₁.x 0)) • Mat.identity 1)
          - (-θ₂.z + (c ω t * clip (θ₂.x 0)) • Mat.identity 1)
          = -(θ₁ - θ₂).z + (c ω t * (clip (θ₁.x 0) - clip (θ₂.x 0))) • Mat.identity 1 := by
        simp only [Triple.z_sub, mul_sub, sub_smul]; abel
      change ‖(-θ₁.z + (c ω t * clip (θ₁.x 0)) • Mat.identity 1)
          - (-θ₂.z + (c ω t * clip (θ₂.x 0)) • Mat.identity 1)‖ ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, norm_identity_one, mul_one, Real.norm_eq_abs]
      linarith
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖θ₁.x - θ₂.x‖ ≤ _
      rw [← Triple.x_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW ν₁ ν₂
      change ‖x₁ - x₂‖ ≤ _
      nlinarith [norm_nonneg (x₁ - x₂)]

/-- `clipGrowth c` satisfies (H.1)(1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4` when every
`c(·, t)` is measurable and `|c| ≤ 1`. -/
lemma clipGrowth_monotone (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    MonotonicityH1 P T (clipGrowth c) 1 1 0 (3 / 4) where
  constants := monotonicityConstants_growth
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [clipGrowth, Triple.x_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one, sub_self, inner_zero_left, integral_zero,
      zero_add, neg_zero, zero_mul, zero_sub]
    set I := Mat.identity 1
    have hσ : ∀ ω, ⟪(-Z₁ ω + (c ω t * clip (X₁ ω 0)) • I) - (-Z₂ ω + (c ω t * clip (X₂ ω 0)) • I),
        Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2
          + (c ω t * (clip (X₁ ω 0) - clip (X₂ ω 0))) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      have : (-Z₁ ω + (c ω t * clip (X₁ ω 0)) • I) - (-Z₂ ω + (c ω t * clip (X₂ ω 0)) • I)
          = -(Z₁ ω - Z₂ ω) + (c ω t * (clip (X₁ ω 0) - clip (X₂ ω 0))) • I := by
        rw [mul_sub, sub_smul]; abel
      rw [this, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hσ, hX, integral_neg]
    have iX := integrable_norm_sq_sub hX₁ hX₂
    have iZ := integrable_norm_sq_sub hZ₁ hZ₂
    have hb : ∀ ω, |(c ω t * (clip (X₁ ω 0) - clip (X₂ ω 0))) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ|
        ≤ ‖X₁ ω - X₂ ω‖ * ‖Z₁ ω - Z₂ ω‖ := fun ω => by
      rw [abs_mul]
      have h2 := abs_real_inner_le_norm I (Z₁ ω - Z₂ ω)
      rw [norm_identity_one, one_mul] at h2
      exact mul_le_mul (abs_mul_clip_sub_le habs ω t _ _) h2 (abs_nonneg _) (norm_nonneg _)
    have hpt : ∀ ω, -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (clip (X₁ ω 0) - clip (X₂ ω 0))) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ
        ≤ (1 / 4) * ‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      nlinarith [abs_le.1 (hb ω), sq_nonneg (‖X₁ ω - X₂ ω‖ / 2 - ‖Z₁ ω - Z₂ ω‖)]
    have hcl : ∀ (U : Ω → Vec 1), AEStronglyMeasurable U P →
        AEStronglyMeasurable (fun ω => clip (U ω 0)) P := fun U hU =>
      continuous_clip.comp_aestronglyMeasurable (continuous_coord.comp_aestronglyMeasurable hU)
    have hmeas : AEStronglyMeasurable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (clip (X₁ ω 0) - clip (X₂ ω 0))) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P :=
      iZ.1.neg.add ((((hc t).aestronglyMeasurable.mul
        ((hcl _ hX₁.1).sub (hcl _ hX₂.1))).mul
        (aestronglyMeasurable_const.inner (hZ₁.sub hZ₂).1)))
    have ia : Integrable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (clip (X₁ ω 0) - clip (X₂ ω 0))) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P := by
      refine Integrable.mono' ((iX.add iZ).add iZ) hmeas (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hb ω, sq_nonneg (‖X₁ ω - X₂ ω‖ - ‖Z₁ ω - Z₂ ω‖)]
    have hmono := integral_mono ia (iX.const_mul (1 / 4)) hpt
    rw [integral_const_mul] at hmono
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [clipGrowth, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

/-- The part of (H.1)(3) on the coefficients holds for `clipGrowth c` and every filtration: its
coefficients vanish at the origin. -/
lemma clipGrowth_coeffIntegrability (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (clipGrowth c) where
  b := fun _ _ => memL2At_const _
  σ := fun _ _ => by
    simpa [clipGrowth, clip_zero] using memL2At_const (P := P) (0 : Mat 1 1)
  f := fun _ _ => by simpa [clipGrowth] using memL2At_const (P := P) (0 : Vec 1)
  g := memL2At_const _

/-- `clipGrowth c` satisfies (H.1) with the initial value `0`, `G = I_1`, `α = 1`, `β₁ = 0`,
`β₂ = 3/4` and `L = 2`, for every filtration. -/
theorem clipGrowth_assumptionH1 (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    AssumptionH1 P 𝓕 T 0 (clipGrowth c) 1 1 0 (3 / 4) 2 where
  measurable := clipGrowth_isMeasurable hc T
  monotone := clipGrowth_monotone hc habs P T
  lipschitz := clipGrowth_lipschitz habs P T
  integrable := ⟨memL2At_const _, clipGrowth_coeffIntegrability P 𝓕 T⟩

/-- `clipGrowth c` satisfies (H.2) with a modulus `ρ` that bounds the oscillation of `c` in time
for every `ω`. -/
theorem clipGrowth_timeRegularity {ρ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone ρ) (h0 : ρ 0 = 0)
    (hcont : ContinuousAt ρ 0)
    (hρ : ∀ ω t s, ENNReal.ofReal |c ω t - c ω s| ≤ ρ (ENNReal.ofReal |t - s|))
    (P : Measure Ω) (T : ℝ) : TimeRegularity P T (clipGrowth c) ρ where
  monotone := hmono
  map_zero := h0
  continuousAt_zero := hcont
  ae := ae_of_all _ fun ω t _ s _ θ μ _ => by
    refine ⟨by simp [clipGrowth], ?_, by simp [clipGrowth]⟩
    have heq : (clipGrowth c).σ ω t θ μ - (clipGrowth c).σ ω s θ μ
        = ((c ω t - c ω s) * clip (θ.x 0)) • Mat.identity 1 := by
      simp only [clipGrowth]
      rw [sub_mul, sub_smul]
      abel
    rw [heq, enorm_smul, ← ofReal_norm (x := Mat.identity 1), norm_identity_one,
      ENNReal.ofReal_one, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_mul]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hρ ω t s)
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_clip_le_one _)

/-- The coefficients of `clipGrowth c` are measurable jointly in `(ω, t, θ, μ)` when `c` is
measurable jointly in `(ω, t)`. -/
theorem clipGrowth_jointlyMeasurable (hc : Measurable fun p : Ω × ℝ => c p.1 p.2) :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (clipGrowth c).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (clipGrowth c).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (clipGrowth c).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
        (clipGrowth c).g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine ⟨measurable_const, ?_, Triple.continuous_x.measurable.comp hθ,
    measurable_fst.comp measurable_snd⟩
  have hcm : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => c p.1 p.2.1 :=
    hc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (Triple.continuous_z.measurable.comp hθ).neg.add
    ((hcm.mul (continuous_clip.measurable.comp (continuous_coord.measurable.comp
      (Triple.continuous_x.measurable.comp hθ)))).smul_const _)

end MVFBSDE
