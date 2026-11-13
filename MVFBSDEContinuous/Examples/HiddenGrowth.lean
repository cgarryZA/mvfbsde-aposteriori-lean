/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Equation
import MVFBSDE.Examples.GrowthGenerator
import MVFBSDE.AprioriBound

/-!
# A generator with a component that (H.1)(1) does not see

In dimensions `n = 2`, `m = d = 1`, with `G = (1 0)`, the monotonicity condition (H.1)(1) only
involves the first component `x₁` of the forward state, through `G x = x₁`, `G^* y = (y, 0)` and
`G^* z = (z, 0)^*`. For a random field `c : Ω → ℝ → ℝ` with `|c| ≤ 1`, `hiddenGrowth c` has
`b = -G^* y`, `σ = -G^* z + (c(ω, t) κ(x₂) + z) e₂`, `f = 0`, `g = 0`, where `κ` is the clip to
`[-1, 1]` and `e₂ ∈ ℝ^{2×1}` the second unit vector. The second component of the diffusion
coefficient is invisible to (H.1)(1).

* `hiddenGrowth_assumptionH1`: (H.1) with the initial value `0`, `G = (1 0)`, `α = 0`, `β₁ = 1`,
  `β₂ = 0`, `L = 3`, on every probability space and for every filtration.
* `hiddenGrowth_timeRegularity`: (H.2) with a modulus `ρ` whenever
  `|c(ω, t) - c(ω, s)| ≤ ρ(|t - s|)` for every `ω`.
* `hiddenGrowth_jointlyMeasurable`: the coefficients are measurable jointly in `(ω, t, θ, μ)`
  when `c` is measurable jointly in `(ω, t)`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The matrix `G = (1 0) ∈ ℝ^{1×2}`. -/
def hgG : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- The second unit vector `e₂ ∈ ℝ^{2×1}`. -/
def hgE : Mat 2 1 := EuclideanSpace.single ((1 : Fin 2), (0 : Fin 1)) 1

/-- The clip `κ(x) = max(-1, min(1, x))` to `[-1, 1]`. -/
def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma abs_clip_le_one (x : ℝ) : |clip x| ≤ 1 := by
  unfold clip; rw [abs_le]; constructor <;> simp

lemma abs_clip_sub_le (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  unfold clip
  exact (abs_max_sub_max_le_max _ _ _ _).trans (by
    simp only [sub_self, abs_zero]
    exact max_le (abs_nonneg _) (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)))

lemma clip_zero : clip 0 = 0 := by norm_num [clip]

lemma continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The generator with `b = -G^* y`, `σ = -G^* z + (c(ω, t) κ(x₂) + z) e₂`, `f = 0`, `g = 0`. -/
def hiddenGrowth (c : Ω → ℝ → ℝ) : Generator Ω 2 1 1 where
  b _ _ θ _ := -Matrix.toEuclideanLin hgG.transpose θ.y
  σ ω t θ _ := -Mat.leftMul hgG.transpose θ.z + (c ω t * clip (θ.x 1) + θ.z (0, 0)) • hgE
  f _ _ _ _ := 0
  g _ _ _ := 0

/-! ### Computations with `G` -/

lemma hgG_mul_transpose : hgG * hgG.transpose = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [hgG, Matrix.mul_apply, Fin.sum_univ_two]

lemma hgG_rank : hgG.rank = min 1 2 := by
  have h1 : hgG.rank ≤ 1 := Matrix.rank_le_height hgG
  have h2 : 1 ≤ hgG.rank := by
    have := Matrix.rank_mul_le_left hgG hgG.transpose
    rw [hgG_mul_transpose, Matrix.rank_one, Fintype.card_fin] at this
    exact this
  simp only [min_eq_left (by norm_num : 1 ≤ 2)]
  omega

lemma norm_hgGt_y (v : Vec 1) : ‖Matrix.toEuclideanLin hgG.transpose v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_one]
  congr 1
  simp [hgG, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma leftMul_hgGt_apply (z : Mat 1 1) (i : Fin 2) (j : Fin 1) :
    Mat.leftMul hgG.transpose z (i, j) = if i = 0 then z (0, j) else 0 := by
  fin_cases i <;> simp [Mat.leftMul, hgG, Matrix.mul_apply]

lemma norm_leftMul_hgGt (z : Mat 1 1) : ‖Mat.leftMul hgG.transpose z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one]
  simp [leftMul_hgGt_apply]

lemma inner_hgE_leftMul (z : Mat 1 1) : ⟪hgE, Mat.leftMul hgG.transpose z⟫_ℝ = 0 := by
  rw [hgE, EuclideanSpace.inner_single_left, leftMul_hgGt_apply]
  simp

lemma norm_hgE : ‖hgE‖ = 1 := by simp [hgE]

lemma abs_coord_two_le (v : Vec 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma abs_mat_coord_le (z : Mat 1 1) : |z (0, 0)| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (0, 0)

lemma hgG_toEuclideanLin_sub (v w : Vec 1) :
    Matrix.toEuclideanLin hgG.transpose v - Matrix.toEuclideanLin hgG.transpose w
      = Matrix.toEuclideanLin hgG.transpose (v - w) := (map_sub _ _ _).symm

lemma leftMul_sub' {p k l : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) (z w : Mat k l) :
    Mat.leftMul A z - Mat.leftMul A w = Mat.leftMul A (z - w) := by
  ext ⟨i, j⟩
  simp [Mat.leftMul, Matrix.mul_apply, Finset.sum_sub_distrib, mul_sub]

/-! ### (H.1) -/

variable {c : Ω → ℝ → ℝ}

/-- The constants `G = (1 0)`, `α = 0`, `β₁ = 1`, `β₂ = 0` satisfy the conditions of (H.1)(1). -/
lemma monotonicityConstants_hidden : MonotonicityConstants hgG 0 1 0 where
  rank := hgG_rank
  alpha_nonneg := le_rfl
  beta₁_nonneg := zero_le_one
  beta₂_nonneg := le_rfl
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt _ := one_pos
  alpha_pos_of_gt h := absurd h (by norm_num)
  beta₂_pos_of_gt h := absurd h (by norm_num)

/-- `hiddenGrowth c` satisfies (H.1)(1) with `G = (1 0)`, `α = 0`, `β₁ = 1`, `β₂ = 0`, for any
field `c`: the second component of `σ` does not enter. -/
lemma hiddenGrowth_monotone (P : Measure Ω) (T : ℝ) :
    MonotonicityH1 P T (hiddenGrowth c) hgG 0 1 0 where
  constants := monotonicityConstants_hidden
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [hiddenGrowth, Triple.x_mk, Triple.y_mk, Triple.z_mk]
    have hb : ∀ ω, ⟪-Matrix.toEuclideanLin hgG.transpose (Y₁ ω)
        - -Matrix.toEuclideanLin hgG.transpose (Y₂ ω),
        Matrix.toEuclideanLin hgG.transpose (Y₁ ω - Y₂ ω)⟫_ℝ
        = -‖Matrix.toEuclideanLin hgG.transpose (Y₁ ω - Y₂ ω)‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, hgG_toEuclideanLin_sub, inner_neg_left,
        real_inner_self_eq_norm_sq]
    have hσ : ∀ ω, ⟪(-Mat.leftMul hgG.transpose (Z₁ ω)
          + (c ω t * clip (X₁ ω 1) + Z₁ ω (0, 0)) • hgE)
        - (-Mat.leftMul hgG.transpose (Z₂ ω) + (c ω t * clip (X₂ ω 1) + Z₂ ω (0, 0)) • hgE),
        Mat.leftMul hgG.transpose (Z₁ ω - Z₂ ω)⟫_ℝ
        = -‖Mat.leftMul hgG.transpose (Z₁ ω - Z₂ ω)‖ ^ 2 := fun ω => by
      have : (-Mat.leftMul hgG.transpose (Z₁ ω) + (c ω t * clip (X₁ ω 1) + Z₁ ω (0, 0)) • hgE)
          - (-Mat.leftMul hgG.transpose (Z₂ ω) + (c ω t * clip (X₂ ω 1) + Z₂ ω (0, 0)) • hgE)
          = -Mat.leftMul hgG.transpose (Z₁ ω - Z₂ ω)
            + ((c ω t * clip (X₁ ω 1) + Z₁ ω (0, 0))
              - (c ω t * clip (X₂ ω 1) + Z₂ ω (0, 0))) • hgE := by
        rw [← leftMul_sub', sub_smul]; abel
      rw [this, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
        inner_hgE_leftMul, mul_zero, add_zero]
    simp only [hb, hσ, neg_zero, inner_zero_left, integral_zero, add_zero,
      integral_neg]
    linarith
  terminal X₁ X₂ _ _ := by
    simp [hiddenGrowth]

/-- `hiddenGrowth c` satisfies (H.1)(2) with `L = 3` when `|c| ≤ 1`. -/
lemma hiddenGrowth_lipschitz (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (hiddenGrowth c) 3 where
  nonneg := by norm_num
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖-Matrix.toEuclideanLin hgG.transpose θ₁.y
        - -Matrix.toEuclideanLin hgG.transpose θ₂.y‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev, hgG_toEuclideanLin_sub, norm_hgGt_y, ← Triple.y_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have hz := Triple.norm_z_le (θ₁ - θ₂)
      have hx := Triple.norm_x_le (θ₁ - θ₂)
      have hx1 := abs_coord_two_le (θ₁ - θ₂).x 1
      have hz0 := abs_mat_coord_le (θ₁ - θ₂).z
      have := hW μ₁ μ₂
      have heq : (-Mat.leftMul hgG.transpose θ₁.z + (c ω t * clip (θ₁.x 1) + θ₁.z (0, 0)) • hgE)
          - (-Mat.leftMul hgG.transpose θ₂.z + (c ω t * clip (θ₂.x 1) + θ₂.z (0, 0)) • hgE)
          = -Mat.leftMul hgG.transpose (θ₁ - θ₂).z
            + (c ω t * (clip (θ₁.x 1) - clip (θ₂.x 1)) + (θ₁ - θ₂).z (0, 0)) • hgE := by
        rw [Triple.z_sub, ← leftMul_sub', PiLp.sub_apply, mul_sub]
        simp only [add_smul, sub_smul]
        abel
      change ‖(-Mat.leftMul hgG.transpose θ₁.z + (c ω t * clip (θ₁.x 1) + θ₁.z (0, 0)) • hgE)
          - (-Mat.leftMul hgG.transpose θ₂.z + (c ω t * clip (θ₂.x 1) + θ₂.z (0, 0)) • hgE)‖
          ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_leftMul_hgGt, norm_smul, norm_hgE, mul_one, Real.norm_eq_abs]
      have h1 : |c ω t * (clip (θ₁.x 1) - clip (θ₂.x 1))| ≤ |(θ₁ - θ₂).x 1| := by
        rw [abs_mul, Triple.x_sub, PiLp.sub_apply]
        exact (mul_le_of_le_one_left (abs_nonneg _) (habs ω t)).trans (abs_clip_sub_le _ _)
      have h2 := abs_add_le (c ω t * (clip (θ₁.x 1) - clip (θ₂.x 1))) ((θ₁ - θ₂).z (0, 0))
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW μ₁ μ₂
      change ‖(0 : Vec 1) - 0‖ ≤ _
      rw [sub_self, norm_zero]; positivity
    · have := hW ν₁ ν₂
      change ‖(0 : Vec 1) - 0‖ ≤ _
      rw [sub_self, norm_zero]; positivity

/-- `hiddenGrowth c` is measurable in `(ω, θ)` when every `c(·, t)` is measurable. -/
lemma hiddenGrowth_isMeasurable (hc : ∀ t, Measurable fun ω => c ω t) (T : ℝ) :
    (hiddenGrowth c).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ :=
    ((Matrix.toEuclideanLin hgG.transpose).continuous_of_finiteDimensional.measurable.comp
      (Triple.continuous_y.measurable.comp measurable_snd)).neg
  σ t _ _ _ := by
    have hz : Measurable fun p : Ω × Triple 2 1 1 => p.2.z :=
      Triple.continuous_z.measurable.comp measurable_snd
    have hx : Measurable fun p : Ω × Triple 2 1 1 => p.2.x 1 :=
      ((EuclideanSpace.proj (1 : Fin 2) : Vec 2 →L[ℝ] ℝ).continuous.measurable).comp
        (Triple.continuous_x.measurable.comp measurable_snd)
    have hz0 : Measurable fun p : Ω × Triple 2 1 1 => p.2.z (0, 0) :=
      (EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) :
        Mat 1 1 →L[ℝ] ℝ).continuous.measurable.comp hz
    have hlm : Measurable fun p : Ω × Triple 2 1 1 => Mat.leftMul hgG.transpose p.2.z := by
      have : (fun p : Ω × Triple 2 1 1 => Mat.leftMul hgG.transpose p.2.z)
          = fun p => Mat.leftMulL hgG.transpose p.2.z := by
        funext p; rw [Mat.leftMulL_apply]
      rw [this]
      exact (Mat.leftMulL hgG.transpose).continuous.measurable.comp hz
    exact hlm.neg.add (((((hc t).comp measurable_fst).mul
      (continuous_clip.measurable.comp hx)).add hz0).smul_const _)
  f _ _ _ _ := measurable_const
  g _ _ := measurable_const

/-- The part of (H.1)(3) on the coefficients holds for `hiddenGrowth c` and every filtration:
its coefficients vanish at the origin. -/
lemma hiddenGrowth_coeffIntegrability (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (hiddenGrowth c) where
  b := fun _ _ => by simpa [hiddenGrowth] using memL2At_const (P := P) (m := 𝓕 _) (0 : Vec 2)
  σ := fun t _ => by
    have h : (fun ω => (hiddenGrowth c).σ ω t 0 (Measure.dirac 0)) = fun _ => 0 := by
      funext ω
      have hz : Mat.leftMul hgG.transpose (0 : Mat 1 1) = 0 := by
        rw [← Mat.leftMulL_apply, map_zero]
      simp [hiddenGrowth, clip_zero, hz]
    rw [h]; exact memL2At_const _
  f := fun _ _ => memL2At_const _
  g := memL2At_const _

/-- `hiddenGrowth c` satisfies (H.1) with the initial value `0`, `G = (1 0)`, `α = 0`, `β₁ = 1`,
`β₂ = 0` and `L = 3`, for every filtration. -/
theorem hiddenGrowth_assumptionH1 (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    AssumptionH1 P 𝓕 T 0 (hiddenGrowth c) hgG 0 1 0 3 where
  measurable := hiddenGrowth_isMeasurable hc T
  monotone := hiddenGrowth_monotone P T
  lipschitz := hiddenGrowth_lipschitz habs P T
  integrable := ⟨memL2At_const _, hiddenGrowth_coeffIntegrability P 𝓕 T⟩


/-! ### (H.2) and joint measurability -/

/-- `hiddenGrowth c` satisfies (H.2) with a modulus `ρ` that bounds the oscillation of `c` in time
for every `ω`. -/
theorem hiddenGrowth_timeRegularity {ρ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone ρ) (h0 : ρ 0 = 0)
    (hcont : ContinuousAt ρ 0)
    (hρ : ∀ ω t s, ENNReal.ofReal |c ω t - c ω s| ≤ ρ (ENNReal.ofReal |t - s|))
    (P : Measure Ω) (T : ℝ) : TimeRegularity P T (hiddenGrowth c) ρ where
  monotone := hmono
  map_zero := h0
  continuousAt_zero := hcont
  ae := ae_of_all _ fun ω t _ s _ θ μ _ => by
    refine ⟨by simp [hiddenGrowth], ?_, by simp [hiddenGrowth]⟩
    have heq : (hiddenGrowth c).σ ω t θ μ - (hiddenGrowth c).σ ω s θ μ
        = ((c ω t - c ω s) * clip (θ.x 1)) • hgE := by
      simp only [hiddenGrowth]
      rw [sub_mul, sub_smul, add_smul, add_smul]
      abel
    rw [heq, enorm_smul, ← ofReal_norm (x := hgE), norm_hgE, ENNReal.ofReal_one, mul_one,
      ← ofReal_norm, Real.norm_eq_abs, abs_mul]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hρ ω t s)
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_clip_le_one _)

/-- The coefficients of `hiddenGrowth c` are measurable jointly in `(ω, t, θ, μ)` when `c` is
measurable jointly in `(ω, t)`. -/
theorem hiddenGrowth_jointlyMeasurable (hc : Measurable fun p : Ω × ℝ => c p.1 p.2) :
    (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        (hiddenGrowth c).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        (hiddenGrowth c).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        (hiddenGrowth c).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) =>
        (hiddenGrowth c).g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hz := Triple.continuous_z.measurable.comp hθ
  refine ⟨((Matrix.toEuclideanLin hgG.transpose).continuous_of_finiteDimensional.measurable.comp
    (Triple.continuous_y.measurable.comp hθ)).neg, ?_, measurable_const, measurable_const⟩
  have hcm : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) => c p.1 p.2.1 :=
    hc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hx : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) => p.2.2.1.x 1 :=
    ((EuclideanSpace.proj (1 : Fin 2) : Vec 2 →L[ℝ] ℝ).continuous.measurable).comp
      (Triple.continuous_x.measurable.comp hθ)
  have hz0 : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
      p.2.2.1.z (0, 0) :=
    ((EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) : Mat 1 1 →L[ℝ] ℝ).continuous.measurable).comp
      hz
  have hlm : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
      Mat.leftMul hgG.transpose p.2.2.1.z := by
    have : (fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        Mat.leftMul hgG.transpose p.2.2.1.z) = fun p => Mat.leftMulL hgG.transpose p.2.2.1.z := by
      funext p; rw [Mat.leftMulL_apply]
    rw [this]
    exact (Mat.leftMulL hgG.transpose).continuous.measurable.comp hz
  exact hlm.neg.add (((hcm.mul (continuous_clip.measurable.comp hx)).add hz0).smul_const _)

end MVFBSDE
