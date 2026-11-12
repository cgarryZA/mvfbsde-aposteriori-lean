/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Generator

/-!
# A linear generator satisfying Assumption (H.1)

A concrete generator for witnesses and counterexamples; no statement of the paper is proved
here. In equal dimensions `n = m = d = k` the generator `linearGenerator k` has the
deterministic coefficients `b = -y`, `σ = -z`, `f = x` and `g = x`, which do not depend on
`(ω, t)` or on the law.

* `linearGenerator_assumptionH1`: it satisfies Assumption (H.1) (arXiv v3, lines 919–1011)
  with `G` the identity and `α = β₁ = β₂ = L = 1`, on every filtered probability space and for
  every initial value in `L²(𝓕_0)`.
* `linearGenerator_isAdapted`: its coefficients are adapted to every filtration.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MVFBSDE

namespace Triple

variable {n m d : ℕ}

@[simp] lemma x_sub (θ₁ θ₂ : Triple n m d) : (θ₁ - θ₂).x = θ₁.x - θ₂.x := rfl

@[simp] lemma y_sub (θ₁ θ₂ : Triple n m d) : (θ₁ - θ₂).y = θ₁.y - θ₂.y := rfl

@[simp] lemma z_sub (θ₁ θ₂ : Triple n m d) : (θ₁ - θ₂).z = θ₁.z - θ₂.z := rfl

@[simp] lemma x_zero : (0 : Triple n m d).x = 0 := rfl

@[simp] lemma y_zero : (0 : Triple n m d).y = 0 := rfl

@[simp] lemma z_zero : (0 : Triple n m d).z = 0 := rfl

lemma norm_sq_eq (θ : Triple n m d) : ‖θ‖ ^ 2 = ‖θ.x‖ ^ 2 + ‖θ.y‖ ^ 2 + ‖θ.z‖ ^ 2 := by
  conv_lhs => rw [← mk_x_y_z θ]
  exact norm_sq_mk _ _ _

lemma norm_x_le (θ : Triple n m d) : ‖θ.x‖ ≤ ‖θ‖ := by
  have h := norm_sq_eq θ
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [sq_nonneg ‖θ.y‖, sq_nonneg ‖θ.z‖]

lemma norm_y_le (θ : Triple n m d) : ‖θ.y‖ ≤ ‖θ‖ := by
  have h := norm_sq_eq θ
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [sq_nonneg ‖θ.x‖, sq_nonneg ‖θ.z‖]

lemma norm_z_le (θ : Triple n m d) : ‖θ.z‖ ≤ ‖θ‖ := by
  have h := norm_sq_eq θ
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [sq_nonneg ‖θ.x‖, sq_nonneg ‖θ.y‖]

lemma continuous_x : Continuous fun θ : Triple n m d => θ.x :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ => by
    simpa [dist_eq_norm] using norm_x_le (θ₁ - θ₂)).continuous

lemma continuous_y : Continuous fun θ : Triple n m d => θ.y :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ => by
    simpa [dist_eq_norm] using norm_y_le (θ₁ - θ₂)).continuous

lemma continuous_z : Continuous fun θ : Triple n m d => θ.z :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ => by
    simpa [dist_eq_norm] using norm_z_le (θ₁ - θ₂)).continuous

end Triple

lemma Mat.leftMul_one {k l : ℕ} (z : Mat k l) :
    Mat.leftMul (1 : Matrix (Fin k) (Fin k) ℝ) z = z := by
  simp [Mat.leftMul]

lemma toEuclideanLin_one_apply {k : ℕ} (v : Vec k) :
    Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) v = v := by
  change WithLp.toLp 2 ((1 : Matrix (Fin k) (Fin k) ℝ).mulVec (WithLp.ofLp v)) = v
  rw [Matrix.one_mulVec]

/-- The generator in dimensions `n = m = d = k` with `b(ω, t, x, y, z, μ) = -y`,
`σ(ω, t, x, y, z, μ) = -z`, `f(ω, t, x, y, z, μ) = x` and `g(ω, x, ν) = x`. -/
def linearGenerator (Ω : Type*) (k : ℕ) : Generator Ω k k k where
  b _ _ θ _ := -θ.y
  σ _ _ θ _ := -θ.z
  f _ _ θ _ := θ.x
  g _ x _ := x

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {k : ℕ}

/-- The linear generator is measurable. -/
lemma linearGenerator_isMeasurable (T : ℝ) :
    (linearGenerator Ω k).IsMeasurable (m0 := m0) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ _ _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

/-- The coefficients of the linear generator are adapted to every filtration. -/
theorem linearGenerator_isAdapted (𝓕 : Filtration ℝ m0) (T : ℝ) :
    (linearGenerator Ω k).IsAdapted 𝓕 T where
  b t _ _ _ := (Triple.continuous_y.measurable.comp
    (@measurable_snd _ _ (𝓕 t) _)).neg
  σ t _ _ _ := (Triple.continuous_z.measurable.comp
    (@measurable_snd _ _ (𝓕 t) _)).neg
  f t _ _ _ := Triple.continuous_x.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  g _ _ := @measurable_snd _ _ (𝓕 T) _

/-- The constants `G = I_k`, `α = β₁ = β₂ = 1` satisfy the conditions of (H.1)(1). -/
lemma monotonicityConstants_one :
    MonotonicityConstants (1 : Matrix (Fin k) (Fin k) ℝ) 1 1 1 where
  rank := by simp
  alpha_nonneg := zero_le_one
  beta₁_nonneg := zero_le_one
  beta₂_nonneg := zero_le_one
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt h := absurd h (lt_irrefl k)
  alpha_pos_of_gt h := absurd h (lt_irrefl k)
  beta₂_pos_of_gt h := absurd h (lt_irrefl k)

/-- The linear generator satisfies (H.1)(1) with `G = I_k` and `α = β₁ = β₂ = 1`. -/
lemma linearGenerator_monotone (P : Measure Ω) (T : ℝ) :
    MonotonicityH1 P T (linearGenerator Ω k) 1 1 1 1 where
  constants := monotonicityConstants_one
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [linearGenerator, Triple.x_mk, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one]
    have hY : ∀ ω, ⟪-Y₁ ω - -Y₂ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hZ : ∀ ω, ⟪-Z₁ ω - -Z₂ ω, Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hY, hZ, hX, integral_neg]
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [linearGenerator, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

/-- The linear generator satisfies (H.1)(2) with `L = 1`. -/
lemma linearGenerator_lipschitz (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (linearGenerator Ω k) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [linearGenerator, neg_sub_neg, norm_sub_rev (θ₂.y), Triple.y_sub] at *
      linarith
    · have := Triple.norm_z_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [linearGenerator, neg_sub_neg, norm_sub_rev (θ₂.z), Triple.z_sub] at *
      linarith
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [linearGenerator, Triple.x_sub] at *
      linarith
    · have := hW ν₁ ν₂
      simp only [linearGenerator]
      linarith

lemma memL2At_zero {E : Type*} [NormedAddCommGroup E] {P : Measure Ω} {m : MeasurableSpace Ω} :
    MemL2At P m fun _ : Ω => (0 : E) :=
  ⟨stronglyMeasurable_const, MemLp.zero⟩

/-- The linear generator satisfies (H.1)(3) for every initial value in `L²(𝓕_0)`. -/
lemma linearGenerator_integrable (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    {ξ₀ : Ω → Vec k} (hξ₀ : MemL2At P (𝓕 0) ξ₀) :
    IntegrabilityH1 P 𝓕 T ξ₀ (linearGenerator Ω k) where
  init := hξ₀
  coeff :=
    { b := fun _ _ => by
        simpa [linearGenerator] using
          (memL2At_zero (P := P) (m := 𝓕 _))
      σ := fun _ _ => by
        simpa [linearGenerator] using
          (memL2At_zero (P := P) (m := 𝓕 _))
      f := fun _ _ => by
        simpa [linearGenerator] using
          (memL2At_zero (P := P) (m := 𝓕 _))
      g := memL2At_zero }

/-- The linear generator satisfies Assumption (H.1) with `G = I_k` and
`α = β₁ = β₂ = L = 1`, for every initial value `ξ₀ ∈ L²(𝓕_0)`. -/
theorem linearGenerator_assumptionH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    {ξ₀ : Ω → Vec k} (hξ₀ : MemL2At P (𝓕 0) ξ₀) :
    AssumptionH1 P 𝓕 T ξ₀ (linearGenerator Ω k) 1 1 1 1 1 where
  measurable := linearGenerator_isMeasurable T
  monotone := linearGenerator_monotone P T
  lipschitz := linearGenerator_lipschitz P T
  integrable := linearGenerator_integrable P 𝓕 T hξ₀

end MVFBSDE
