/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContLinearDecoupled

/-!
# A deterministic linear generator for the first case of (H.1)(1)

For a matrix `G` and constants `β₁, c, a ≥ 0`, `refGen` is the generator with the deterministic
coefficients `b = -β₁ G^* y`, `σ = -β₁ G^* z`, `f = c G x` and `g = a G x`.

* `refGen_assumptionH1`: under the conditions of (H.1)(1) on `G, 0, β₁, 0`, it satisfies (H.1)
  with the constants `G, α = 0, β₁, β₂ = 0` and a Lipschitz constant `refGenL`.
* `refGen_isAdapted`, `refGen_sigmaMeasurableW2`, `refGen_driftMeasurableW2`,
  `refGen_driverMeasurableW2`: its coefficients are adapted and jointly measurable.
* `refGen_b_zero`, `refGen_σ_zero`, `refGen_f_zero`: its coefficients at `(0, δ₀)` vanish.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

namespace Acceptance

namespace ContLinearCaseOne

set_option linter.unusedSectionVars false

variable {n m d : ℕ}

/-- The deterministic linear generator with `b = -β₁ G^* y`, `σ = -β₁ G^* z`, `f = c G x` and
`g = a G x`. -/
def refGen (Ω : Type*) (G : Matrix (Fin m) (Fin n) ℝ) (d : ℕ) (β₁ c a : ℝ) :
    Generator Ω n m d where
  b _ _ θ _ := β₁ • -Matrix.toEuclideanLin G.transpose θ.y
  σ _ _ θ _ := β₁ • -Mat.leftMul G.transpose θ.z
  f _ _ θ _ := c • Matrix.toEuclideanLin G θ.x
  g _ x _ := a • Matrix.toEuclideanLin G x

/-- `G^*` on vectors as a continuous linear map. -/
abbrev opGt (G : Matrix (Fin m) (Fin n) ℝ) : Vec m →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)

/-- `G` on vectors as a continuous linear map. -/
abbrev opG (G : Matrix (Fin m) (Fin n) ℝ) : Vec n →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)

/-- The Lipschitz constant of `refGen`. -/
def refGenL (G : Matrix (Fin m) (Fin n) ℝ) (d : ℕ) (β₁ c a : ℝ) : ℝ :=
  β₁ * ‖opGt G‖ + β₁ * ‖(Mat.leftMulL (l := d) G.transpose : Mat m d →L[ℝ] Mat n d)‖
    + c * ‖opG G‖ + a * ‖opG G‖

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

lemma smul_neg_sub (K : E →L[ℝ] F) (r : ℝ) (u v : E) :
    r • -K u - r • -K v = -(r • K (u - v)) := by
  rw [map_sub]
  module

lemma inner_smul_neg_sub (K : E →L[ℝ] F) (r : ℝ) (u v : E) :
    ⟪r • -K u - r • -K v, K (u - v)⟫_ℝ = -(r * ‖K (u - v)‖ ^ 2) := by
  rw [smul_neg_sub, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

lemma inner_neg_smul_add (K : E →L[ℝ] F) (r : ℝ) (u v : E) :
    ⟪-(r • K u) + r • K v, K (u - v)⟫_ℝ = -(r * ‖K (u - v)‖ ^ 2) := by
  have e : -(r • K u) + r • K v = -(r • K (u - v)) := by
    rw [map_sub]
    module
  rw [e, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

lemma inner_smul_sub (K : E →L[ℝ] F) (r : ℝ) (u v : E) :
    ⟪r • K u - r • K v, K (u - v)⟫_ℝ = r * ‖K (u - v)‖ ^ 2 := by
  rw [← smul_sub, ← map_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]

lemma norm_smul_neg_sub_le (K : E →L[ℝ] F) {r : ℝ} (hr : 0 ≤ r) (u v : E) :
    ‖r • -K u - r • -K v‖ ≤ r * ‖K‖ * ‖u - v‖ := by
  rw [smul_neg_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (K.le_opNorm _) hr

lemma norm_smul_sub_le (K : E →L[ℝ] F) {r : ℝ} (hr : 0 ≤ r) (u v : E) :
    ‖r • K u - r • K v‖ ≤ r * ‖K‖ * ‖u - v‖ := by
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (K.le_opNorm _) hr

end Algebra

lemma real_lip_aux {x k e N L w : ℝ} (hx : x ≤ k * e) (he0 : 0 ≤ e) (he : e ≤ N) (hk : 0 ≤ k)
    (hkL : k ≤ L) (hw : 0 ≤ w) : x ≤ L * (N + w) := by
  nlinarith [mul_le_mul_of_nonneg_left he hk, mul_le_mul_of_nonneg_right hkL (he0.trans he),
    mul_nonneg (hk.trans hkL) hw]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ c a : ℝ}

lemma continuous_refGen_b :
    Continuous fun θ : Triple n m d => β₁ • -Matrix.toEuclideanLin G.transpose θ.y :=
  ((opGt G).continuous.comp Triple.continuous_y).neg.const_smul β₁

lemma continuous_refGen_σ :
    Continuous fun θ : Triple n m d => β₁ • -Mat.leftMul G.transpose θ.z :=
  ((Mat.leftMulL (l := d) G.transpose).continuous.comp Triple.continuous_z).neg.const_smul β₁

lemma continuous_refGen_f :
    Continuous fun θ : Triple n m d => c • Matrix.toEuclideanLin G θ.x :=
  ((opG G).continuous.comp Triple.continuous_x).const_smul c

lemma continuous_refGen_g : Continuous fun x : Vec n => a • Matrix.toEuclideanLin G x :=
  (opG G).continuous.const_smul a

/-- The coefficients of `refGen` are measurable. -/
lemma refGen_isMeasurable (T : ℝ) :
    (refGen Ω G d β₁ c a).IsMeasurable (m0 := m0) T where
  b _ _ _ _ := continuous_refGen_b.measurable.comp measurable_snd
  σ _ _ _ _ := continuous_refGen_σ.measurable.comp measurable_snd
  f _ _ _ _ := continuous_refGen_f.measurable.comp measurable_snd
  g _ _ := continuous_refGen_g.measurable.comp measurable_snd

/-- The coefficients of `refGen` are adapted to every filtration. -/
lemma refGen_isAdapted (𝓕 : Filtration ℝ m0) (T : ℝ) :
    (refGen Ω G d β₁ c a).IsAdapted 𝓕 T where
  b t _ _ _ := continuous_refGen_b.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  σ t _ _ _ := continuous_refGen_σ.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  f t _ _ _ := continuous_refGen_f.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  g _ _ := continuous_refGen_g.measurable.comp (@measurable_snd _ _ (𝓕 T) _)

/-- If `G, α, β₁, β₂` satisfy the conditions of (H.1)(1), `0 < β₁` and `G` has rank `m`, then
`G, 0, β₁, 0` satisfy them. -/
lemma monotonicityConstants_caseOne {α β₂ : ℝ} (hc : MonotonicityConstants G α β₁ β₂)
    (hβ₁ : 0 < β₁) (hrk : G.rank = m) : MonotonicityConstants G 0 β₁ 0 := by
  have hmn : m ≤ n := by
    have h := hc.rank
    rw [hrk] at h
    exact h ▸ min_le_right m n
  exact ⟨hc.rank, le_rfl, hβ₁.le, le_rfl, by linarith, by linarith, fun _ => hβ₁,
    fun h => absurd h (not_lt.2 hmn), fun h => absurd h (not_lt.2 hmn)⟩

/-- `refGen` satisfies (H.1)(1) with the constants `G, 0, β₁, 0` when `c, a ≥ 0`. -/
lemma refGen_monotone (P : Measure Ω) (T : ℝ) (hk : MonotonicityConstants G 0 β₁ 0)
    (hc : 0 ≤ c) (ha : 0 ≤ a) : MonotonicityH1 P T (refGen Ω G d β₁ c a) G 0 β₁ 0 where
  constants := hk
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [refGen, Triple.x_mk, Triple.y_mk, Triple.z_mk]
    have hY : ∀ ω, ⟪β₁ • -Matrix.toEuclideanLin G.transpose (Y₁ ω)
        - β₁ • -Matrix.toEuclideanLin G.transpose (Y₂ ω),
        Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)⟫_ℝ
        = -(β₁ * ‖Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)‖ ^ 2) := fun ω =>
      inner_smul_neg_sub (opGt G) β₁ (Y₁ ω) (Y₂ ω)
    have hZ : ∀ ω, ⟪β₁ • -Mat.leftMul G.transpose (Z₁ ω) - β₁ • -Mat.leftMul G.transpose (Z₂ ω),
        Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)⟫_ℝ
        = -(β₁ * ‖Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)‖ ^ 2) := fun ω =>
      inner_smul_neg_sub (Mat.leftMulL (l := d) G.transpose) β₁ (Z₁ ω) (Z₂ ω)
    have hX : ∀ ω, ⟪-(c • Matrix.toEuclideanLin G (X₁ ω)) + c • Matrix.toEuclideanLin G (X₂ ω),
        Matrix.toEuclideanLin G (X₁ ω - X₂ ω)⟫_ℝ
        = -(c * ‖Matrix.toEuclideanLin G (X₁ ω - X₂ ω)‖ ^ 2) := fun ω =>
      inner_neg_smul_add (opG G) c (X₁ ω) (X₂ ω)
    simp only [hY, hZ, hX, integral_neg, integral_const_mul]
    have h0 : 0 ≤ c * ∫ ω, ‖Matrix.toEuclideanLin G (X₁ ω - X₂ ω)‖ ^ 2 ∂P :=
      mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _)
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [refGen, zero_mul]
    have hX : ∀ ω, ⟪a • Matrix.toEuclideanLin G (X₁ ω) - a • Matrix.toEuclideanLin G (X₂ ω),
        Matrix.toEuclideanLin G (X₁ ω - X₂ ω)⟫_ℝ
        = a * ‖Matrix.toEuclideanLin G (X₁ ω - X₂ ω)‖ ^ 2 := fun ω =>
      inner_smul_sub (opG G) a (X₁ ω) (X₂ ω)
    simp only [hX]
    exact integral_nonneg fun _ => mul_nonneg ha (sq_nonneg _)

lemma refGenL_nonneg (hβ₁ : 0 ≤ β₁) (hc : 0 ≤ c) (ha : 0 ≤ a) : 0 ≤ refGenL G d β₁ c a := by
  unfold refGenL
  positivity

/-- `refGen` satisfies (H.1)(2) with the constant `refGenL`. -/
lemma refGen_lipschitz (P : Measure Ω) (T : ℝ) (hβ₁ : 0 ≤ β₁) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    LipschitzH1 P T (refGen Ω G d β₁ c a) (refGenL G d β₁ c a) where
  nonneg := refGenL_nonneg hβ₁ hc ha
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    have n1 := norm_nonneg (opGt G)
    have n2 := norm_nonneg (Mat.leftMulL (l := d) G.transpose)
    have n3 := norm_nonneg (opG G)
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · refine real_lip_aux (norm_smul_neg_sub_le (opGt G) hβ₁ θ₁.y θ₂.y) (norm_nonneg _)
        (by simpa using Triple.norm_y_le (θ₁ - θ₂)) (by positivity) ?_ (hW μ₁ μ₂)
      unfold refGenL
      nlinarith [mul_nonneg hβ₁ n2, mul_nonneg hc n3, mul_nonneg ha n3]
    · refine real_lip_aux (norm_smul_neg_sub_le (Mat.leftMulL (l := d) G.transpose) hβ₁ θ₁.z
        θ₂.z) (norm_nonneg _) (by simpa using Triple.norm_z_le (θ₁ - θ₂)) (by positivity) ?_
        (hW μ₁ μ₂)
      unfold refGenL
      nlinarith [mul_nonneg hβ₁ n1, mul_nonneg hc n3, mul_nonneg ha n3]
    · refine real_lip_aux (norm_smul_sub_le (opG G) hc θ₁.x θ₂.x) (norm_nonneg _)
        (by simpa using Triple.norm_x_le (θ₁ - θ₂)) (by positivity) ?_ (hW μ₁ μ₂)
      unfold refGenL
      nlinarith [mul_nonneg hβ₁ n1, mul_nonneg hβ₁ n2, mul_nonneg ha n3]
    · refine real_lip_aux (norm_smul_sub_le (opG G) ha x₁ x₂) (norm_nonneg _) le_rfl
        (by positivity) ?_ (hW ν₁ ν₂)
      unfold refGenL
      nlinarith [mul_nonneg hβ₁ n1, mul_nonneg hβ₁ n2, mul_nonneg hc n3]

lemma refGen_b_zero (ω : Ω) (t : ℝ) (μ : Measure (Triple n m d)) :
    (refGen Ω G d β₁ c a).b ω t 0 μ = 0 := by
  simp [refGen]

lemma refGen_σ_zero (ω : Ω) (t : ℝ) (μ : Measure (Triple n m d)) :
    (refGen Ω G d β₁ c a).σ ω t 0 μ = 0 := by
  change β₁ • -Mat.leftMulL (l := d) G.transpose 0 = 0
  rw [map_zero, neg_zero, smul_zero]

lemma refGen_f_zero (ω : Ω) (t : ℝ) (μ : Measure (Triple n m d)) :
    (refGen Ω G d β₁ c a).f ω t 0 μ = 0 := by
  simp [refGen]

lemma refGen_g_zero (ω : Ω) (ν : Measure (Vec n)) :
    (refGen Ω G d β₁ c a).g ω 0 ν = 0 := by
  simp [refGen]

/-- `refGen` satisfies (H.1)(3) for every initial value in `L²(𝓕_0)`. -/
lemma refGen_integrable (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) {ξ₀ : Ω → Vec n}
    (hξ₀ : MemL2At P (𝓕 0) ξ₀) : IntegrabilityH1 P 𝓕 T ξ₀ (refGen Ω G d β₁ c a) where
  init := hξ₀
  coeff :=
    { b := fun _ _ => by
        simpa only [refGen_b_zero] using memL2At_zero (P := P) (m := 𝓕 _) (E := Vec n)
      σ := fun _ _ => by
        simpa only [refGen_σ_zero] using memL2At_zero (P := P) (m := 𝓕 _) (E := Mat n d)
      f := fun _ _ => by
        simpa only [refGen_f_zero] using memL2At_zero (P := P) (m := 𝓕 _) (E := Vec m)
      g := by
        simpa only [refGen_g_zero] using memL2At_zero (P := P) (m := 𝓕 T) (E := Vec m) }

/-- **`refGen` satisfies (H.1)** with the constants `G, 0, β₁, 0` and `refGenL`, for every
initial value in `L²(𝓕_0)`. -/
theorem refGen_assumptionH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) {ξ₀ : Ω → Vec n}
    (hξ₀ : MemL2At P (𝓕 0) ξ₀) (hk : MonotonicityConstants G 0 β₁ 0) (hc : 0 ≤ c)
    (ha : 0 ≤ a) :
    AssumptionH1 P 𝓕 T ξ₀ (refGen Ω G d β₁ c a) G 0 β₁ 0 (refGenL G d β₁ c a) where
  measurable := refGen_isMeasurable T
  monotone := refGen_monotone P T hk hc ha
  lipschitz := refGen_lipschitz P T hk.beta₁_nonneg hc ha
  integrable := refGen_integrable P 𝓕 T hξ₀

section W2

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [BorelSpace E] [Zero E]

lemma measurable_indicator_W2 (T : ℝ) {h : Triple n m d → E} (hh : Continuous h) :
    Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
    fun q : (Ω × ℝ) × (Triple n m d × {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
      (Set.Icc 0 T).indicator (fun _ => h q.2.1) q.1.2 := by
  letI : MeasurableSpace {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)} :=
    p2W2Borel n m d
  have e : (fun q : (Ω × ℝ) × (Triple n m d ×
      {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
      (Set.Icc 0 T).indicator (fun _ => h q.2.1) q.1.2) =
      {q | q.1.2 ∈ Set.Icc 0 T}.indicator fun q => h q.2.1 := by
    funext q
    simp only [Set.indicator, Set.mem_setOf_eq]
  rw [e]
  exact Measurable.indicator (hh.measurable.comp (measurable_fst.comp measurable_snd))
    (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))

lemma refGen_sigmaMeasurableW2 (T : ℝ) : (refGen Ω G d β₁ c a).SigmaMeasurableW2 T :=
  measurable_indicator_W2 T continuous_refGen_σ

lemma refGen_driftMeasurableW2 (T : ℝ) : (refGen Ω G d β₁ c a).DriftMeasurableW2 T :=
  measurable_indicator_W2 T continuous_refGen_b

lemma refGen_driverMeasurableW2 (T : ℝ) : (refGen Ω G d β₁ c a).DriverMeasurableW2 T :=
  measurable_indicator_W2 T continuous_refGen_f

end W2

lemma refGen_b0 {P : Measure Ω} [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0) (T : ℝ) :
    InM2 P 𝓕 T (fun t ω => (refGen Ω G d β₁ c a).b ω t 0 (Measure.dirac 0)) := by
  simp only [refGen_b_zero]
  exact Bridges.inM2_const 0

lemma refGen_σ0 {P : Measure Ω} [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0) (T : ℝ) :
    InM2 P 𝓕 T (fun t ω => (refGen Ω G d β₁ c a).σ ω t 0 (Measure.dirac 0)) := by
  simp only [refGen_σ_zero]
  exact Bridges.inM2_const 0

lemma refGen_f0 {P : Measure Ω} [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0) (T : ℝ) :
    InM2 P 𝓕 T (fun t ω => (refGen Ω G d β₁ c a).f ω t 0 (Measure.dirac 0)) := by
  simp only [refGen_f_zero]
  exact Bridges.inM2_const 0

end ContLinearCaseOne

end Acceptance

end MVFBSDE
