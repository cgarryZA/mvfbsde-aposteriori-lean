/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples.HiddenGrowth

/-!
# A generator with a gated diffusion in a component that (H.1)(1) does not see

In dimensions `n = 2`, `m = d = 1`, with `G = (1 0)` as in `HiddenGrowth`. For a random field
`c : Ω → ℝ → ℝ` with `|c| ≤ 1`, a function `β : ℝ → ℝ` and thresholds `thr : ℝ → ℝ`,
`gatedGrowth c β thr` has `b = -G^* y + β(t) e₂`, `σ = -G^* z - c(ω, t) γ(thr(t) - x₂) e₂`,
`f = 0`, `g = 0`, where `γ(u) = max(0, min(1, u))`. The second component of the forward equation
is driven by `β` and receives the field `c` only while `x₂` is below the threshold.

* `gatedGrowth_assumptionH1`: (H.1) with a constant initial value, `G = (1 0)`, `α = 0`,
  `β₁ = 1`, `β₂ = 0`, `L = 3`, for every filtration, when the thresholds are nonpositive.
* `gatedGrowth_timeRegularity`: (H.2) with a modulus `ρ` that bounds the oscillation in time of
  `β` and of `c(ω, t) γ(thr(t) - x)`.
* `gatedGrowth_jointlyMeasurable`: the coefficients are measurable jointly in `(ω, t, θ, μ)`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The gate `γ(a - x) = max(0, min(1, a - x))`: `0` for `x ≥ a`, `1` for `x ≤ a - 1`. -/
def gate (a x : ℝ) : ℝ := max 0 (min 1 (a - x))

lemma gate_nonneg (a x : ℝ) : 0 ≤ gate a x := le_max_left _ _

lemma gate_le_one (a x : ℝ) : gate a x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma abs_gate_le_one (a x : ℝ) : |gate a x| ≤ 1 := by
  rw [abs_of_nonneg (gate_nonneg a x)]; exact gate_le_one a x

lemma gate_eq_zero {a x : ℝ} (h : a ≤ x) : gate a x = 0 := by
  unfold gate
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma le_gate {η a x : ℝ} (hη : η ≤ 1) (h : η ≤ a - x) : η ≤ gate a x :=
  le_max_of_le_right (le_min hη h)

lemma abs_gate_sub_le (a x y : ℝ) : |gate a x - gate a y| ≤ |x - y| := by
  unfold gate
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) (le_of_eq ?_)
  rw [show a - x - (a - y) = -(x - y) by ring, abs_neg]

lemma continuous_gate : Continuous fun p : ℝ × ℝ => gate p.1 p.2 :=
  continuous_const.max (continuous_const.min (continuous_fst.sub continuous_snd))

/-- The second unit vector of `ℝ²`. -/
def hgV : Vec 2 := EuclideanSpace.single 1 1

lemma norm_hgV : ‖hgV‖ = 1 := by simp [hgV]

/-- The generator with `b = -G^* y + β(t) e₂`, `σ = -G^* z - c(ω, t) γ(thr(t) - x₂) e₂`, `f = 0`,
`g = 0`. -/
def gatedGrowth (c : Ω → ℝ → ℝ) (β thr : ℝ → ℝ) : Generator Ω 2 1 1 where
  b _ t θ _ := -Matrix.toEuclideanLin hgG.transpose θ.y + β t • hgV
  σ ω t θ _ := -Mat.leftMul hgG.transpose θ.z + (-(c ω t * gate (thr t) (θ.x 1))) • hgE
  f _ _ _ _ := 0
  g _ _ _ := 0

variable {c : Ω → ℝ → ℝ} {β thr : ℝ → ℝ}

/-! ### (H.1) -/

/-- `gatedGrowth c β thr` satisfies (H.1)(1) with `G = (1 0)`, `α = 0`, `β₁ = 1`, `β₂ = 0`: the
second components of `b` and `σ` do not enter. -/
lemma gatedGrowth_monotone (P : Measure Ω) (T : ℝ) :
    MonotonicityH1 P T (gatedGrowth c β thr) hgG 0 1 0 where
  constants := monotonicityConstants_hidden
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [gatedGrowth, Triple.x_mk, Triple.y_mk, Triple.z_mk]
    have hb : ∀ ω, ⟪-Matrix.toEuclideanLin hgG.transpose (Y₁ ω) + β t • hgV
        - (-Matrix.toEuclideanLin hgG.transpose (Y₂ ω) + β t • hgV),
        Matrix.toEuclideanLin hgG.transpose (Y₁ ω - Y₂ ω)⟫_ℝ
        = -‖Matrix.toEuclideanLin hgG.transpose (Y₁ ω - Y₂ ω)‖ ^ 2 := fun ω => by
      rw [add_sub_add_right_eq_sub, neg_sub_neg, ← neg_sub, hgG_toEuclideanLin_sub,
        inner_neg_left, real_inner_self_eq_norm_sq]
    have hσ : ∀ ω, ⟪(-Mat.leftMul hgG.transpose (Z₁ ω)
          + (-(c ω t * gate (thr t) (X₁ ω 1))) • hgE)
        - (-Mat.leftMul hgG.transpose (Z₂ ω) + (-(c ω t * gate (thr t) (X₂ ω 1))) • hgE),
        Mat.leftMul hgG.transpose (Z₁ ω - Z₂ ω)⟫_ℝ
        = -‖Mat.leftMul hgG.transpose (Z₁ ω - Z₂ ω)‖ ^ 2 := fun ω => by
      have : (-Mat.leftMul hgG.transpose (Z₁ ω) + (-(c ω t * gate (thr t) (X₁ ω 1))) • hgE)
          - (-Mat.leftMul hgG.transpose (Z₂ ω) + (-(c ω t * gate (thr t) (X₂ ω 1))) • hgE)
          = -Mat.leftMul hgG.transpose (Z₁ ω - Z₂ ω)
            + (-(c ω t * gate (thr t) (X₁ ω 1)) - -(c ω t * gate (thr t) (X₂ ω 1))) • hgE := by
        rw [← leftMul_sub', sub_smul]; abel
      rw [this, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
        inner_hgE_leftMul, mul_zero, add_zero]
    simp only [hb, hσ, neg_zero, inner_zero_left, integral_zero, add_zero,
      integral_neg]
    linarith
  terminal X₁ X₂ _ _ := by
    simp [gatedGrowth]

/-- `gatedGrowth c β thr` satisfies (H.1)(2) with `L = 3` when `|c| ≤ 1`. -/
lemma gatedGrowth_lipschitz (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (gatedGrowth c β thr) 3 where
  nonneg := by norm_num
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖-Matrix.toEuclideanLin hgG.transpose θ₁.y + β t • hgV
        - (-Matrix.toEuclideanLin hgG.transpose θ₂.y + β t • hgV)‖ ≤ _
      rw [add_sub_add_right_eq_sub, neg_sub_neg, norm_sub_rev, hgG_toEuclideanLin_sub,
        norm_hgGt_y, ← Triple.y_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have hz := Triple.norm_z_le (θ₁ - θ₂)
      have hx := Triple.norm_x_le (θ₁ - θ₂)
      have hx1 := abs_coord_two_le (θ₁ - θ₂).x 1
      have := hW μ₁ μ₂
      have heq : (-Mat.leftMul hgG.transpose θ₁.z + (-(c ω t * gate (thr t) (θ₁.x 1))) • hgE)
          - (-Mat.leftMul hgG.transpose θ₂.z + (-(c ω t * gate (thr t) (θ₂.x 1))) • hgE)
          = -Mat.leftMul hgG.transpose (θ₁ - θ₂).z
            + (-(c ω t * (gate (thr t) (θ₁.x 1) - gate (thr t) (θ₂.x 1)))) • hgE := by
        rw [Triple.z_sub, ← leftMul_sub', mul_sub]
        simp only [neg_smul, sub_smul]
        abel
      change ‖(-Mat.leftMul hgG.transpose θ₁.z + (-(c ω t * gate (thr t) (θ₁.x 1))) • hgE)
          - (-Mat.leftMul hgG.transpose θ₂.z + (-(c ω t * gate (thr t) (θ₂.x 1))) • hgE)‖
          ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_leftMul_hgGt, norm_smul, norm_hgE, mul_one, Real.norm_eq_abs, abs_neg]
      have h1 : |c ω t * (gate (thr t) (θ₁.x 1) - gate (thr t) (θ₂.x 1))| ≤ |(θ₁ - θ₂).x 1| := by
        rw [abs_mul, Triple.x_sub, PiLp.sub_apply]
        exact (mul_le_of_le_one_left (abs_nonneg _) (habs ω t)).trans (abs_gate_sub_le _ _ _)
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW μ₁ μ₂
      change ‖(0 : Vec 1) - 0‖ ≤ _
      rw [sub_self, norm_zero]; positivity
    · have := hW ν₁ ν₂
      change ‖(0 : Vec 1) - 0‖ ≤ _
      rw [sub_self, norm_zero]; positivity

/-- `gatedGrowth c β thr` is measurable in `(ω, θ)` when every `c(·, t)` is measurable. -/
lemma gatedGrowth_isMeasurable (hc : ∀ t, Measurable fun ω => c ω t) (T : ℝ) :
    (gatedGrowth c β thr).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ :=
    ((Matrix.toEuclideanLin hgG.transpose).continuous_of_finiteDimensional.measurable.comp
      (Triple.continuous_y.measurable.comp measurable_snd)).neg.add_const _
  σ t _ _ _ := by
    have hz : Measurable fun p : Ω × Triple 2 1 1 => p.2.z :=
      Triple.continuous_z.measurable.comp measurable_snd
    have hx : Measurable fun p : Ω × Triple 2 1 1 => p.2.x 1 :=
      ((EuclideanSpace.proj (1 : Fin 2) : Vec 2 →L[ℝ] ℝ).continuous.measurable).comp
        (Triple.continuous_x.measurable.comp measurable_snd)
    have hlm : Measurable fun p : Ω × Triple 2 1 1 => Mat.leftMul hgG.transpose p.2.z := by
      have : (fun p : Ω × Triple 2 1 1 => Mat.leftMul hgG.transpose p.2.z)
          = fun p => Mat.leftMulL hgG.transpose p.2.z := by
        funext p; rw [Mat.leftMulL_apply]
      rw [this]
      exact (Mat.leftMulL hgG.transpose).continuous.measurable.comp hz
    have hg : Measurable fun p : Ω × Triple 2 1 1 => gate (thr t) (p.2.x 1) :=
      (continuous_gate.measurable.comp (measurable_const.prodMk measurable_id)).comp hx
    exact hlm.neg.add ((((hc t).comp measurable_fst).mul hg).neg.smul_const _)
  f _ _ _ _ := measurable_const
  g _ _ := measurable_const

/-- The part of (H.1)(3) on the coefficients holds for `gatedGrowth c β thr` and every filtration
when the thresholds are nonpositive: at the origin `b` is deterministic and `σ` vanishes. -/
lemma gatedGrowth_coeffIntegrability (hthr : ∀ t, thr t ≤ 0) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (gatedGrowth c β thr) where
  b := fun t _ => by
    have h : (fun ω => (gatedGrowth c β thr).b ω t 0 (Measure.dirac 0)) = fun _ => β t • hgV := by
      funext ω
      simp [gatedGrowth]
    rw [h]; exact memL2At_const _
  σ := fun t _ => by
    have h : (fun ω => (gatedGrowth c β thr).σ ω t 0 (Measure.dirac 0)) = fun _ => 0 := by
      funext ω
      have hz : Mat.leftMul hgG.transpose (0 : Mat 1 1) = 0 := by
        rw [← Mat.leftMulL_apply, map_zero]
      simp [gatedGrowth, gate_eq_zero (hthr t), hz]
    rw [h]; exact memL2At_const _
  f := fun _ _ => memL2At_const _
  g := memL2At_const _

/-- `gatedGrowth c β thr` satisfies (H.1) with a constant initial value, `G = (1 0)`, `α = 0`,
`β₁ = 1`, `β₂ = 0` and `L = 3`, for every filtration, when the thresholds are nonpositive. -/
theorem gatedGrowth_assumptionH1 (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (hthr : ∀ t, thr t ≤ 0) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) (x₀ : Vec 2) :
    AssumptionH1 P 𝓕 T (fun _ => x₀) (gatedGrowth c β thr) hgG 0 1 0 3 where
  measurable := gatedGrowth_isMeasurable hc T
  monotone := gatedGrowth_monotone P T
  lipschitz := gatedGrowth_lipschitz habs P T
  integrable := ⟨memL2At_const _, gatedGrowth_coeffIntegrability hthr P 𝓕 T⟩

/-! ### (H.2) and joint measurability -/

/-- `gatedGrowth c β thr` satisfies (H.2) with a modulus `ρ` that bounds the oscillation in time
of `β` and of `c(ω, t) γ(thr(t) - x)`, for every `ω` and `x`. -/
theorem gatedGrowth_timeRegularity {ρ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone ρ) (h0 : ρ 0 = 0)
    (hcont : ContinuousAt ρ 0)
    (hβ : ∀ t s, ENNReal.ofReal |β t - β s| ≤ ρ (ENNReal.ofReal |t - s|))
    (hρ : ∀ ω t s x, ENNReal.ofReal |c ω t * gate (thr t) x - c ω s * gate (thr s) x|
      ≤ ρ (ENNReal.ofReal |t - s|))
    (P : Measure Ω) (T : ℝ) : TimeRegularity P T (gatedGrowth c β thr) ρ where
  monotone := hmono
  map_zero := h0
  continuousAt_zero := hcont
  ae := ae_of_all _ fun ω t _ s _ θ μ _ => by
    refine ⟨?_, ?_, by simp [gatedGrowth]⟩
    · have heq : (gatedGrowth c β thr).b ω t θ μ - (gatedGrowth c β thr).b ω s θ μ
          = (β t - β s) • hgV := by
        simp only [gatedGrowth]
        rw [sub_smul]
        abel
      rw [heq, enorm_smul, ← ofReal_norm (x := hgV), norm_hgV, ENNReal.ofReal_one, mul_one,
        ← ofReal_norm, Real.norm_eq_abs]
      exact hβ t s
    · have heq : (gatedGrowth c β thr).σ ω t θ μ - (gatedGrowth c β thr).σ ω s θ μ
          = (-(c ω t * gate (thr t) (θ.x 1) - c ω s * gate (thr s) (θ.x 1))) • hgE := by
        simp only [gatedGrowth]
        rw [neg_sub, sub_smul, neg_smul, neg_smul]
        abel
      rw [heq, enorm_smul, ← ofReal_norm (x := hgE), norm_hgE, ENNReal.ofReal_one, mul_one,
        ← ofReal_norm, Real.norm_eq_abs, abs_neg]
      exact hρ ω t s _

/-- The coefficients of `gatedGrowth c β thr` are measurable jointly in `(ω, t, θ, μ)` when `c` is
measurable jointly in `(ω, t)` and `β`, `thr` are measurable. -/
theorem gatedGrowth_jointlyMeasurable (hc : Measurable fun p : Ω × ℝ => c p.1 p.2)
    (hβm : Measurable β) (hthrm : Measurable thr) :
    (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        (gatedGrowth c β thr).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        (gatedGrowth c β thr).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        (gatedGrowth c β thr).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) =>
        (gatedGrowth c β thr).g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have ht : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) => p.2.1 :=
    measurable_fst.comp measurable_snd
  have hz := Triple.continuous_z.measurable.comp hθ
  refine ⟨((Matrix.toEuclideanLin hgG.transpose).continuous_of_finiteDimensional.measurable.comp
    (Triple.continuous_y.measurable.comp hθ)).neg.add ((hβm.comp ht).smul_const _), ?_,
    measurable_const, measurable_const⟩
  have hcm : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) => c p.1 p.2.1 :=
    hc.comp (measurable_fst.prodMk ht)
  have hx : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) => p.2.2.1.x 1 :=
    ((EuclideanSpace.proj (1 : Fin 2) : Vec 2 →L[ℝ] ℝ).continuous.measurable).comp
      (Triple.continuous_x.measurable.comp hθ)
  have hg : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
      gate (thr p.2.1) (p.2.2.1.x 1) :=
    continuous_gate.measurable.comp ((hthrm.comp ht).prodMk hx)
  have hlm : Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
      Mat.leftMul hgG.transpose p.2.2.1.z := by
    have : (fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
        Mat.leftMul hgG.transpose p.2.2.1.z) = fun p => Mat.leftMulL hgG.transpose p.2.2.1.z := by
      funext p; rw [Mat.leftMulL_apply]
    rw [this]
    exact (Mat.leftMulL hgG.transpose).continuous.measurable.comp hz
  exact hlm.neg.add ((hcm.mul hg).neg.smul_const _)

end MVFBSDE
