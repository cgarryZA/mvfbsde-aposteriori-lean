/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.GrowthGenerator

/-!
# A diffusion coefficient with a random factor, on any probability space

In dimensions `n = m = d = 1`, for a random field `c : Ω → ℝ → ℝ` with `|c| ≤ 1`, the generator
`cGrowthGenerator c` has `b = 0`, `σ(ω, t, x, y, z, μ) = -z + c(ω, t) x`, `f = x` and `g = x`.
It satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2` on every probability
space and for every filtration (`cGrowthGenerator_assumptionH1`); it is adapted only when `c` is.

When a driving martingale `W` on `π_N` (with `T = 1`) satisfies `c(t_0) ΔW_0 = 0` and
`c(t_i) ΔW_i = √τ_N` for `1 ≤ i < N`, the factor `c` reads the increment of the current step and
the forward equation grows like `(1 + √τ_N)^{i-1}`:

* `shiftTuple N` is a deterministic solution of (2.1) with initial value `1`
  (`shiftTuple_isSolution`);
* the zero tuple has estimator `1` for the initial value `1` (`estimator_zero_cGrowth`) and its
  squared error against `shiftTuple N` is at least `N - 2` (`errorSq_zero_shiftTuple_ge`).

The generator `couplingGenerator c` has `b = -y`, `σ = -z + c(ω, t) y`, `f = x`, `g = x` and
satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2`, `L = 2` when `|c| ≤ 1`. When
`c(t_0) ΔW_0 = 0` and `c(t_i) ΔW_i = w_i √τ_N` for the weights `w_i = designW N i` (`N ≥ 64`),
the scheme (2.1) with initial value `0` has, besides the zero tuple, the deterministic solution
`designTuple N` with `X_N > 0` (`designTuple_solvesScheme`, `designX_last_pos`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constant initial value `1` in dimension one, on any space. -/
def unitInit : Ω → Vec 1 := fun _ => EuclideanSpace.single 0 1

/-- The generator in dimension one with `b = 0`, `σ = -z + c(ω, t) · x`, `f = x`, `g = x`. -/
def cGrowthGenerator (c : Ω → ℝ → ℝ) : Generator Ω 1 1 1 where
  b _ _ _ _ := 0
  σ ω t θ _ := -θ.z + (c ω t * θ.x 0) • Mat.identity 1
  f _ _ θ _ := θ.x
  g _ x _ := x

variable {c : Ω → ℝ → ℝ}

/-- The coefficients of `cGrowthGenerator c` are measurable jointly in `(ω, t, θ, μ)` when `c`
is measurable jointly in `(ω, t)`. -/
theorem cGrowthGenerator_jointlyMeasurable (hc : Measurable fun p : Ω × ℝ => c p.1 p.2) :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (cGrowthGenerator c).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (cGrowthGenerator c).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (cGrowthGenerator c).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
        (cGrowthGenerator c).g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine ⟨measurable_const, ?_, Triple.continuous_x.measurable.comp hθ,
    measurable_fst.comp measurable_snd⟩
  have hcm : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => c p.1 p.2.1 :=
    hc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (Triple.continuous_z.measurable.comp hθ).neg.add
    ((hcm.mul (continuous_coord.measurable.comp
      (Triple.continuous_x.measurable.comp hθ))).smul_const _)

/-- `cGrowthGenerator c` is measurable in `(ω, θ)` when every `c(·, t)` is measurable. -/
lemma cGrowthGenerator_isMeasurable (hc : ∀ t, Measurable fun ω => c ω t) (T : ℝ) :
    (cGrowthGenerator c).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ := measurable_const
  σ t _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg.add
    (Measurable.smul_const (((hc t).comp measurable_fst).mul
      (continuous_coord.measurable.comp (Triple.continuous_x.measurable.comp measurable_snd))) _)
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

/-- `cGrowthGenerator c` satisfies (H.1)(2) with `L = 2` when `|c| ≤ 1`. -/
lemma cGrowthGenerator_lipschitz (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (cGrowthGenerator c) 2 where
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
      have hcx := abs_coord_le (θ₁ - θ₂).x
      have := hW μ₁ μ₂
      have heq : (-θ₁.z + (c ω t * θ₁.x 0) • Mat.identity 1)
          - (-θ₂.z + (c ω t * θ₂.x 0) • Mat.identity 1)
          = -(θ₁ - θ₂).z + (c ω t * (θ₁ - θ₂).x 0) • Mat.identity 1 := by
        simp only [Triple.z_sub, Triple.x_sub, PiLp.sub_apply, mul_sub, sub_smul]; abel
      change ‖(-θ₁.z + (c ω t * θ₁.x 0) • Mat.identity 1)
          - (-θ₂.z + (c ω t * θ₂.x 0) • Mat.identity 1)‖ ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, norm_identity_one, mul_one, Real.norm_eq_abs, abs_mul]
      have h1 : |c ω t| * |(θ₁ - θ₂).x 0| ≤ |(θ₁ - θ₂).x 0| :=
        mul_le_of_le_one_left (abs_nonneg _) (habs ω t)
      linarith
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖θ₁.x - θ₂.x‖ ≤ _
      rw [← Triple.x_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW ν₁ ν₂
      change ‖x₁ - x₂‖ ≤ _
      nlinarith [norm_nonneg (x₁ - x₂)]

/-- `cGrowthGenerator c` satisfies (H.1)(1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4` when
every `c(·, t)` is measurable and `|c| ≤ 1`. -/
lemma cGrowthGenerator_monotone (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    MonotonicityH1 P T (cGrowthGenerator c) 1 1 0 (3 / 4) where
  constants := monotonicityConstants_growth
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [cGrowthGenerator, Triple.x_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one, sub_self, inner_zero_left, integral_zero,
      zero_add, neg_zero, zero_mul, zero_sub]
    set I := Mat.identity 1
    have hσ : ∀ ω, ⟪(-Z₁ ω + (c ω t * X₁ ω 0) • I) - (-Z₂ ω + (c ω t * X₂ ω 0) • I),
        Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2
          + (c ω t * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      have : (-Z₁ ω + (c ω t * X₁ ω 0) • I) - (-Z₂ ω + (c ω t * X₂ ω 0) • I)
          = -(Z₁ ω - Z₂ ω) + (c ω t * (X₁ ω 0 - X₂ ω 0)) • I := by
        rw [mul_sub, sub_smul]; abel
      rw [this, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hσ, hX, integral_neg]
    have iX := integrable_norm_sq_sub hX₁ hX₂
    have iZ := integrable_norm_sq_sub hZ₁ hZ₂
    have hb : ∀ ω, |(c ω t * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ|
        ≤ ‖X₁ ω - X₂ ω‖ * ‖Z₁ ω - Z₂ ω‖ := fun ω => by
      rw [abs_mul, abs_mul]
      have h1 := abs_coord_le (X₁ ω - X₂ ω)
      have h2 := abs_real_inner_le_norm I (Z₁ ω - Z₂ ω)
      rw [norm_identity_one, one_mul] at h2
      simp only [PiLp.sub_apply] at h1
      have h3 : |c ω t| * |X₁ ω 0 - X₂ ω 0| ≤ ‖X₁ ω - X₂ ω‖ :=
        (mul_le_of_le_one_left (abs_nonneg _) (habs ω t)).trans h1
      exact mul_le_mul h3 h2 (abs_nonneg _) (norm_nonneg _)
    have hpt : ∀ ω, -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ
        ≤ (1 / 4) * ‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      nlinarith [abs_le.1 (hb ω), sq_nonneg (‖X₁ ω - X₂ ω‖ / 2 - ‖Z₁ ω - Z₂ ω‖)]
    have hmeas : AEStronglyMeasurable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P :=
      iZ.1.neg.add ((((hc t).aestronglyMeasurable.mul
        (continuous_coord.comp_aestronglyMeasurable (hX₁.sub hX₂).1)).mul
        (aestronglyMeasurable_const.inner (hZ₁.sub hZ₂).1)))
    have ia : Integrable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P := by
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
    simp only [cGrowthGenerator, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

/-- The part of (H.1)(3) on the coefficients holds for `cGrowthGenerator c` and every
filtration: its coefficients vanish at the origin. -/
lemma cGrowthGenerator_coeffIntegrability (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (cGrowthGenerator c) where
  b := fun _ _ => memL2At_const _
  σ := fun _ _ => by simpa [cGrowthGenerator] using memL2At_const (P := P) (0 : Mat 1 1)
  f := fun _ _ => by simpa [cGrowthGenerator] using memL2At_const (P := P) (0 : Vec 1)
  g := memL2At_const _

/-- `cGrowthGenerator c` satisfies (H.1) with the initial value `1`, `G = I_1`, `α = 1`,
`β₁ = 0`, `β₂ = 3/4` and `L = 2`, for every filtration. -/
theorem cGrowthGenerator_assumptionH1 (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    AssumptionH1 P 𝓕 T unitInit (cGrowthGenerator c) 1 1 0 (3 / 4) 2 where
  measurable := cGrowthGenerator_isMeasurable hc T
  monotone := cGrowthGenerator_monotone hc habs P T
  lipschitz := cGrowthGenerator_lipschitz habs P T
  integrable := ⟨memL2At_const _, cGrowthGenerator_coeffIntegrability P 𝓕 T⟩

/-- The deterministic 4-tuple with `r = 1 + √τ_N`, `T = 1`: `X_i = r^{i-1}` (so `X_0 = X_1 = 1`),
`Y_0 = r^N - √τ_N + τ_N`, `Y_i = r^N - √τ_N r^{i-1}` for `i ≥ 1`, `Z = 0`, `M = 0`. -/
def shiftTuple (N : ℕ) : Tuple Ω 1 1 1 N where
  X i _ := (1 + Real.sqrt (stepSize 1 N)) ^ ((i : ℕ) - 1) • EuclideanSpace.single 0 1
  Y i _ := (if (i : ℕ) = 0 then
      (1 + Real.sqrt (stepSize 1 N)) ^ N - Real.sqrt (stepSize 1 N) + stepSize 1 N
    else (1 + Real.sqrt (stepSize 1 N)) ^ N
      - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ ((i : ℕ) - 1))
      • EuclideanSpace.single 0 1
  Z _ _ := 0
  M _ _ := 0

lemma shiftTuple_inSN (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) : InSN P 𝓕 1 N W (shiftTuple N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) P 𝓕 1 N W
  exact ⟨fun _ => memL2At_const _, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

/-- `shiftTuple N` solves (2.1) for `cGrowthGenerator c` with initial value `1` and any driving
process `W` with `c(t_0) ΔW_0 = 0` and `c(t_i) ΔW_i = √τ_N` for `1 ≤ i < N`. -/
lemma shiftTuple_solvesScheme (P : Measure Ω) {N : ℕ} (hN : 1 ≤ N)
    {W : Fin (N + 1) → Ω → Vec 1}
    (hcW : ∀ (i : Fin N) ω, c ω (gridTime 1 N i) * increment W i ω 0 =
      if (i : ℕ) = 0 then 0 else Real.sqrt (stepSize 1 N)) :
    SolvesScheme P 1 N unitInit (cGrowthGenerator c) W (shiftTuple N) where
  forward i := ae_of_all _ fun ω => by
    ext k; fin_cases k
    have h := hcW i ω
    simp only [increment_apply, PiLp.sub_apply] at h
    have hmv : ∀ (a : ℝ) (v : Vec 1), Mat.mulVec (a • Mat.identity 1) v 0 = a * v 0 := by
      intro a v; simp [Mat.mulVec_apply, Mat.identity]
    simp only [increment_apply, cGrowthGenerator, Tuple.Θ, shiftTuple, Triple.x_mk, Triple.z_mk,
      neg_zero, zero_add, smul_zero, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, if_true, mul_one, Fin.zero_eta, Fin.isValue,
      hmv]
    rw [Fin.val_succ, Fin.val_castSucc]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi] at h ⊢
      simp only [if_true] at h
      simp only [zero_add, Nat.sub_self, pow_zero, sub_self, zero_tsub]
      linear_combination (-1 : ℝ) * h
    · rw [if_neg hi.ne'] at h
      obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      rw [hk] at h ⊢
      simp only [Nat.add_sub_cancel, pow_succ]
      linear_combination (-(1 + Real.sqrt (stepSize 1 N)) ^ k) * h
  backward i := ae_of_all _ fun ω => by
    have h2 := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
    ext k; fin_cases k
    simp only [increment_apply, cGrowthGenerator, Tuple.Θ, shiftTuple, Triple.x_mk,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      PiLp.single_apply, if_true, mul_one, Fin.zero_eta, Fin.isValue,
      Mat.mulVec_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_self]
    rw [Fin.val_succ, Fin.val_castSucc]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi]
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel, pow_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        if_false]
      linear_combination (-(1 + Real.sqrt (stepSize 1 N)) ^ k) * h2
  initial := ae_of_all _ fun ω => by simp [shiftTuple, unitInit]
  terminal := ae_of_all _ fun ω => by
    ext k; fin_cases k
    obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp only [cGrowthGenerator, shiftTuple, Fin.val_last, PiLp.smul_apply, smul_eq_mul]
    rw [if_neg (by omega)]
    subst hk
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

lemma shiftTuple_isSolution (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) {N : ℕ} (hN : 1 ≤ N) {W : Fin (N + 1) → Ω → Vec 1}
    (hcW : ∀ (i : Fin N) ω, c ω (gridTime 1 N i) * increment W i ω 0 =
      if (i : ℕ) = 0 then 0 else Real.sqrt (stepSize 1 N)) :
    IsSolution P 𝓕 1 N unitInit (cGrowthGenerator c) W (shiftTuple N) :=
  ⟨shiftTuple_inSN P 𝓕 N W, shiftTuple_solvesScheme P hN hcW⟩

lemma meanSq_smul_single {P : Measure Ω} [IsProbabilityMeasure P] (a : ℝ) :
    meanSq P (fun _ => a • (EuclideanSpace.single 0 1 : Vec 1)) = ENNReal.ofReal (a ^ 2) := by
  unfold meanSq
  rw [lintegral_const, measure_univ, mul_one, enorm_sq_eq_ofReal, norm_smul, mul_pow,
    PiLp.norm_single, norm_one, one_pow, mul_one, Real.norm_eq_abs, sq_abs]

/-- The estimator of the zero tuple for `cGrowthGenerator c` and the initial value `1` is `1`. -/
lemma estimator_zero_cGrowth {P : Measure Ω} [IsProbabilityMeasure P] (T : ℝ) (N : ℕ)
    (W : Fin (N + 1) → Ω → Vec 1) :
    estimator P T N unitInit (cGrowthGenerator c) W 0 = 1 := by
  have he : meanSq P (fun ω => (0 : Tuple Ω 1 1 1 N).X 0 ω - unitInit ω) = 1 := by
    have := meanSq_smul_single (P := P) (-1)
    simp only [neg_one_sq, ENNReal.ofReal_one, neg_smul, one_smul] at this
    simpa [unitInit] using this
  unfold estimator
  rw [he]
  simp [cGrowthGenerator, meanSq]

/-- With `T = 1`, the squared error of the zero tuple against `shiftTuple N` is at least
`N - 2`: its forward term at `t_N` is `(1 + √τ_N)^{2(N-1)} ≥ ((N - 1) √τ_N)²`. -/
lemma errorSq_zero_shiftTuple_ge {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal ((N : ℝ) - 2) ≤ errorSq P 1 N 0 (shiftTuple N) := by
  set s := Real.sqrt (stepSize 1 N)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 / N := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : ((N - 1 : ℕ) : ℝ) * s ≤ (1 + s) ^ (N - 1) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ s by linarith) (N - 1)
    linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
  have hsq : (N : ℝ) - 2 ≤ ((1 + s) ^ (N - 1)) ^ 2 := by
    have h1 : ((N : ℝ) - 1) ^ 2 * s ^ 2 = (N - 1) ^ 2 / N := by rw [hs2]; ring
    have h2 : (N : ℝ) - 2 ≤ (N - 1) ^ 2 / N := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h3 : ((N : ℝ) - 1) * s ≤ (1 + s) ^ (N - 1) := by rw [← hcast]; exact hpow
    have h4 : 0 ≤ ((N : ℝ) - 1) * s := mul_nonneg (by linarith) hs0
    nlinarith [pow_le_pow_left₀ h4 h3 2]
  have hX : meanSq P (fun ω => (0 : Tuple Ω 1 1 1 N).X (Fin.last N) ω
      - (shiftTuple N).X (Fin.last N) ω) = ENNReal.ofReal (((1 + s) ^ (N - 1)) ^ 2) := by
    have := meanSq_smul_single (P := P) (-(1 + s) ^ (N - 1))
    rw [neg_sq] at this
    rw [← this]
    congr 1
    funext ω
    simp [shiftTuple, s, neg_smul]
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [← hX]
  unfold errorSq
  refine le_trans ?_ (le_self_add)
  refine le_trans ?_ (le_self_add)
  refine le_trans ?_ (le_iSup _ (Fin.last N))
  exact le_self_add

/-- The zero tuple solves (2.1) for `cGrowthGenerator c` with initial value `0`. -/
lemma zero_solvesScheme_cGrowth (P : Measure Ω) (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) :
    SolvesScheme P 1 N 0 (cGrowthGenerator c) W 0 where
  forward _ := ae_of_all _ fun ω => by simp [cGrowthGenerator]
  backward _ := ae_of_all _ fun ω => by simp [cGrowthGenerator]
  initial := ae_of_all _ fun _ => rfl
  terminal := ae_of_all _ fun _ => rfl

/-! ### A diffusion coefficient coupling `Y` to the noise -/

section Coupling

/-- The generator in dimension one with `b = -y`, `σ = -z + c(ω, t) · y`, `f = x`, `g = x`. -/
def couplingGenerator (c : Ω → ℝ → ℝ) : Generator Ω 1 1 1 where
  b _ _ θ _ := -θ.y
  σ ω t θ _ := -θ.z + (c ω t * θ.y 0) • Mat.identity 1
  f _ _ θ _ := θ.x
  g _ x _ := x

/-- The coefficients of `couplingGenerator c` are measurable jointly in `(ω, t, θ, μ)` when `c`
is measurable jointly in `(ω, t)`. -/
theorem couplingGenerator_jointlyMeasurable (hc : Measurable fun p : Ω × ℝ => c p.1 p.2) :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (couplingGenerator c).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (couplingGenerator c).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (couplingGenerator c).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
        (couplingGenerator c).g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine ⟨(Triple.continuous_y.measurable.comp hθ).neg, ?_,
    Triple.continuous_x.measurable.comp hθ, measurable_fst.comp measurable_snd⟩
  have hcm : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => c p.1 p.2.1 :=
    hc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (Triple.continuous_z.measurable.comp hθ).neg.add
    ((hcm.mul (continuous_coord.measurable.comp
      (Triple.continuous_y.measurable.comp hθ))).smul_const _)

/-- `couplingGenerator c` is measurable in `(ω, θ)` when every `c(·, t)` is measurable. -/
lemma couplingGenerator_isMeasurable (hc : ∀ t, Measurable fun ω => c ω t) (T : ℝ) :
    (couplingGenerator c).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ t _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg.add
    (Measurable.smul_const (((hc t).comp measurable_fst).mul
      (continuous_coord.measurable.comp (Triple.continuous_y.measurable.comp measurable_snd))) _)
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

/-- `couplingGenerator c` satisfies (H.1)(2) with `L = 2` when `|c| ≤ 1`. -/
lemma couplingGenerator_lipschitz (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (couplingGenerator c) 2 where
  nonneg := zero_le_two
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖-θ₁.y - -θ₂.y‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev, ← Triple.y_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have hz := Triple.norm_z_le (θ₁ - θ₂)
      have hy := Triple.norm_y_le (θ₁ - θ₂)
      have hcy := abs_coord_le (θ₁ - θ₂).y
      have := hW μ₁ μ₂
      have heq : (-θ₁.z + (c ω t * θ₁.y 0) • Mat.identity 1)
          - (-θ₂.z + (c ω t * θ₂.y 0) • Mat.identity 1)
          = -(θ₁ - θ₂).z + (c ω t * (θ₁ - θ₂).y 0) • Mat.identity 1 := by
        simp only [Triple.z_sub, Triple.y_sub, PiLp.sub_apply, mul_sub, sub_smul]; abel
      change ‖(-θ₁.z + (c ω t * θ₁.y 0) • Mat.identity 1)
          - (-θ₂.z + (c ω t * θ₂.y 0) • Mat.identity 1)‖ ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, norm_identity_one, mul_one, Real.norm_eq_abs, abs_mul]
      have h1 : |c ω t| * |(θ₁ - θ₂).y 0| ≤ |(θ₁ - θ₂).y 0| :=
        mul_le_of_le_one_left (abs_nonneg _) (habs ω t)
      linarith
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖θ₁.x - θ₂.x‖ ≤ _
      rw [← Triple.x_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW ν₁ ν₂
      change ‖x₁ - x₂‖ ≤ _
      nlinarith [norm_nonneg (x₁ - x₂)]

/-- `couplingGenerator c` satisfies (H.1)(1) with `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2` when
every `c(·, t)` is measurable and `|c| ≤ 1`. -/
lemma couplingGenerator_monotone (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) (T : ℝ) :
    MonotonicityH1 P T (couplingGenerator c) 1 1 (1 / 2) (1 / 2) where
  constants := monotonicityConstants_half
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [couplingGenerator, Triple.x_mk, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one]
    set I := Mat.identity 1
    have hb : ∀ ω, ⟪-Y₁ ω - -Y₂ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hσ : ∀ ω, ⟪(-Z₁ ω + (c ω t * Y₁ ω 0) • I) - (-Z₂ ω + (c ω t * Y₂ ω 0) • I),
        Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2
          + (c ω t * (Y₁ ω 0 - Y₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      have : (-Z₁ ω + (c ω t * Y₁ ω 0) • I) - (-Z₂ ω + (c ω t * Y₂ ω 0) • I)
          = -(Z₁ ω - Z₂ ω) + (c ω t * (Y₁ ω 0 - Y₂ ω 0)) • I := by
        rw [mul_sub, sub_smul]; abel
      rw [this, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hb, hσ, hX, integral_neg]
    have iX := integrable_norm_sq_sub hX₁ hX₂
    have iY := integrable_norm_sq_sub hY₁ hY₂
    have iZ := integrable_norm_sq_sub hZ₁ hZ₂
    have h1 : ∀ ω, |(c ω t * (Y₁ ω 0 - Y₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ|
        ≤ ‖Y₁ ω - Y₂ ω‖ * ‖Z₁ ω - Z₂ ω‖ := fun ω => by
      rw [abs_mul, abs_mul]
      have h1 := abs_coord_le (Y₁ ω - Y₂ ω)
      have h2 := abs_real_inner_le_norm I (Z₁ ω - Z₂ ω)
      rw [norm_identity_one, one_mul] at h2
      simp only [PiLp.sub_apply] at h1
      have h3 : |c ω t| * |Y₁ ω 0 - Y₂ ω 0| ≤ ‖Y₁ ω - Y₂ ω‖ :=
        (mul_le_of_le_one_left (abs_nonneg _) (habs ω t)).trans h1
      exact mul_le_mul h3 h2 (abs_nonneg _) (norm_nonneg _)
    have hpt : ∀ ω, -‖Z₁ ω - Z₂ ω‖ ^ 2 + (c ω t * (Y₁ ω 0 - Y₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ
        ≤ (1 / 2) * ‖Y₁ ω - Y₂ ω‖ ^ 2 - (1 / 2) * ‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      nlinarith [abs_le.1 (h1 ω), sq_nonneg (‖Y₁ ω - Y₂ ω‖ - ‖Z₁ ω - Z₂ ω‖)]
    have hmeas : AEStronglyMeasurable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (Y₁ ω 0 - Y₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P :=
      iZ.1.neg.add ((((hc t).aestronglyMeasurable.mul
        (continuous_coord.comp_aestronglyMeasurable (hY₁.sub hY₂).1)).mul
        (aestronglyMeasurable_const.inner (hZ₁.sub hZ₂).1)))
    have ia : Integrable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (c ω t * (Y₁ ω 0 - Y₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P := by
      refine Integrable.mono' ((iY.add iZ).add iZ) hmeas (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith [h1 ω, sq_nonneg (‖Y₁ ω - Y₂ ω‖ - ‖Z₁ ω - Z₂ ω‖)]
    have hmono := integral_mono ia ((iY.const_mul (1 / 2)).sub (iZ.const_mul (1 / 2))) hpt
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub (iY.const_mul _) (iZ.const_mul _), integral_const_mul,
      integral_const_mul] at hmono
    have hX0 : 0 ≤ ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [couplingGenerator, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

lemma couplingGenerator_coeffIntegrability (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (couplingGenerator c) where
  b := fun _ _ => by simpa [couplingGenerator] using memL2At_const (P := P) (0 : Vec 1)
  σ := fun _ _ => by simpa [couplingGenerator] using memL2At_const (P := P) (0 : Mat 1 1)
  f := fun _ _ => by simpa [couplingGenerator] using memL2At_const (P := P) (0 : Vec 1)
  g := memL2At_const _

/-- `couplingGenerator c` satisfies (H.1) with the initial value `0`, `G = I_1`, `α = 1`,
`β₁ = β₂ = 1/2` and `L = 2`, for every filtration. -/
theorem couplingGenerator_assumptionH1 (hc : ∀ t, Measurable fun ω => c ω t)
    (habs : ∀ ω t, |c ω t| ≤ 1) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    AssumptionH1 P 𝓕 T 0 (couplingGenerator c) 1 1 (1 / 2) (1 / 2) 2 where
  measurable := couplingGenerator_isMeasurable hc T
  monotone := couplingGenerator_monotone hc habs P T
  lipschitz := couplingGenerator_lipschitz habs P T
  integrable := ⟨memL2At_const _, couplingGenerator_coeffIntegrability P 𝓕 T⟩

/-- The zero tuple solves (2.1) for `couplingGenerator c` with initial value `0`. -/
lemma zero_solvesScheme_coupling (P : Measure Ω) (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) :
    SolvesScheme P 1 N 0 (couplingGenerator c) W 0 where
  forward _ := ae_of_all _ fun ω => by simp [couplingGenerator]
  backward _ := ae_of_all _ fun ω => by simp [couplingGenerator]
  initial := ae_of_all _ fun _ => rfl
  terminal := ae_of_all _ fun _ => rfl

end Coupling

/-! ### A second solution with initial value `0`

On `π_N` (`T = 1`, `τ = τ_N`), with `κ = 2(1 + 2τ - τ²)/((1 - τ)(3 - 2τ))`, the deterministic
sequences `x_0 = 0`, `x_j = -τ + κ (j - 1) τ` and `y_0 = 1`,
`y_j = 1 + τ² (j - 1) - κ τ² (j - 1)(j - 2)/2` (`j ≥ 1`) satisfy `y_{j+1} - y_j = -τ x_j`,
`x_1 - x_0 = -τ y_0`, `x_{j+1} - x_j = (-τ + w_j √τ) y_j` for `j ≥ 1` with the weight
`w_j = √τ (κ + y_j)/y_j`, and `y_N = x_N`. For `N ≥ 64`, `y_j ≥ 1/2` and `0 ≤ w_j ≤ 1`. -/

section Design

/-- The constant `κ` of the second solution on `π_N`. -/
def designκ (N : ℕ) : ℝ :=
  2 * (1 + 2 * stepSize 1 N - stepSize 1 N ^ 2) / ((1 - stepSize 1 N) * (3 - 2 * stepSize 1 N))

/-- The forward component `x_j` of the second solution. -/
def designX (N j : ℕ) : ℝ :=
  if j = 0 then 0 else -stepSize 1 N + designκ N * ((j : ℝ) - 1) * stepSize 1 N

/-- The backward component `y_j` of the second solution. -/
def designY (N j : ℕ) : ℝ :=
  if j = 0 then 1 else 1 + stepSize 1 N ^ 2 * ((j : ℝ) - 1)
    - designκ N * stepSize 1 N ^ 2 * ((j : ℝ) - 1) * ((j : ℝ) - 2) / 2

/-- The weight `w_j = √τ (κ + y_j)/y_j`. -/
def designW (N j : ℕ) : ℝ := Real.sqrt (stepSize 1 N) * (designκ N + designY N j) / designY N j

variable {N : ℕ}

lemma stepSize_bounds (hN : 64 ≤ N) :
    0 < stepSize 1 N ∧ stepSize 1 N ≤ 1 / 64 ∧ (N : ℝ) * stepSize 1 N = 1 := by
  have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  refine ⟨div_pos one_pos hpos, ?_, ?_⟩
  · rw [stepSize, div_le_div_iff₀ hpos (by norm_num)]; linarith
  · rw [stepSize]; field_simp

lemma designκ_bounds (hN : 64 ≤ N) : 0 ≤ designκ N ∧ designκ N ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := stepSize_bounds hN
  set τ := stepSize 1 N
  have hd : 0 < (1 - τ) * (3 - 2 * τ) := mul_pos (by linarith) (by linarith)
  refine ⟨div_nonneg (by nlinarith) hd.le, ?_⟩
  rw [designκ, div_le_one hd]
  nlinarith

lemma designY_bounds (hN : 64 ≤ N) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    1 / 2 ≤ designY N j ∧ designY N j ≤ 2 := by
  obtain ⟨h0, h1, hNτ⟩ := stepSize_bounds hN
  obtain ⟨k0, k1⟩ := designκ_bounds hN
  set τ := stepSize 1 N
  set κ := designκ N
  have hj0 : j ≠ 0 := by omega
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  set a := τ * ((j : ℝ) - 1)
  set b := τ * ((j : ℝ) - 2)
  have ha0 : 0 ≤ a := mul_nonneg h0.le (by linarith)
  have ha1 : a ≤ 1 := by
    have : τ * (j : ℝ) ≤ τ * N := mul_le_mul_of_nonneg_left hjN' h0.le
    simp only [a]; nlinarith
  have hb1 : b ≤ 1 := by simp only [b]; nlinarith
  have hab : 0 ≤ a * b := by
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · have : j = 1 := by omega
      subst this; simp [a]
    · have : (2 : ℝ) ≤ j := by exact_mod_cast h2
      exact mul_nonneg ha0 (mul_nonneg h0.le (by linarith))
  have hab1 : a * b ≤ 1 := by
    rcases le_or_gt 0 b with hb | hb
    · nlinarith
    · nlinarith
  have hY : designY N j = 1 + τ * a - κ * (a * b) / 2 := by
    simp only [designY, if_neg hj0, a, b, τ, κ]; ring
  rw [hY]
  constructor
  · nlinarith [mul_nonneg h0.le ha0, mul_le_mul_of_nonneg_left hab1 k0]
  · nlinarith [mul_nonneg k0 hab]

lemma designW_bounds (hN : 64 ≤ N) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    0 ≤ designW N j ∧ designW N j ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := stepSize_bounds hN
  obtain ⟨k0, k1⟩ := designκ_bounds hN
  obtain ⟨y0, y1⟩ := designY_bounds hN hj hjN
  have hs : Real.sqrt (stepSize 1 N) ≤ 1 / 8 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hs0 := Real.sqrt_nonneg (stepSize 1 N)
  have hy : 0 < designY N j := by linarith
  refine ⟨div_nonneg (mul_nonneg hs0 (by linarith)) hy.le, ?_⟩
  rw [designW, div_le_one hy]
  nlinarith

lemma designY_succ (N j : ℕ) :
    designY N (j + 1) - designY N j = -(stepSize 1 N * designX N j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [designY, designX]
  · simp only [designY, designX, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      if_neg hj.ne']
    push_cast
    ring

lemma designX_one (N : ℕ) : designX N 1 - designX N 0 = -(stepSize 1 N) * designY N 0 := by
  simp [designX, designY]

lemma designX_succ (hN : 64 ≤ N) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    designX N (j + 1) - designX N j =
      (-(stepSize 1 N) + designW N j * Real.sqrt (stepSize 1 N)) * designY N j := by
  have hy : designY N j ≠ 0 := by linarith [(designY_bounds hN hj hjN).1]
  have hs := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
  have hj0 : j ≠ 0 := by omega
  rw [designW]
  simp only [designX, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, if_neg hj0]
  push_cast
  field_simp
  linear_combination (-(designκ N + designY N j)) * hs

lemma designY_last (hN : 64 ≤ N) : designY N N = designX N N := by
  obtain ⟨h0, h1, hNτ⟩ := stepSize_bounds hN
  have hN0 : N ≠ 0 := by omega
  have hd : (1 - stepSize 1 N) * (3 - 2 * stepSize 1 N) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  have key : designκ N * ((1 - stepSize 1 N) * (3 - 2 * stepSize 1 N)) =
      2 * (1 + 2 * stepSize 1 N - stepSize 1 N ^ 2) := div_mul_cancel₀ _ hd
  simp only [designY, designX, if_neg hN0]
  set τ := stepSize 1 N
  set κ := designκ N
  linear_combination (-1 / 2 : ℝ) * key
    + (τ - κ * (2 - 3 * τ) / 2 - κ * ((N : ℝ) * τ - 1) / 2 - κ) * hNτ

/-- The weights of the second solution on every grid, `0` for `N < 64` and off `1 ≤ j < N`. -/
def designWeight (N j : ℕ) : ℝ := if 64 ≤ N ∧ 1 ≤ j ∧ j < N then designW N j else 0

lemma abs_designWeight_le (N j : ℕ) : |designWeight N j| ≤ 1 := by
  unfold designWeight
  split_ifs with h
  · obtain ⟨a, b⟩ := designW_bounds h.1 h.2.1 h.2.2.le
    rw [abs_of_nonneg a]; exact b
  · simp

/-- The deterministic tuple `X_j = x_j`, `Y_j = y_j`, `Z = 0`, `M = 0`. -/
def designTuple (N : ℕ) : Tuple Ω 1 1 1 N where
  X i _ := designX N i • EuclideanSpace.single 0 1
  Y i _ := designY N i • EuclideanSpace.single 0 1
  Z _ _ := 0
  M _ _ := 0

lemma designTuple_inSN (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) :
    InSN P 𝓕 1 N W (designTuple N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) P 𝓕 1 N W
  exact ⟨fun _ => memL2At_const _, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

/-- For `N ≥ 64`, `designTuple N` solves (2.1) for `couplingGenerator c` with initial value `0`
and any driving process `W` with `c(t_0) ΔW_0 = 0` and `c(t_i) ΔW_i = w_i √τ_N` for
`1 ≤ i < N`. -/
lemma designTuple_solvesScheme (P : Measure Ω) (hN : 64 ≤ N) {W : Fin (N + 1) → Ω → Vec 1}
    (hcW : ∀ (i : Fin N) ω, c ω (gridTime 1 N i) * increment W i ω 0 =
      if (i : ℕ) = 0 then 0 else designW N i * Real.sqrt (stepSize 1 N)) :
    SolvesScheme P 1 N 0 (couplingGenerator c) W (designTuple N) where
  forward i := ae_of_all _ fun ω => by
    ext k; fin_cases k
    have h := hcW i ω
    simp only [increment_apply, PiLp.sub_apply] at h
    have hmv : ∀ (a : ℝ) (v : Vec 1), Mat.mulVec (a • Mat.identity 1) v 0 = a * v 0 := by
      intro a v; simp [Mat.mulVec_apply, Mat.identity]
    simp only [increment_apply, couplingGenerator, Tuple.Θ, designTuple, Triple.y_mk,
      Triple.z_mk, neg_zero, zero_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one, Fin.zero_eta,
      Fin.isValue, hmv]
    rw [Fin.val_succ, Fin.val_castSucc]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi] at h ⊢
      simp only [if_true] at h
      have := designX_one N
      linear_combination this - (designY N 0) * h
    · rw [if_neg hi.ne'] at h
      have := designX_succ hN hi (by omega : (i : ℕ) ≤ N)
      linear_combination this - (designY N i) * h
  backward i := ae_of_all _ fun ω => by
    ext k; fin_cases k
    have := designY_succ N i
    simp only [increment_apply, couplingGenerator, Tuple.Θ, designTuple, Triple.x_mk,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      PiLp.single_apply, if_true, mul_one, Fin.zero_eta, Fin.isValue, Mat.mulVec_apply,
      PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_self]
    rw [Fin.val_succ, Fin.val_castSucc]
    linear_combination this
  initial := ae_of_all _ fun ω => by
    simp [designTuple, designX]
  terminal := ae_of_all _ fun ω => by
    simp [couplingGenerator, designTuple, designY_last hN]

lemma designX_last_pos (hN : 64 ≤ N) : 0 < designX N N := by
  rw [← designY_last hN]
  linarith [(designY_bounds hN (by omega) le_rfl).1]

end Design

end MVFBSDE
