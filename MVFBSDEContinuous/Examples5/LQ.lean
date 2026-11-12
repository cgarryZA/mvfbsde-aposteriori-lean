/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.Basic
import MVFBSDEContinuous.Equation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The linear MV-FBSDE (5.1) of Section 5.1

The one-dimensional linear McKean–Vlasov FBSDE (5.1) of the paper (arXiv v3, lines 3264–3283),
`dX_t = -(1/c_α) Y_t dt + σ dW_t`, `X_0 = x_0`,
`dY_t = -(c_x X_t + (h̄/c_α) 𝔼[Y_t]) dt + Z_t dW_t`, `Y_T = c_g X_T`,
and the explicit functions of lines 3308–3338 that describe its solution.

* `lqGenerator Ω c_α σ c_x h̄ c_g` is its generator in the form of (1.1): `b = -(1/c_α) y`,
  `σ` constant, `f(x, y, z, μ) = c_x x + (h̄/c_α) ∫ y' dμ(x', y', z')`, `g(x, ν) = c_g x`;
  `lqInit x₀` is the initial value.
* `lqEta`, `lqXi` are the functions `η`, `ξ` of the affine decoupling field (5.2), and
  `lqEtaBar` is the function `η̄` of the mean of `Y` (lines 3323–3334).
* `lqGenerator_assumptionH1`: the generator satisfies (H.1) with `G = 1`, `α = c_g`, `β₁ = 0`,
  `β₂ = c_x - h̄²/(4 c_α)` when `c_g > 0` and `-c_x + h̄²/(4 c_α) < 0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

/-- The generator of the linear MV-FBSDE (5.1) with the constants `c_α, σ, c_x, h̄, c_g`:
`b(x, y, z, μ) = -(1/c_α) y`, `σ(x, y, z, μ) = σ`,
`f(x, y, z, μ) = c_x x + (h̄/c_α) ∫ y' dμ(x', y', z')` and `g(x, ν) = c_g x`, in dimension one;
the law `μ` of `(X_t, Y_t, Z_t)` enters only through `𝔼[Y_t]`. -/
def lqGenerator (Ω : Type*) (cα s cx h cg : ℝ) : Generator Ω 1 1 1 where
  b _ _ θ _ := -((1 / cα) • θ.y)
  σ _ _ _ _ := oneMat s
  f _ _ θ μ := cx • θ.x + (h / cα) • ∫ θ', θ'.y ∂μ
  g _ x _ := cg • x

/-- The initial value `X_0 = x_0` of (5.1), a constant. -/
def lqInit {Ω : Type*} (x0 : ℝ) : Ω → Vec 1 := fun _ => oneVec x0

/-- The function `η` of the affine decoupling field (5.2) (lines 3315–3317):
`η_t = -c_α √(c_x/c_α) (c_α √(c_x/c_α) - c_g - (c_α √(c_x/c_α) + c_g) e^{2√(c_x/c_α)(T-t)})
/ (c_α √(c_x/c_α) - c_g + (c_α √(c_x/c_α) + c_g) e^{2√(c_x/c_α)(T-t)})`. -/
def lqEta (cα cx cg T t : ℝ) : ℝ :=
  -cα * √(cx / cα) *
    ((cα * √(cx / cα) - cg - (cα * √(cx / cα) + cg) * Real.exp (2 * √(cx / cα) * (T - t)))
      / (cα * √(cx / cα) - cg + (cα * √(cx / cα) + cg) * Real.exp (2 * √(cx / cα) * (T - t))))

/-- The function `ξ` of the affine decoupling field (5.2) (line 3318), given the mean
`m(s) = 𝔼[Y_s]`: `ξ_t = (h̄/c_α) ∫_t^T m(s) e^{-(1/c_α) ∫_t^s η_u du} ds`. -/
def lqXi (cα cx h cg T : ℝ) (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  h / cα * ∫ s in t..T, m s * Real.exp (-(1 / cα) * ∫ u in t..s, lqEta cα cx cg T u)

/-- The function `η̄` of the mean of `Y` (lines 3326–3334), with `B = 1/c_α`, `C = c_x`,
`D = -h̄/(2c_α)` and `δ^± = -D ± √(D² + BC)`:
`η̄_t = (-C (e^{(δ⁺-δ⁻)(T-t)} - 1) - c_g (δ⁺ e^{(δ⁺-δ⁻)(T-t)} - δ⁻))
/ ((δ⁻ e^{(δ⁺-δ⁻)(T-t)} - δ⁺) - c_g B (e^{(δ⁺-δ⁻)(T-t)} - 1))`. -/
def lqEtaBar (cα cx h cg T t : ℝ) : ℝ :=
  let B := 1 / cα
  let C := cx
  let D := -h / (2 * cα)
  let δp := -D + √(D ^ 2 + B * C)
  let δm := -D - √(D ^ 2 + B * C)
  let E := Real.exp ((δp - δm) * (T - t))
  (-C * (E - 1) - cg * (δp * E - δm)) / ((δm * E - δp) - cg * B * (E - 1))

/-! ### Assumptions (H.1) and (H.2) for (5.1) -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The coefficients of (5.1) do not depend on time, so (H.2) holds with the modulus `0`. -/
theorem lqGenerator_timeRegularity (P : Measure Ω) (T cα s cx h cg : ℝ) :
    TimeRegularity P T (lqGenerator Ω cα s cx h cg) fun _ => 0 :=
  timeRegularity_of_const T _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)

lemma lqGenerator_isMeasurable (T cα s cx h cg : ℝ) :
    (lqGenerator Ω cα s cx h cg).IsMeasurable (m0 := m0) T where
  b _ _ _ _ := by
    change Measurable fun p : Ω × Triple 1 1 1 => -((1 / cα) • p.2.y)
    exact ((Triple.continuous_y.const_smul (1 / cα)).neg.measurable).comp measurable_snd
  σ _ _ _ _ := measurable_const
  f _ _ μ _ := by
    change Measurable fun p : Ω × Triple 1 1 1 => cx • p.2.x + (h / cα) • ∫ θ', θ'.y ∂μ
    exact (((Triple.continuous_x.const_smul cx).add continuous_const).measurable).comp
      measurable_snd
  g _ _ := by
    change Measurable fun p : Ω × Vec 1 => cg • p.2
    exact ((continuous_id.const_smul cg).measurable).comp measurable_snd

/-- The constants `G = 1`, `α = c_g`, `β₁ = 0`, `β₂ = c_x - h̄²/(4c_α)` satisfy the conditions
of (H.1)(1) when `c_g > 0` and `-c_x + h̄²/(4c_α) < 0`. -/
lemma lq_monotonicityConstants {cα cx h cg : ℝ} (hcg : 0 < cg)
    (hcond : -cx + h ^ 2 / (4 * cα) < 0) :
    MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) cg 0 (cx - h ^ 2 / (4 * cα)) where
  rank := by simp
  alpha_nonneg := hcg.le
  beta₁_nonneg := le_rfl
  beta₂_nonneg := by linarith
  alpha_add_beta₁_pos := by linarith
  beta₁_add_beta₂_pos := by linarith
  beta₁_pos_of_lt h := absurd h (lt_irrefl 1)
  alpha_pos_of_gt h := absurd h (lt_irrefl 1)
  beta₂_pos_of_gt h := absurd h (lt_irrefl 1)

/-- With `G = 1`, `α = c_g`, `β₁ = 0`, the conditions of (H.1)(1) on the constants force
`c_g > 0`. -/
lemma pos_of_lq_monotonicityConstants {cg β₂ : ℝ}
    (h : MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) cg 0 β₂) : 0 < cg := by
  simpa using h.alpha_add_beta₁_pos

section Monotone

variable {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma integral_y_law {X : Ω → Vec 1} {Y : Ω → Vec 1} {Z : Ω → Mat 1 1}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    ∫ θ, θ.y ∂(law P fun ω => Triple.mk (X ω) (Y ω) (Z ω)) = ∫ ω, Y ω ∂P := by
  have hm : AEMeasurable (fun ω => Triple.mk (X ω) (Y ω) (Z ω)) P :=
    Triple.continuous_mk.measurable.comp_aemeasurable
      (hX.1.aemeasurable.prodMk (hY.1.aemeasurable.prodMk hZ.1.aemeasurable))
  rw [integral_law hm Triple.continuous_y]
  simp

/-- The Young-type inequality behind (H.1)(1) for (5.1):
`-(1/c_α) a - c_x b - (h̄/c_α) ⟨u, v⟩ ≤ -(c_x - h̄²/(4c_α)) b` when `|u|² ≤ a`, `|v|² ≤ b`. -/
lemma lq_young {cα cx h a b : ℝ} (hcα : 0 < cα) (u v : Vec 1) (ha : ‖u‖ ^ 2 ≤ a)
    (hb : ‖v‖ ^ 2 ≤ b) :
    -(1 / cα) * a - cx * b - h / cα * ⟪u, v⟫_ℝ ≤ -(cx - h ^ 2 / (4 * cα)) * b := by
  have hi : -⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := by
    have := abs_real_inner_le_norm u v
    linarith [neg_abs_le ⟪u, v⟫_ℝ]
  have key : |h| * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + h ^ 2 / 4 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - |h| / 2 * ‖v‖), sq_abs h]
  have hh : -(h * ⟪u, v⟫_ℝ) ≤ |h| * (‖u‖ * ‖v‖) := by
    rcases le_total 0 h with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_nonpos h0]
      have := abs_real_inner_le_norm u v
      nlinarith [le_abs_self ⟪u, v⟫_ℝ]
  have e : -(1 / cα) * a - cx * b - h / cα * ⟪u, v⟫_ℝ
      = (1 / cα) * (-(h * ⟪u, v⟫_ℝ) - a) - cx * b := by
    field_simp; ring
  rw [e]
  have hc : 0 < 1 / cα := by positivity
  have : (1 / cα) * (-(h * ⟪u, v⟫_ℝ) - a) ≤ (1 / cα) * (h ^ 2 / 4 * b) := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith [sq_nonneg h]
  have e2 : -(cx - h ^ 2 / (4 * cα)) * b = (1 / cα) * (h ^ 2 / 4 * b) - cx * b := by
    field_simp; ring
  linarith

lemma lqGenerator_monotone {T cα s cx h cg : ℝ} (hcα : 0 < cα) (hcg : 0 < cg)
    (hcond : -cx + h ^ 2 / (4 * cα) < 0) :
    MonotonicityH1 P T (lqGenerator Ω cα s cx h cg) 1 cg 0 (cx - h ^ 2 / (4 * cα)) where
  constants := lq_monotonicityConstants hcg hcond
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [lqGenerator, Triple.x_mk, Triple.y_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one, sub_self, inner_zero_left, integral_zero,
      add_zero, zero_mul, neg_zero, zero_sub]
    rw [integral_y_law hX₁ hY₁ hZ₁, integral_y_law hX₂ hY₂ hZ₂]
    set u := ∫ ω, Y₁ ω ∂P - ∫ ω, Y₂ ω ∂P
    set v := ∫ ω, X₁ ω - X₂ ω ∂P
    have hδY := hY₁.sub hY₂
    have hδX := hX₁.sub hX₂
    have hu : u = ∫ ω, Y₁ ω - Y₂ ω ∂P :=
      (integral_sub (hY₁.integrable (by norm_num)) (hY₂.integrable (by norm_num))).symm
    have hYterm : ∀ ω, ⟪-((1 / cα) • Y₁ ω) - -((1 / cα) • Y₂ ω), Y₁ ω - Y₂ ω⟫_ℝ
        = -(1 / cα) * ‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      have e : -((1 / cα) • Y₁ ω) - -((1 / cα) • Y₂ ω) = (-(1 / cα)) • (Y₁ ω - Y₂ ω) := by
        rw [neg_smul, smul_sub]; abel
      rw [e, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
    have hXterm : ∀ ω, ⟪-(cx • X₁ ω + (h / cα) • ∫ ω, Y₁ ω ∂P)
        + (cx • X₂ ω + (h / cα) • ∫ ω, Y₂ ω ∂P), X₁ ω - X₂ ω⟫_ℝ
        = -cx * ‖X₁ ω - X₂ ω‖ ^ 2 - h / cα * ⟪u, X₁ ω - X₂ ω⟫_ℝ := fun ω => by
      have : -(cx • X₁ ω + (h / cα) • ∫ ω, Y₁ ω ∂P) + (cx • X₂ ω + (h / cα) • ∫ ω, Y₂ ω ∂P)
          = (-cx) • (X₁ ω - X₂ ω) + (-(h / cα)) • u := by
        simp only [u, smul_sub, neg_smul]; abel
      rw [this, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      ring
    simp only [hYterm, hXterm]
    have hiX : Integrable (fun ω => ‖X₁ ω - X₂ ω‖ ^ 2) P := hδX.integrable_norm_pow (by norm_num)
    have hiY : Integrable (fun ω => ‖Y₁ ω - Y₂ ω‖ ^ 2) P := hδY.integrable_norm_pow (by norm_num)
    have hiI : Integrable (fun ω => ⟪u, X₁ ω - X₂ ω⟫_ℝ) P :=
      (hδX.integrable (by norm_num)).const_inner u
    rw [integral_const_mul, integral_sub (hiX.const_mul _) (hiI.const_mul _), integral_const_mul,
      integral_const_mul,
      integral_inner (show Integrable (fun ω => X₁ ω - X₂ ω) P from hδX.integrable (by norm_num)) u]
    have ha : ‖u‖ ^ 2 ≤ ∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P := by
      rw [hu]; exact norm_integral_sq_le hδY
    have hb : ‖v‖ ^ 2 ≤ ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P := norm_integral_sq_le hδX
    have := lq_young (h := h) (cx := cx) hcα u v ha hb
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [lqGenerator, toEuclideanLin_one_apply, ← smul_sub, inner_smul_left,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real, integral_const_mul, le_refl]

end Monotone

/-- The Lipschitz constant used for (5.1): `1/c_α + c_x + h̄/c_α + |c_g|`. -/
def lqLipschitz (cα cx h cg : ℝ) : ℝ := 1 / cα + cx + h / cα + |cg|

lemma lqGenerator_lipschitz (P : Measure Ω) {T cα s cx h cg : ℝ} (hcα : 0 < cα) (hcx : 0 < cx)
    (hh : 0 < h) : LipschitzH1 P T (lqGenerator Ω cα s cx h cg) (lqLipschitz cα cx h cg) where
  nonneg := by unfold lqLipschitz; positivity
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    have hc1 : 0 < 1 / cα := by positivity
    have hc2 : 0 < h / cα := by positivity
    have hL1 : 1 / cα ≤ lqLipschitz cα cx h cg := by
      unfold lqLipschitz; have := abs_nonneg cg; linarith
    have hL2 : cx + h / cα ≤ lqLipschitz cα cx h cg := by
      unfold lqLipschitz; have := abs_nonneg cg; linarith
    have hL3 : |cg| ≤ lqLipschitz cα cx h cg := by
      unfold lqLipschitz; linarith
    have hL0 : 0 ≤ lqLipschitz cα cx h cg := by linarith [abs_nonneg cg]
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ h₁ μ₂ h₂ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have hy := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [lqGenerator, neg_sub_neg, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc1, Triple.y_sub, norm_sub_rev θ₂.y] at *
      have : 1 / cα * ‖θ₁.y - θ₂.y‖ ≤ 1 / cα * ‖θ₁ - θ₂‖ := by gcongr
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW μ₁ μ₂
      simp only [lqGenerator, sub_self, norm_zero]
      positivity
    · have hx := Triple.norm_x_le (θ₁ - θ₂)
      have hw := hW μ₁ μ₂
      have hm := norm_integral_sub_le_wasserstein2 h₁ h₂ Triple.yL Triple.norm_y_le
      simp only [Triple.yL_apply] at hm
      simp only [lqGenerator]
      have e : cx • θ₁.x + (h / cα) • ∫ θ', θ'.y ∂μ₁ - (cx • θ₂.x + (h / cα) • ∫ θ', θ'.y ∂μ₂)
          = cx • (θ₁ - θ₂).x + (h / cα) • (∫ θ', θ'.y ∂μ₁ - ∫ θ', θ'.y ∂μ₂) := by
        rw [Triple.x_sub, smul_sub, smul_sub]; abel
      rw [e]
      calc ‖cx • (θ₁ - θ₂).x + (h / cα) • (∫ θ', θ'.y ∂μ₁ - ∫ θ', θ'.y ∂μ₂)‖
          ≤ cx * ‖θ₁ - θ₂‖ + h / cα * (wasserstein2 μ₁ μ₂).toReal := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hcx,
              abs_of_pos hc2]
            gcongr
        _ ≤ (cx + h / cα) * (‖θ₁ - θ₂‖ + (wasserstein2 μ₁ μ₂).toReal) := by
            nlinarith [norm_nonneg (θ₁ - θ₂)]
        _ ≤ _ := by gcongr
    · have hw := hW ν₁ ν₂
      simp only [lqGenerator, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have : |cg| * ‖x₁ - x₂‖ ≤ lqLipschitz cα cx h cg * ‖x₁ - x₂‖ := by gcongr
      nlinarith [norm_nonneg (x₁ - x₂)]

lemma memL2At_const' {E : Type*} [NormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (c : E) : MemL2At P m fun _ : Ω => c :=
  ⟨stronglyMeasurable_const, memLp_const c⟩

lemma lqGenerator_integrable (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0)
    (T x0 cα s cx h cg : ℝ) : IntegrabilityH1 P 𝓕 T (lqInit x0) (lqGenerator Ω cα s cx h cg) where
  init := memL2At_const' _
  coeff :=
    { b := fun _ _ => by simpa [lqGenerator] using (memL2At_zero (P := P) (m := 𝓕 _))
      σ := fun _ _ => memL2At_const' _
      f := fun _ _ => by
        simpa [lqGenerator, integral_dirac] using (memL2At_zero (P := P) (m := 𝓕 _))
      g := by simpa [lqGenerator] using (memL2At_zero (P := P) (m := 𝓕 _)) }

/-- The generator of (5.1) satisfies (H.1) with `G = 1`, `α = c_g`, `β₁ = 0`,
`β₂ = c_x - h̄²/(4c_α)` and `L = 1/c_α + c_x + h̄/c_α + |c_g|`, on every filtered probability
space, when `c_α, c_x, h̄ > 0`, `c_g > 0` and `-c_x + h̄²/(4c_α) < 0`. -/
theorem lqGenerator_assumptionH1 (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0)
    {T x0 cα s cx h cg : ℝ} (hcα : 0 < cα) (hcx : 0 < cx) (hh : 0 < h) (hcg : 0 < cg)
    (hcond : -cx + h ^ 2 / (4 * cα) < 0) :
    AssumptionH1 P 𝓕 T (lqInit x0) (lqGenerator Ω cα s cx h cg) 1 cg 0
      (cx - h ^ 2 / (4 * cα)) (lqLipschitz cα cx h cg) where
  measurable := lqGenerator_isMeasurable T cα s cx h cg
  monotone := lqGenerator_monotone hcα hcg hcond
  lipschitz := lqGenerator_lipschitz P hcα hcx hh
  integrable := lqGenerator_integrable P 𝓕 T x0 cα s cx h cg

end MVFBSDE
