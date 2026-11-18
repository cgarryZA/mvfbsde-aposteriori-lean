/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Original
import MVFBSDEContinuous.Acceptance.PrintedRefutationsLiteral
import MVFBSDEContinuous.Acceptance.PrintedGapsGeneral
import MVFBSDEContinuous.Bridges.LiteralBrownian
import MVFBSDEContinuous.Examples.BrownianTerminal

/-!
# The existence claims of Section 2 on `[0, T]` under the standing assumptions

Lemma 2.3, Proposition 2.4 and Theorem 2.5 read with the solution space of Definition 2.1 on
`[0, T]` (`PaperSpec.linear_existence_literal`, `PaperSpec.moc_bwd_imp_literal_adapted`,
`PaperSpec.wp_bwd_imp_literal_adapted`), with adapted coefficients.

* `sqGenerator S`: in dimension one, `b = -y`, `σ = I - z`, `f = 0` and the terminal function
  `g(ω, x, ν) = (B_1 - B_0)²(ω)`. It is adapted, measurable jointly in all its arguments and
  satisfies (H.1) with the initial value `0`.
* `BrownianSetting.not_literal_solvesScheme`: on every grid `π_N` (`T = 1`), for every driver on
  `[0, 1]` whose grid values are the Brownian ones, no member of the solution space on `[0, 1]`
  solves (2.1) for `sqGenerator S`. On the last cell `[a, 1]` the scheme and the terminal
  condition give `M_1 - M_a = (B_1 - B_0)² - Y_a - Z_a (B_1 - B_a)`; the martingale property of `M`
  on `[a, 1)` makes `(B_t - B_a)² - z (B_t - B_a) = t - a` almost surely for an `𝔽_a`-measurable
  `z`, which a Gaussian increment does not satisfy (`BrownianSetting.not_ae_quadratic`).
* `wp_bwd_imp_literal_adapted_admissible`: Theorem 2.5 on `[0, T]` with adapted coefficients is
  false.
* `linear_existence_literal_admissible`: Lemma 2.3 on `[0, T]` is false, by
  `moc_bwd_imp_literal_hypothesis_zero`.
* `moc_bwd_imp_literal_adapted_iff`: Proposition 2.4 on `[0, T]` with adapted coefficients is
  equivalent to its restriction to the generators outside the class
  `LiteralGeneral.IsAffinePerturbation`, for which it holds with a void hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace MVFBSDE

namespace BrownianSetting

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

lemma measurable_B_sub_filtration {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
    Measurable[S.filtration u] fun ω => S.B t ω - S.B s ω :=
  (((S.isBrownianFiltration 0).measurable t).mono (S.filtration.mono htu) le_rfl).sub
    (((S.isBrownianFiltration 0).measurable s).mono (S.filtration.mono (hst.trans htu)) le_rfl)

/-- The square of a Brownian increment is square-integrable. -/
lemma memLp_sq_B_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    MemLp (fun ω => (S.B t ω - S.B s ω) ^ 2) 2 P := by
  set Δ : Ω → ℝ := fun ω => S.B t ω - S.B s ω
  have hΔm : Measurable Δ := (S.measurable_B t).sub (S.measurable_B s)
  have hΔ4 : MemLp Δ ((4 : ℕ) : ℝ≥0∞) P := by
    rcases hst.lt_or_eq with hlt | heq
    · exact (memLp_map_measure_iff (μ := P) (p := ((4 : ℕ) : ℝ≥0∞)) (g := id)
        aestronglyMeasurable_id hΔm.aemeasurable).1
        (by rw [S.map_increment hs hlt]; exact memLp_id_gaussianReal' _ (by simp))
    · have : Δ = 0 := by funext ω; simp [Δ, heq]
      rw [this]; exact MemLp.zero'
  rw [memLp_two_iff_integrable_sq (hΔm.pow_const 2).aestronglyMeasurable]
  refine hΔ4.integrable_norm_pow'.congr (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]

/-- The random variable `(B_1 - B_0)²`. -/
def sqIncrement (ω : Ω) : ℝ := (S.B 1 ω - S.B 0 ω) ^ 2

lemma measurable_sqIncrement : Measurable[S.filtration 1] S.sqIncrement :=
  (S.measurable_B_sub_filtration zero_le_one le_rfl).pow_const 2

lemma memL2At_sqIncrement :
    MemL2At P (S.filtration 1) fun ω => S.sqIncrement ω • (EuclideanSpace.single 0 1 : Vec 1) := by
  let L : ℝ →L[ℝ] Vec 1 :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  refine ⟨(S.measurable_sqIncrement.smul_const _).stronglyMeasurable, ?_⟩
  have := L.comp_memLp' (S.memLp_sq_B_sub le_rfl zero_le_one)
  convert this using 1
  funext ω
  simp [L, sqIncrement]

end BrownianSetting

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The generator in dimension one with `b = -y`, `σ = I - z`, `f = 0` and the terminal function
`g(ω, x, ν) = (B_1 - B_0)²(ω)` for the Brownian motion `B` of the setting `S`. -/
def sqGenerator (S : BrownianSetting P 1) : Generator Ω 1 1 1 where
  b _ _ θ _ := -θ.y
  σ _ _ θ _ := Mat.identity 1 - θ.z
  f _ _ _ _ := 0
  g ω _ _ := S.sqIncrement ω • EuclideanSpace.single 0 1

variable (S : BrownianSetting P 1)

lemma sqGenerator_isMeasurable :
    (sqGenerator S).IsMeasurable (m0 := ‹MeasurableSpace Ω›) 1 where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ _ _ _ _ := measurable_const.sub (Triple.continuous_z.measurable.comp measurable_snd)
  f _ _ _ _ := measurable_const
  g _ _ := ((S.measurable_sqIncrement.mono (S.filtration.le 1) le_rfl).smul_const _).comp
    measurable_fst

/-- The coefficients of `sqGenerator S` are adapted to `S.filtration`. -/
theorem sqGenerator_isAdapted : (sqGenerator S).IsAdapted S.filtration 1 where
  b t _ _ _ := (Triple.continuous_y.measurable.comp (@measurable_snd _ _ (S.filtration t) _)).neg
  σ t _ _ _ := measurable_const.sub
    (Triple.continuous_z.measurable.comp (@measurable_snd _ _ (S.filtration t) _))
  f _ _ _ _ := measurable_const
  g _ _ := (S.measurable_sqIncrement.smul_const _).comp (@measurable_fst _ _ (S.filtration 1) _)

/-- The coefficients of `sqGenerator S` are measurable jointly in `(ω, t, θ, μ)`, and its terminal
function jointly in `(ω, x, ν)`. -/
theorem sqGenerator_jointlyMeasurable :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (sqGenerator S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (sqGenerator S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        (sqGenerator S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => (sqGenerator S).g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ⟨(Triple.continuous_y.measurable.comp hθ).neg,
    measurable_const.sub (Triple.continuous_z.measurable.comp hθ), measurable_const,
    ((S.measurable_sqIncrement.mono (S.filtration.le 1) le_rfl).smul_const _).comp
      measurable_fst⟩

lemma sqGenerator_monotone : MonotonicityH1 P 1 (sqGenerator S) 1 0 1 0 where
  constants := monotonicityConstants_terminal
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [sqGenerator, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one]
    have hY : ∀ ω, ⟪-Y₁ ω - -Y₂ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hZ : ∀ ω, ⟪(Mat.identity 1 - Z₁ ω) - (Mat.identity 1 - Z₂ ω), Z₁ ω - Z₂ ω⟫_ℝ =
        -‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      rw [sub_sub_sub_cancel_left, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hY, hZ, integral_neg, neg_zero, zero_add, inner_zero_left, integral_zero]
    linarith
  terminal X₁ X₂ _ _ := by simp [sqGenerator]

lemma sqGenerator_lipschitz : LipschitzH1 P 1 (sqGenerator S) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [sqGenerator, neg_sub_neg, norm_sub_rev (θ₂.y), Triple.y_sub] at *
      linarith
    · have := Triple.norm_z_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [sqGenerator, sub_sub_sub_cancel_left, norm_sub_rev (θ₂.z),
        Triple.z_sub] at *
      linarith
    · have := hW μ₁ μ₂
      simp only [sqGenerator, sub_self, norm_zero]
      positivity
    · have := hW ν₁ ν₂
      simp only [sqGenerator, sub_self, norm_zero]
      positivity

lemma sqGenerator_integrable : IntegrabilityH1 P S.filtration 1 0 (sqGenerator S) where
  init := memL2At_zero
  coeff :=
    { b := fun _ _ => by
        simpa [sqGenerator] using (memL2At_zero (P := P) (m := S.filtration _))
      σ := fun _ _ => by
        simpa [sqGenerator] using
          (memL2At_const (P := P) (m := S.filtration _) (Mat.identity 1))
      f := fun _ _ => memL2At_zero
      g := S.memL2At_sqIncrement }

/-- `sqGenerator S` satisfies (H.1) with `G = I_1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1` and the
initial value `ξ₀ = 0`. -/
theorem sqGenerator_assumptionH1 :
    AssumptionH1 P S.filtration 1 0 (sqGenerator S) 1 0 1 0 1 where
  measurable := sqGenerator_isMeasurable S
  monotone := sqGenerator_monotone S
  lipschitz := sqGenerator_lipschitz S
  integrable := sqGenerator_integrable S

namespace BrownianSetting

/-- On the grid `π_N` with `T = 1`, for every driver `W` on `[0, 1]` whose grid values are those
of the Brownian motion and every initial value, no member of the solution space of Definition 2.1
on `[0, 1]` solves (2.1) for `sqGenerator S`: the orthogonal martingale would have to carry the
part of `(B_1 - B_0)²` that is not affine in the last increment `B_1 - B_{t_{N-1}}`. -/
theorem not_literal_solvesScheme {N : ℕ} (hN : 1 ≤ N) {W : ℝ → Ω → Vec 1}
    (hW : Bridges.gridValues 1 N W = S.gridW 1 N) (ξ₀ : Ω → Vec 1)
    {X : ℝ → Ω → Vec 1} {Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1} {M : ℝ → Ω → Vec 1}
    (h : Bridges.LiteralInSN P S.filtration 1 N W X Y Z M) :
    ¬ SolvesScheme P 1 N ξ₀ (sqGenerator S) (Bridges.gridValues 1 N W)
      (Bridges.literalTuple 1 N X Y Z M) := by
  intro hs
  rw [hW] at hs
  set i : Fin N := ⟨N - 1, by omega⟩
  set t₁ := gridTime 1 N (N - 1)
  set t₂ := gridTime 1 N N
  have hτ : t₂ - t₁ = stepSize 1 N := by
    simp only [t₁, t₂, gridTime, Nat.cast_sub hN]; ring
  have hτ0 : 0 < stepSize 1 N := div_pos one_pos (by exact_mod_cast hN)
  have h0 : 0 ≤ t₁ := gridTime_one_nonneg N _
  have h12 : t₁ < t₂ := by linarith
  have h2 : t₂ = 1 := Bridges.gridTime_self hN
  have hsucc : gridTime 1 N ((i.succ : Fin (N + 1)) : ℕ) = t₂ := by
    simp only [t₂, i, Fin.val_succ]; congr 2; omega
  have hcast : gridTime 1 N ((i.castSucc : Fin (N + 1)) : ℕ) = t₁ := rfl
  have hlast : gridTime 1 N ((Fin.last N : Fin (N + 1)) : ℕ) = t₂ := rfl
  have hi : gridTime 1 N (i : ℕ) = t₁ := rfl
  set y₁ : Ω → ℝ := fun ω => Y t₁ ω 0
  set z : Ω → ℝ := fun ω => Z t₁ ω (0, 0)
  -- the last backward step and the terminal condition give the increment of `M`
  have hR : ∀ᵐ ω ∂P, M t₂ ω 0 - M t₁ ω 0 =
      ((S.B t₁ ω - S.B 0 ω) ^ 2 - y₁ ω) + (S.B t₂ ω - S.B t₁ ω) ^ 2
        - (z ω - 2 * (S.B t₁ ω - S.B 0 ω)) * (S.B t₂ ω - S.B t₁ ω) := by
    filter_upwards [hs.backward i, hs.terminal] with ω h2' h3
    have e2 := congrArg (fun v : Vec 1 => v 0) h2'
    have e3 := congrArg (fun v : Vec 1 => v 0) h3
    have hz : WithLp.ofLp (0 : Vec 1) 0 = 0 := rfl
    simp only [hz, increment_apply, Bridges.literalTuple, Bridges.gridValues, hsucc, hcast, hlast,
      hi, gridW, sqGenerator, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, Mat.mulVec_apply, Fin.sum_univ_one, mul_zero, neg_zero, zero_add,
      W_apply, PiLp.single_apply, if_true, mul_one, sqIncrement] at e2 e3
    rw [← h2] at e3
    simp only [BrownianSetting.B, y₁, z] at e3 ⊢
    linear_combination e3 - e2
  have hmem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hY := h.Y_L2 t₁ hmem
  have hZ := h.Z_L2 t₁ hmem
  have hM₁ := h.M_L2 t₁ hmem
  let e : Vec 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  set A : Ω → ℝ := fun ω => S.B t₁ ω - S.B 0 ω
  have hAm : StronglyMeasurable[S.filtration t₁] A :=
    (S.measurable_B_sub_filtration h0 le_rfl).stronglyMeasurable
  have hA2 : MemLp A 2 P := S.memLp_B_sub 0 t₁
  set c : Ω → ℝ := fun ω => (S.B t₁ ω - S.B 0 ω) ^ 2 - y₁ ω
  have hym := coord_stronglyMeasurable hY.1 0
  have hcm : StronglyMeasurable[S.filtration t₁] c := (hAm.pow 2).sub hym
  have hy2 := e.comp_memLp' hY.2
  have hc2 : MemLp c 2 P := (S.memLp_sq_B_sub le_rfl h0).sub hy2
  set z' : Ω → ℝ := fun ω => z ω - 2 * (S.B t₁ ω - S.B 0 ω)
  have hzm : StronglyMeasurable[S.filtration t₁] z' :=
    (coord_stronglyMeasurable' hZ.1 (0, 0)).sub (hAm.const_mul 2)
  have hz2 : MemLp z' 2 P :=
    ((EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) : Mat 1 1 →L[ℝ] ℝ).comp_memLp'
      hZ.2).sub (hA2.const_mul 2)
  have hip : gridTime 1 N ((i : ℕ) + 1) = t₂ := by
    simp only [t₂, i]; congr 2; omega
  -- the literal martingale property on the last cell
  have hcell : ∀ t, t₁ ≤ t → t < t₂ → ∀ᵐ ω ∂P,
      c ω + (S.B t ω - S.B t₁ ω) ^ 2 + (t₂ - t) - z' ω * (S.B t ω - S.B t₁ ω) = 0 := by
    intro t ht1 ht2
    have ht0 : 0 ≤ t := h0.trans ht1
    have hM := h.martingale.condExp t t₂ ht0 ht2.le h2.le
    have hstep : M t = M t₁ := h.step_M i t ⟨ht1, by rw [hip]; exact ht2⟩
    have hint : Integrable (M t₂) P := h.martingale.integrable t₂ ⟨by linarith, h2.le⟩
    have hcoord := e.comp_condExp_comm (m := S.filtration t) hint
    have hm2 : P[fun ω => M t₂ ω 0 | S.filtration t] =ᵐ[P] fun ω => M t₁ ω 0 := by
      filter_upwards [hcoord, hM] with ω h1 h2'
      have h1' : P[fun ω => M t₂ ω 0 | S.filtration t] ω = P[M t₂ | S.filtration t] ω 0 := by
        simpa [Function.comp_def, e] using h1.symm
      rw [h1', h2', hstep]
    have hm1 : StronglyMeasurable[S.filtration t] fun ω => M t₁ ω 0 :=
      (coord_stronglyMeasurable hM₁.1 0).mono (S.filtration.mono ht1)
    have hm1i : Integrable (fun ω => M t₁ ω 0) P := (e.comp_memLp' hM₁.2).integrable one_le_two
    have hm2i : Integrable (fun ω => M t₂ ω 0) P := e.integrable_comp hint
    have hdiff : P[fun ω => M t₂ ω 0 - M t₁ ω 0 | S.filtration t] =ᵐ[P] fun _ => 0 := by
      have hsub := condExp_sub hm2i hm1i (S.filtration t)
      filter_upwards [hsub, hm2] with ω h1 h2'
      change P[(fun ω => M t₂ ω 0) - fun ω => M t₁ ω 0 | S.filtration t] ω = 0
      rw [h1, Pi.sub_apply, h2', condExp_of_stronglyMeasurable (S.filtration.le t) hm1 hm1i,
        sub_self]
    have hres := S.condExp_residual h0 ht1 ht2 hcm hc2 hzm hz2
    have hcong := condExp_congr_ae (m := S.filtration t) hR
    filter_upwards [hres, hcong, hdiff] with ω h1 h2' h3
    rw [← h1, ← h2', h3]
  have hA' := hcell t₁ le_rfl h12
  have hB := hcell ((t₁ + t₂) / 2) (by linarith) (by linarith)
  refine S.not_ae_quadratic h0 (show t₁ < (t₁ + t₂) / 2 by linarith) hzm.measurable ?_
  filter_upwards [hA', hB] with ω ha hb
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero, sub_zero] at ha
  linarith

end BrownianSetting

namespace Acceptance

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) read literally, with adapted
coefficients, fails on the completed Wiener space: for the adapted generator `sqGenerator S`,
which satisfies (H.1) with the initial value `0`, and the Brownian driver on `[0, 1]` for every
grid, the scheme (2.1) has no solution in the solution space of Definition 2.1 on `[0, 1]` for
any `N ≥ 1` (`BrownianSetting.not_literal_solvesScheme`). -/
theorem wp_bwd_imp_literal_adapted_admissible : ¬ PaperSpec.wp_bwd_imp_literal_adapted := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, hN₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration 0 (sqGenerator S) 1 0 1 0 1 (sqGenerator_assumptionH1 S)
    (sqGenerator_isAdapted S) (fun N => S.continuousDriver 1 N (S.gridW 1 N))
    fun N hN =>
      S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N)
  obtain ⟨⟨X, Y, Z, M, hlit, hsol⟩, -⟩ := hall N₀ hN₀ le_rfl
  exact S.not_literal_solvesScheme hN₀ (S.gridValues_continuousDriver one_pos hN₀ _) 0 hlit hsol

/-- The hypotheses of Theorem 2.5 read literally with adapted coefficients,
`wp_bwd_imp_literal_adapted`, hold together on the completed Wiener space: `sqGenerator S`
satisfies (H.1) with the initial value `0` and is adapted, and for every `N ≥ 1` the Brownian
driver on `[0, 1]` is a driver for `π_N` with the Brownian grid values, for which (2.1) has no
solution in the solution space on `[0, 1]`. -/
theorem wp_bwd_imp_literal_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 0 (sqGenerator S) 1 0 1 0 1 ∧
      (sqGenerator S).IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        Bridges.IsContinuousDriver P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N)) ∧
        Bridges.gridValues 1 N (S.continuousDriver 1 N (S.gridW 1 N)) = S.gridW 1 N ∧
        ∀ (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1) (M : ℝ → Ω → Vec 1),
          Bridges.LiteralInSN P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N))
            X Y Z M →
          ¬ SolvesScheme P 1 N 0 (sqGenerator S)
            (Bridges.gridValues 1 N (S.continuousDriver 1 N (S.gridW 1 N)))
            (Bridges.literalTuple 1 N X Y Z M) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  refine ⟨Ω, _, P, inferInstance, S, sqGenerator_assumptionH1 S, sqGenerator_isAdapted S,
    fun N hN => ⟨S.isContinuousDriver_continuousDriver one_pos hN
      (S.isDrivingMartingale_gridW one_pos N), S.gridValues_continuousDriver one_pos hN _,
      fun X Y Z M h => S.not_literal_solvesScheme hN
        (S.gridValues_continuousDriver one_pos hN _) 0 h⟩⟩

/-- The counterexample to `wp_bwd_imp_literal_adapted` lies in the paper's class. The space is
complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed
Brownian filtration; the coefficients of `sqGenerator S` are measurable jointly in
`(ω, t, θ, μ)` and in `(ω, x, ν)`, adapted, and satisfy all of (H.1) with the initial value `0`;
the Brownian grid is a driving martingale on every grid. -/
theorem section2_original_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (sqGenerator S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (sqGenerator S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (sqGenerator S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => (sqGenerator S).g p.1 p.2.1 p.2.2)) ∧
      (sqGenerator S).IsAdapted S.filtration 1 ∧
      AssumptionH1 P S.filtration 1 0 (sqGenerator S) 1 0 1 0 1 ∧
      (∀ N : ℕ, IsDrivingMartingale P S.filtration 1 N (S.gridW 1 N)) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    sqGenerator_jointlyMeasurable S, sqGenerator_isAdapted S, sqGenerator_assumptionH1 S,
    fun N => S.isDrivingMartingale_gridW one_pos N⟩

/-- Lemma 2.3 of arXiv v3 (Lemma 2.6 of the journal version) read literally fails on the
completed Wiener space: with the Brownian driver on `[0, 1]` for every grid, `β₁ = β₂ = 1`,
`G = I_1`, the initial value `0` and the adapted generator `terminalGenerator S 1`, some admissible
sources on `π_1` make (2.3) at `λ = 0` without a solution in the solution space on `[0, 1]`
(`moc_bwd_imp_literal_hypothesis_zero`). -/
theorem linear_existence_literal_admissible : ¬ PaperSpec.linear_existence_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have hW : ∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P S.filtration 1 N
      (S.continuousDriver 1 N (S.gridW 1 N)) := fun N hN =>
    S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N)
  exact moc_bwd_imp_literal_hypothesis_zero 1 1 1 one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration 0 (terminalGenerator S 1) 1 1 1 _ hW 1 le_rfl fun s hs =>
      h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance S.filtration 1 1 zero_le_one
        zero_le_one 1 monotonicityConstants_terminal.rank 0 memL2At_zero _ hW 1 le_rfl s hs
        (terminalGenerator S 1)

/-- The hypotheses of Lemma 2.3 read literally, `linear_existence_literal`, hold together on the
completed Wiener space: `β₁ = β₂ = 1`, `G = I_1` of full rank, the initial value `0`, and for
every `N ≥ 1` the Brownian driver on `[0, 1]` is a driver for `π_N`; the generator
`terminalGenerator S 1` is adapted. -/
theorem linear_existence_literal_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 ∧
      MemL2At P (S.filtration 0) (0 : Ω → Vec 1) ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        Bridges.IsContinuousDriver P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N)) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, inferInstance, S, hc, monotonicityConstants_terminal.rank, memL2At_zero,
    terminalGenerator_isAdapted S 1, fun N hN =>
      S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N)⟩

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) read literally, with
adapted coefficients, is equivalent to its restriction to the generators that are not of the form
`LiteralGeneral.IsAffinePerturbation`: for those of that form it holds, its hypothesis on `λ₀`
being void (`moc_bwd_imp_literal_of_affinePerturbation`). -/
theorem moc_bwd_imp_literal_adapted_iff : PaperSpec.moc_bwd_imp_literal_adapted ↔
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
    (¬ ∃ (gen₀ : Generator Ω n m d) (L₀ K : ℝ) (ι : Type) (_ : Fintype ι)
      (B : Ω → ℝ → Triple n m d →L[ℝ] Vec n) (S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d)
      (F : Ω → ℝ → Triple n m d →L[ℝ] Vec m) (Γ : ι → Ω → Vec n →L[ℝ] Vec m)
      (c : ι → Ω → Vec m), LiteralGeneral.IsAffinePerturbation P 𝓕 T gen gen₀ L₀ K B S F Γ c) →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M)) ∧
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
        (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d)
        (M' : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X' Y' Z' M') →
        (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')) →
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M)) ∧
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
      (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d)
      (M' : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M) →
      Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X' Y' Z' M') →
      (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M') := by
  constructor
  · intro h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had _ W hW
    exact h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had W hW
  · intro h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had W hW
    by_cases hc : ∃ (gen₀ : Generator Ω n m d) (L₀ K : ℝ) (ι : Type) (_ : Fintype ι)
      (B : Ω → ℝ → Triple n m d →L[ℝ] Vec n) (S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d)
      (F : Ω → ℝ → Triple n m d →L[ℝ] Vec m) (Γ : ι → Ω → Vec n →L[ℝ] Vec m)
      (c : ι → Ω → Vec m), LiteralGeneral.IsAffinePerturbation P 𝓕 T gen gen₀ L₀ K B S F Γ c
    · exact moc_bwd_imp_literal_of_affinePerturbation n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G
        α β₁ β₂ L hH hc W hW
    · exact h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had hc W hW

end Acceptance

end MVFBSDE
