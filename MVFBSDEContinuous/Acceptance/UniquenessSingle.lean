/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Single
import MVFBSDE.Acceptance.LiteralCorrections
import MVFBSDEContinuous.Acceptance.PrintedRefutationsSingle
import MVFBSDEContinuous.Examples5.LQ

/-!
# Corollary 2.2 read literally with one driver, refuted on the Wiener space

Corollary 2.2 (Corollary 2.5 of the journal version) read literally with a single driving
martingale on `[0, T]` that serves every grid (`PaperSpec.uniqueness_bwd_imp_single`) fails on
the completed Wiener space with its augmented filtration, with the Brownian motion `S.W` as the
driver.

On a prime cell `(p, j)` with `p ≥ 2^22` (the grid time `t = j/p` of `π_p`, `0 < j < p`), let
`ΔB` be the increment of `B` over `[j/p, (j+1)/p]`, `w_j = 4` for `j = 1` and `w_j = 2`
otherwise, and

* `c(ω, t) = w_j` where `|ΔB| < 8/p`, and `0` elsewhere (`gateMass`);
* `s(ω, t) = w_j / (p ΔB)` where `|ΔB| ≥ 8/p`, and `0` elsewhere (`gateSlope`);

both vanish at every other time. The generator `meanGateGen S` is
`b = -y + c 𝔼_μ[y]`, `σ = -z + s 𝔼_μ[y]`, `f = 0`, `g = x`, where `𝔼_μ[y]` is the mean of the
second component of the law `μ`.

* (H.1)(1) holds with `G = 1`, `α = 1`, `β₁ = 1/4`, `β₂ = 0`: the term `c 𝔼_μ[y]` is of size
  `4` but only on an event of probability at most `1/256` (`integral_gateMass_le`), so in mean
  it is dominated by `-y`, and `|s| ≤ 1/2` (`abs_gateSlope_le`). (H.1)(2) holds with `L = 4`.
* On `π_p`, at every grid time but `t_0`, `c τ_p + s ΔW = w_j τ_p` whatever `ΔW`. So the
  deterministic tuple `gateTuple p` (`Y = 1`, `Z = 0`, `M = 0`, `X_0 = 0`, `X_1 = -τ_p`,
  `X_i = t_i` for `i ≥ 2`) solves (2.1) from `ξ₀ = 0`, as does the zero tuple, whose law makes
  the mean terms vanish. Their `Y_0` are `1` and `0`.

The generator is not adapted (`not_meanGateGen_isAdapted`): with adapted coefficients the
corollary holds (`Acceptance.uniqueness_bwd_imp_literal_adapted`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Real

namespace MVFBSDE

/-! ### A bound for the Gaussian measure of a small interval -/

/-- A centred Gaussian law of variance `v > 0` gives `(-r, r)` at most the mass
`2r (2πv)^{-1/2}`. -/
lemma gaussianReal_Ioo_le_of_density {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    gaussianReal 0 v (Set.Ioo (-r) r) ≤ ENNReal.ofReal (2 * r * (√(2 * π * v))⁻¹) := by
  rw [gaussianReal_apply 0 hv]
  calc ∫⁻ x in Set.Ioo (-r) r, gaussianPDF 0 v x
      ≤ ∫⁻ _ in Set.Ioo (-r) r, ENNReal.ofReal ((√(2 * π * v))⁻¹) :=
        setLIntegral_mono measurable_const fun x _ => by
          rw [gaussianPDF]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal]
          have h1 : rexp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_div]
            have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := by positivity
            linarith
          exact mul_le_of_le_one_right (by positivity) h1
    _ = ENNReal.ofReal ((√(2 * π * v))⁻¹) * volume (Set.Ioo (-r) r) := setLIntegral_const _ _
    _ = ENNReal.ofReal (2 * r * (√(2 * π * v))⁻¹) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- For `p ≥ 2^22`, `2 (8/p) (2π/p)^{-1/2} ≤ 1/256`. -/
lemma gate_ball_le {p : ℝ} (hp : 4194304 ≤ p) :
    2 * (8 / p) * (√(2 * π * (1 / p)))⁻¹ ≤ 1 / 256 := by
  have hp0 : 0 < p := by linarith
  have key : (4096 / p) ^ 2 ≤ 2 * π * (1 / p) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have e : 2 * π * (1 / p) * p ^ 2 = 2 * π * p := by field_simp
    rw [e]
    nlinarith [Real.pi_gt_three]
  have hs : 4096 / p ≤ √(2 * π * (1 / p)) := Real.le_sqrt_of_sq_le key
  have hspos : 0 < √(2 * π * (1 / p)) := lt_of_lt_of_le (by positivity) hs
  have h2 : 4096 ≤ p * √(2 * π * (1 / p)) := by
    have := (div_le_iff₀ hp0).1 hs
    linarith
  calc 2 * (8 / p) * (√(2 * π * (1 / p)))⁻¹ = 16 / (p * √(2 * π * (1 / p))) := by
        field_simp
        ring
    _ ≤ 16 / 4096 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    _ = 1 / 256 := by norm_num

/-! ### The fields -/

/-- A prime cell `(p, j)` with `p ≥ 2^22`. -/
def IsGateCell (q : ℕ × ℕ) : Prop := IsPrimeCell q ∧ 4194304 ≤ q.1

/-- The weight `w_j`: `4` for `j = 1` and `2` otherwise. -/
def gateWeight (j : ℕ) : ℝ := if j = 1 then 4 else 2

lemma gateWeight_pos (j : ℕ) : 0 < gateWeight j := by
  unfold gateWeight; split_ifs <;> norm_num

lemma gateWeight_le (j : ℕ) : gateWeight j ≤ 4 := by
  unfold gateWeight; split_ifs <;> norm_num

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The increment `B_{(j+1)/p} - B_{j/p}` over the cell `q = (p, j)`. -/
def cellInc (q : ℕ × ℕ) (ω : Ω) : ℝ :=
  S.B (((q.2 : ℝ) + 1) / q.1) ω - S.B ((q.2 : ℝ) / q.1) ω

open Classical in
/-- On a cell `q = (p, j)` with `IsGateCell q`: `w_j` where `|ΔB| < 8/p`, `0` elsewhere; `0` on
every other cell. -/
def gateMass (q : ℕ × ℕ) (ω : Ω) : ℝ :=
  if IsGateCell q ∧ |S.cellInc q ω| < 8 / q.1 then gateWeight q.2 else 0

open Classical in
/-- On a cell `q = (p, j)` with `IsGateCell q`: `w_j / (p ΔB)` where `|ΔB| ≥ 8/p`, `0`
elsewhere; `0` on every other cell. -/
def gateSlope (q : ℕ × ℕ) (ω : Ω) : ℝ :=
  if IsGateCell q ∧ 8 / q.1 ≤ |S.cellInc q ω| then gateWeight q.2 / (q.1 * S.cellInc q ω)
  else 0

lemma measurable_cellInc (q : ℕ × ℕ) : Measurable (S.cellInc q) :=
  (S.measurable_B _).sub (S.measurable_B _)

lemma measurable_gateMass (q : ℕ × ℕ) : Measurable (S.gateMass q) := by
  unfold gateMass
  by_cases hq : IsGateCell q
  · simp only [hq, true_and]
    exact Measurable.ite
      (measurableSet_lt (continuous_abs.measurable.comp (S.measurable_cellInc q))
        measurable_const) measurable_const measurable_const
  · simp only [hq, false_and, if_false]
    exact measurable_const

lemma measurable_gateSlope (q : ℕ × ℕ) : Measurable (S.gateSlope q) := by
  unfold gateSlope
  by_cases hq : IsGateCell q
  · simp only [hq, true_and]
    exact Measurable.ite
      (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (S.measurable_cellInc q)))
      (measurable_const.div (measurable_const.mul (S.measurable_cellInc q))) measurable_const
  · simp only [hq, false_and, if_false]
    exact measurable_const

lemma gateMass_nonneg (q : ℕ × ℕ) (ω : Ω) : 0 ≤ S.gateMass q ω := by
  unfold gateMass
  split_ifs
  · exact (gateWeight_pos _).le
  · exact le_rfl

lemma gateMass_le (q : ℕ × ℕ) (ω : Ω) : S.gateMass q ω ≤ 4 := by
  unfold gateMass
  split_ifs
  · exact gateWeight_le _
  · norm_num

lemma abs_gateSlope_le (q : ℕ × ℕ) (ω : Ω) : |S.gateSlope q ω| ≤ 1 / 2 := by
  unfold gateSlope
  split_ifs with h
  · obtain ⟨hq, hle⟩ := h
    have hp : (0 : ℝ) < q.1 := by exact_mod_cast hq.1.1.pos
    have h8 : 0 < 8 / (q.1 : ℝ) := by positivity
    have hpos : 0 < |S.cellInc q ω| := lt_of_lt_of_le h8 hle
    have hprod : 8 ≤ (q.1 : ℝ) * |S.cellInc q ω| := by
      have := (div_le_iff₀ hp).1 hle
      linarith
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (gateWeight_pos _),
      div_le_iff₀ (by positivity)]
    have := gateWeight_le q.2
    linarith
  · simp

/-- The mean of `gateMass q` is at most `1/64`: on a cell of `π_p` with `p ≥ 2^22` the
increment has the law `N(0, 1/p)`, which gives `(-8/p, 8/p)` at most the mass `1/256`. -/
lemma integral_gateMass_le (q : ℕ × ℕ) : ∫ ω, S.gateMass q ω ∂P ≤ 1 / 64 := by
  by_cases hq : IsGateCell q
  · set U : Set Ω := S.cellInc q ⁻¹' Set.Ioo (-(8 / (q.1 : ℝ))) (8 / q.1) with hU
    have hUm : MeasurableSet U := S.measurable_cellInc q measurableSet_Ioo
    have e : S.gateMass q = U.indicator fun _ => gateWeight q.2 := by
      funext ω
      simp only [gateMass, hq, true_and, Set.indicator, hU, Set.mem_preimage, Set.mem_Ioo,
        abs_lt]
    have hp : (0 : ℝ) < q.1 := by exact_mod_cast hq.1.1.pos
    have hj : (0 : ℝ) ≤ (q.2 : ℝ) / q.1 := by positivity
    have hst : (q.2 : ℝ) / q.1 < ((q.2 : ℝ) + 1) / q.1 := by
      rw [div_lt_div_iff_of_pos_right hp]; linarith
    have hmap := S.map_increment hj hst
    have hvar : (((q.2 : ℝ) + 1) / q.1 - (q.2 : ℝ) / q.1) = 1 / q.1 := by
      field_simp; ring
    have hPU : P U ≤ ENNReal.ofReal (1 / 256) := by
      have h1 : P U = gaussianReal 0 ⟨((q.2 : ℝ) + 1) / q.1 - (q.2 : ℝ) / q.1, by linarith⟩
          (Set.Ioo (-(8 / (q.1 : ℝ))) (8 / q.1)) := by
        rw [← hmap, Measure.map_apply (S.measurable_cellInc q) measurableSet_Ioo]
        rfl
      rw [h1]
      refine (gaussianReal_Ioo_le_of_density (var_ne_zero hst) _).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hbig : (4194304 : ℝ) ≤ q.1 := by exact_mod_cast hq.2
      have := gate_ball_le hbig
      simp only [NNReal.coe_mk, hvar]
      exact this
    have hPU' : P.real U ≤ 1 / 256 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hPU
    rw [e, integral_indicator_const _ hUm, smul_eq_mul]
    have := gateWeight_le q.2
    have := gateWeight_pos q.2
    have : 0 ≤ P.real U := measureReal_nonneg
    nlinarith
  · have e : S.gateMass q = fun _ => 0 := by
      funext ω; simp [gateMass, hq]
    rw [e, integral_zero]
    norm_num

/-! ### The generator -/

/-- The generator `b = -y + c(ω, t) 𝔼_μ[y]`, `σ = -z + s(ω, t) 𝔼_μ[y]`, `f = 0`, `g = x`, with
`c = gateMass` and `s = gateSlope` read on the prime cell of `t`. -/
def meanGateGen : Generator Ω 1 1 1 where
  b ω t θ μ := -θ.y + S.gateMass (primeCell t) ω • ∫ θ', θ'.y ∂μ
  σ ω t θ μ := -θ.z + oneMat (S.gateSlope (primeCell t) ω * (∫ θ', θ'.y ∂μ) 0)
  f _ _ _ _ := 0
  g _ x _ := x

lemma meanGateGen_isMeasurable (T : ℝ) : (S.meanGateGen).IsMeasurable T where
  b t _ μ _ := by
    change Measurable fun p : Ω × Triple 1 1 1 =>
      -p.2.y + S.gateMass (primeCell t) p.1 • ∫ θ', θ'.y ∂μ
    exact (Triple.continuous_y.measurable.comp measurable_snd).neg.add
      (((S.measurable_gateMass _).comp measurable_fst).smul_const _)
  σ t _ μ _ := by
    change Measurable fun p : Ω × Triple 1 1 1 =>
      -p.2.z + (S.gateSlope (primeCell t) p.1 * (∫ θ', θ'.y ∂μ) 0) • Mat.identity 1
    exact (Triple.continuous_z.measurable.comp measurable_snd).neg.add
      ((((S.measurable_gateSlope _).comp measurable_fst).mul_const _).smul_const _)
  f _ _ _ _ := measurable_const
  g _ _ := measurable_snd

end BrownianSetting

lemma norm_matIdentity_one_eq : ‖Mat.identity 1‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Mat.identity, Fintype.sum_prod_type]

lemma norm_oneMat_eq (a : ℝ) : ‖oneMat a‖ = |a| := by
  rw [oneMat, norm_smul, norm_matIdentity_one_eq, mul_one, Real.norm_eq_abs]

lemma oneMat_sub_eq (a b : ℝ) : oneMat a - oneMat b = oneMat (a - b) := by
  simp only [oneMat, sub_smul]

lemma norm_vecOne_eq (v : Vec 1) : ‖v‖ = |v 0| := by
  conv_lhs => rw [eq_oneVec v]
  rw [norm_oneVec, Real.norm_eq_abs]

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The constants `G = 1`, `α = 1`, `β₁ = 1/4`, `β₂ = 0` satisfy the conditions of (H.1)(1). -/
lemma meanGate_monotonicityConstants :
    MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (1 / 4) 0 where
  rank := by simp
  alpha_nonneg := zero_le_one
  beta₁_nonneg := by norm_num
  beta₂_nonneg := le_rfl
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt h := absurd h (lt_irrefl 1)
  alpha_pos_of_gt h := absurd h (lt_irrefl 1)
  beta₂_pos_of_gt h := absurd h (lt_irrefl 1)

/-- (H.1)(1) for `meanGateGen S` with `G = 1`, `α = 1`, `β₁ = 1/4`, `β₂ = 0`. -/
lemma meanGateGen_monotone (T : ℝ) : MonotonicityH1 P T S.meanGateGen 1 1 (1 / 4) 0 where
  constants := meanGate_monotonicityConstants
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [meanGateGen, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one, neg_zero, add_zero, sub_self, inner_zero_left,
      integral_zero, zero_mul, sub_zero]
    rw [integral_y_law hX₁ hY₁ hZ₁, integral_y_law hX₂ hY₂ hZ₂]
    set c : Ω → ℝ := S.gateMass (primeCell t) with hc
    set s : Ω → ℝ := S.gateSlope (primeCell t) with hs
    set u := ∫ ω, Y₁ ω ∂P - ∫ ω, Y₂ ω ∂P with hu_def
    have hδY := hY₁.sub hY₂
    have hδZ := hZ₁.sub hZ₂
    have hu : u = ∫ ω, Y₁ ω - Y₂ ω ∂P :=
      (integral_sub (hY₁.integrable (by norm_num)) (hY₂.integrable (by norm_num))).symm
    have eA : ∀ ω, ⟪-Y₁ ω + c ω • ∫ ω, Y₁ ω ∂P - (-Y₂ ω + c ω • ∫ ω, Y₂ ω ∂P),
        Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 + c ω * ⟪u, Y₁ ω - Y₂ ω⟫_ℝ := fun ω => by
      have e : -Y₁ ω + c ω • ∫ ω, Y₁ ω ∂P - (-Y₂ ω + c ω • ∫ ω, Y₂ ω ∂P)
          = -(Y₁ ω - Y₂ ω) + c ω • u := by
        rw [hu_def, smul_sub]; abel
      rw [e, inner_add_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
    have eB : ∀ ω, ⟪-Z₁ ω + oneMat (s ω * (∫ ω, Y₁ ω ∂P) 0)
        - (-Z₂ ω + oneMat (s ω * (∫ ω, Y₂ ω ∂P) 0)), Z₁ ω - Z₂ ω⟫_ℝ
        = -‖Z₁ ω - Z₂ ω‖ ^ 2 + ⟪oneMat (s ω * u 0), Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      have e : -Z₁ ω + oneMat (s ω * (∫ ω, Y₁ ω ∂P) 0)
          - (-Z₂ ω + oneMat (s ω * (∫ ω, Y₂ ω ∂P) 0))
          = -(Z₁ ω - Z₂ ω) + oneMat (s ω * u 0) := by
        have : oneMat (s ω * u 0) = oneMat (s ω * (∫ ω, Y₁ ω ∂P) 0)
            - oneMat (s ω * (∫ ω, Y₂ ω ∂P) 0) := by
          rw [oneMat_sub_eq, hu_def, PiLp.sub_apply, mul_sub]
        rw [this]; abel
      rw [e, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [eA, eB]
    -- integrability
    have hcm : Measurable c := S.measurable_gateMass _
    have hsm : Measurable s := S.measurable_gateSlope _
    have iY : Integrable (fun ω => ‖Y₁ ω - Y₂ ω‖ ^ 2) P := hδY.integrable_norm_pow (by norm_num)
    have iZ : Integrable (fun ω => ‖Z₁ ω - Z₂ ω‖ ^ 2) P := hδZ.integrable_norm_pow (by norm_num)
    have iC : Integrable c P :=
      Integrable.of_bound hcm.aestronglyMeasurable 4 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (S.gateMass_nonneg _ ω)]
        exact S.gateMass_le _ ω)
    have iI : Integrable (fun ω => ⟪u, Y₁ ω - Y₂ ω⟫_ℝ) P :=
      (hδY.integrable (by norm_num)).const_inner u
    have iA : Integrable (fun ω => -‖Y₁ ω - Y₂ ω‖ ^ 2 + c ω * ⟪u, Y₁ ω - Y₂ ω⟫_ℝ) P :=
      iY.neg.add (iI.bdd_mul hcm.aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (S.gateMass_nonneg _ ω)]
        exact S.gateMass_le _ ω))
    have iB0 : Integrable (fun ω => ⟪Mat.identity 1, Z₁ ω - Z₂ ω⟫_ℝ) P :=
      (hδZ.integrable (by norm_num)).const_inner _
    have eB' : ∀ ω, ⟪oneMat (s ω * u 0), Z₁ ω - Z₂ ω⟫_ℝ
        = (s ω * u 0) * ⟪Mat.identity 1, Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      rw [oneMat, inner_smul_left]
      simp only [RCLike.conj_to_real]
    have iB : Integrable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2 + ⟪oneMat (s ω * u 0), Z₁ ω - Z₂ ω⟫_ℝ)
        P := by
      simp only [eB']
      refine iZ.neg.add (iB0.bdd_mul (c := 1 / 2 * |u 0|)
        (hsm.mul_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (S.abs_gateSlope_le _ ω) (abs_nonneg _)
    -- pointwise bounds
    have hA : ∀ ω, -‖Y₁ ω - Y₂ ω‖ ^ 2 + c ω * ⟪u, Y₁ ω - Y₂ ω⟫_ℝ
        ≤ -(3 / 4) * ‖Y₁ ω - Y₂ ω‖ ^ 2 + 4 * ‖u‖ ^ 2 * c ω := fun ω => by
      have h1 : ⟪u, Y₁ ω - Y₂ ω⟫_ℝ ≤ ‖u‖ * ‖Y₁ ω - Y₂ ω‖ := real_inner_le_norm _ _
      have h2 : ‖u‖ * ‖Y₁ ω - Y₂ ω‖ ≤ ‖Y₁ ω - Y₂ ω‖ ^ 2 / 16 + 4 * ‖u‖ ^ 2 := by
        nlinarith [sq_nonneg (‖Y₁ ω - Y₂ ω‖ - 8 * ‖u‖)]
      have hc0 := S.gateMass_nonneg (primeCell t) ω
      have hc4 := S.gateMass_le (primeCell t) ω
      have h3 : c ω * ⟪u, Y₁ ω - Y₂ ω⟫_ℝ ≤ c ω * (‖Y₁ ω - Y₂ ω‖ ^ 2 / 16 + 4 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hc0
      have h4 : c ω * (‖Y₁ ω - Y₂ ω‖ ^ 2 / 16) ≤ ‖Y₁ ω - Y₂ ω‖ ^ 2 / 4 := by
        nlinarith [sq_nonneg ‖Y₁ ω - Y₂ ω‖]
      nlinarith
    have hB : ∀ ω, -‖Z₁ ω - Z₂ ω‖ ^ 2 + ⟪oneMat (s ω * u 0), Z₁ ω - Z₂ ω⟫_ℝ
        ≤ -(3 / 4) * ‖Z₁ ω - Z₂ ω‖ ^ 2 + 1 / 4 * ‖u‖ ^ 2 := fun ω => by
      have h1 : ⟪oneMat (s ω * u 0), Z₁ ω - Z₂ ω⟫_ℝ
          ≤ ‖oneMat (s ω * u 0)‖ * ‖Z₁ ω - Z₂ ω‖ := real_inner_le_norm _ _
      have h2 : ‖oneMat (s ω * u 0)‖ ≤ 1 / 2 * ‖u‖ := by
        rw [norm_oneMat_eq, abs_mul, norm_vecOne_eq u]
        exact mul_le_mul_of_nonneg_right (S.abs_gateSlope_le _ ω) (abs_nonneg _)
      have h3 : ‖oneMat (s ω * u 0)‖ * ‖Z₁ ω - Z₂ ω‖ ≤ 1 / 2 * ‖u‖ * ‖Z₁ ω - Z₂ ω‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      nlinarith [sq_nonneg (‖u‖ - ‖Z₁ ω - Z₂ ω‖), norm_nonneg u, norm_nonneg (Z₁ ω - Z₂ ω)]
    have hIA := integral_mono iA ((iY.const_mul _).add (iC.const_mul _)) hA
    have hIB := integral_mono iB ((iZ.const_mul _).add (integrable_const _)) hB
    rw [integral_add (iY.const_mul _) (iC.const_mul _), integral_const_mul,
      integral_const_mul] at hIA
    rw [integral_add (iZ.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul] at hIB
    have hua : ‖u‖ ^ 2 ≤ ∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P := by
      rw [hu]; exact norm_integral_sq_le hδY
    have hint := S.integral_gateMass_le (P := P) (primeCell t)
    have hcu : 4 * ‖u‖ ^ 2 * ∫ ω, c ω ∂P ≤ 4 * ‖u‖ ^ 2 * (1 / 64) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    have ha0 : 0 ≤ ∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
    have hz0 : 0 ≤ ∫ ω, ‖Z₁ ω - Z₂ ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
    nlinarith
  terminal X₁ X₂ _ _ := by
    simp only [meanGateGen, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

end BrownianSetting

end MVFBSDE
