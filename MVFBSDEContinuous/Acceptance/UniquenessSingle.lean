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
    nlinarith [Real.two_le_pi]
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
        have hmap' : P.map (S.cellInc q) = gaussianReal 0
            ⟨((q.2 : ℝ) + 1) / q.1 - (q.2 : ℝ) / q.1, by linarith⟩ := hmap
        rw [← hmap', Measure.map_apply (S.measurable_cellInc q) measurableSet_Ioo]
      rw [h1]
      refine (gaussianReal_Ioo_le_of_density (var_ne_zero hst) _).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hbig : (4194304 : ℝ) ≤ q.1 := by exact_mod_cast hq.2
      have := gate_ball_le hbig
      simp only [hvar]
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

lemma meanGateGen_isMeasurable (T : ℝ) :
    (S.meanGateGen).IsMeasurable (m0 := ‹MeasurableSpace Ω›) T where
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
      toEuclideanLin_one_apply, Mat.leftMul_one, neg_zero, add_zero, inner_zero_left,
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
    have hIA := integral_mono iA (g := fun ω => -(3 / 4) * ‖Y₁ ω - Y₂ ω‖ ^ 2 + 4 * ‖u‖ ^ 2 * c ω)
      ((iY.const_mul _).add (iC.const_mul _)) hA
    have hIB := integral_mono iB
      (g := fun ω => -(3 / 4) * ‖Z₁ ω - Z₂ ω‖ ^ 2 + 1 / 4 * ‖u‖ ^ 2)
      ((iZ.const_mul _).add (integrable_const _)) hB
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

/-- (H.1)(2) for `meanGateGen S` with `L = 4`. -/
lemma meanGateGen_lipschitz (T : ℝ) : LipschitzH1 P T S.meanGateGen 4 where
  nonneg := by norm_num
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ h₁ μ₂ h₂ => ?_, fun θ₁ θ₂ μ₁ h₁ μ₂ h₂ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have hm := norm_integral_sub_le_wasserstein2 h₁ h₂ Triple.yL Triple.norm_y_le
      simp only [Triple.yL_apply] at hm
      have hy := Triple.norm_y_le (θ₁ - θ₂)
      have hw := hW μ₁ μ₂
      have hc0 := S.gateMass_nonneg (primeCell t) ω
      have hc4 := S.gateMass_le (primeCell t) ω
      simp only [meanGateGen]
      have e : -θ₁.y + S.gateMass (primeCell t) ω • ∫ θ', θ'.y ∂μ₁
          - (-θ₂.y + S.gateMass (primeCell t) ω • ∫ θ', θ'.y ∂μ₂)
          = -(θ₁ - θ₂).y
            + S.gateMass (primeCell t) ω • (∫ θ', θ'.y ∂μ₁ - ∫ θ', θ'.y ∂μ₂) := by
        rw [Triple.y_sub, smul_sub]; abel
      rw [e]
      have h1 : ‖-(θ₁ - θ₂).y
          + S.gateMass (primeCell t) ω • (∫ θ', θ'.y ∂μ₁ - ∫ θ', θ'.y ∂μ₂)‖
          ≤ ‖θ₁ - θ₂‖ + 4 * (wasserstein2 μ₁ μ₂).toReal := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        exact add_le_add hy (mul_le_mul hc4 hm (norm_nonneg _) (by norm_num))
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have hm := norm_integral_sub_le_wasserstein2 h₁ h₂ Triple.yL Triple.norm_y_le
      simp only [Triple.yL_apply] at hm
      have hz := Triple.norm_z_le (θ₁ - θ₂)
      have hw := hW μ₁ μ₂
      have hs := S.abs_gateSlope_le (primeCell t) ω
      simp only [meanGateGen]
      set a := ∫ θ', θ'.y ∂μ₁ with ha
      set b := ∫ θ', θ'.y ∂μ₂ with hb
      have e : -θ₁.z + oneMat (S.gateSlope (primeCell t) ω * a 0)
          - (-θ₂.z + oneMat (S.gateSlope (primeCell t) ω * b 0))
          = -(θ₁ - θ₂).z + oneMat (S.gateSlope (primeCell t) ω * (a - b) 0) := by
        rw [Triple.z_sub, PiLp.sub_apply, mul_sub, ← oneMat_sub_eq]; abel
      rw [e]
      have h1 : ‖oneMat (S.gateSlope (primeCell t) ω * (a - b) 0)‖
          ≤ 1 / 2 * (wasserstein2 μ₁ μ₂).toReal := by
        rw [norm_oneMat_eq, abs_mul, ← norm_vecOne_eq (a - b)]
        exact mul_le_mul hs hm (norm_nonneg _) (by norm_num)
      have h2 : ‖-(θ₁ - θ₂).z + oneMat (S.gateSlope (primeCell t) ω * (a - b) 0)‖
          ≤ ‖θ₁ - θ₂‖ + 1 / 2 * (wasserstein2 μ₁ μ₂).toReal := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        exact add_le_add hz h1
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have hw := hW μ₁ μ₂
      simp only [meanGateGen, sub_self, norm_zero]
      positivity
    · have hw := hW ν₁ ν₂
      simp only [meanGateGen]
      nlinarith [norm_nonneg (x₁ - x₂)]

/-- (H.1)(3) for the coefficients of `meanGateGen S`: at `(0, δ₀)` they vanish. -/
lemma meanGateGen_coeffIntegrability (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T S.meanGateGen where
  b _ _ := by
    simpa [meanGateGen, integral_dirac] using (memL2At_zero (P := P) (m := 𝓕 _) (E := Vec 1))
  σ _ _ := by
    simpa [meanGateGen, integral_dirac, oneMat] using
      (memL2At_zero (P := P) (m := 𝓕 _) (E := Mat 1 1))
  f _ _ := memL2At_zero
  g := memL2At_zero

/-- `meanGateGen S` satisfies (H.1) with `ξ₀ = 0`, `G = 1`, `α = 1`, `β₁ = 1/4`, `β₂ = 0`,
`L = 4`. -/
theorem meanGateGen_assumptionH1 :
    AssumptionH1 P S.filtration 1 0 S.meanGateGen 1 1 (1 / 4) 0 4 where
  measurable := S.meanGateGen_isMeasurable 1
  monotone := S.meanGateGen_monotone 1
  lipschitz := S.meanGateGen_lipschitz 1
  integrable := ⟨memL2At_zero, S.meanGateGen_coeffIntegrability _ 1⟩

end BrownianSetting

/-! ### The two solutions -/

/-- The values `x_0 = 0`, `x_1 = -1/p` and `x_i = i/p` for `i ≥ 2`. -/
def gateX (p i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then -(1 / p) else i / p

/-- The deterministic tuple on `π_p` with `X_i = gateX p i`, `Y = 1`, `Z = 0`, `M = 0`. -/
def gateTuple {Ω : Type*} (p : ℕ) : Tuple Ω 1 1 1 p where
  X i _ := oneVec (gateX p i)
  Y _ _ := oneVec 1
  Z _ _ := 0
  M _ _ := 0

lemma gateTuple_inSN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (p : ℕ) (W : Fin (p + 1) → Ω → Vec 1) :
    InSN P 𝓕 1 p W (gateTuple p) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) P 𝓕 1 p W
  exact ⟨fun _ => memL2At_const _, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- On `π_p`, `p ≥ 2^22` prime, at every grid time `c(t_i) τ_p + s(t_i) ΔB_i` is the increment
of `gateX p`: `-τ_p` at `i = 0`, `3 τ_p` at `i = 1`, `τ_p` beyond. -/
lemma gate_step {p : ℕ} (hp : p.Prime) (hbig : 4194304 ≤ p) (i : Fin p) (ω : Ω) :
    stepSize 1 p * (-1 + S.gateMass (primeCell (gridTime 1 p i)) ω)
      + S.gateSlope (primeCell (gridTime 1 p i)) ω *
        (S.B (gridTime 1 p ((i : ℕ) + 1)) ω - S.B (gridTime 1 p i) ω)
      = gateX p ((i : ℕ) + 1) - gateX p i := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hτ : stepSize 1 p = 1 / p := rfl
  by_cases hi : (i : ℕ) = 0
  · have hz : gridTime 1 p (i : ℕ) = 0 := by rw [hi]; simp [gridTime]
    have hng : ¬ IsGateCell (0, 0) := fun h => not_isPrimeCell_zero h.1
    rw [hz, primeCell_zero]
    simp only [gateMass, gateSlope, hng, false_and, if_false, hi, gateX, hτ]
    simp
  · have hcell : IsPrimeCell (p, i) := ⟨hp, Nat.pos_of_ne_zero hi, i.isLt⟩
    have hg : IsGateCell (p, i) := ⟨hcell, hbig⟩
    rw [gridTime_one_eq_div, gridTime_one_eq_div, primeCell_div hcell]
    have hΔ : S.cellInc (p, i) ω
        = S.B (((i : ℕ) + 1 : ℕ) / (p : ℝ)) ω - S.B ((i : ℕ) / (p : ℝ)) ω := by
      simp [cellInc]
    simp only [gateMass, gateSlope, hg, true_and, ← hΔ]
    set Δ := S.cellInc (p, i) ω
    have hX : gateX p ((i : ℕ) + 1) - gateX p i = (gateWeight i - 1) / p := by
      unfold gateX gateWeight
      by_cases h1 : (i : ℕ) = 1
      · simp only [h1]; norm_num; field_simp; ring
      · have h2 : (i : ℕ) + 1 ≠ 1 := by omega
        simp only [hi, h1, h2, if_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        push_cast
        field_simp
        ring
    rw [hX, hτ]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_le.2 h1)
    · field_simp; ring
    · have hΔ0 : Δ ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at h2
        have : (0 : ℝ) < 8 / p := by positivity
        linarith
      field_simp
      ring
    · exact absurd (le_of_not_gt h1) h2

/-- On `π_p`, `p ≥ 2^22` prime, `gateTuple p` solves (2.1) for `meanGateGen S` with the initial
value `0` and the Brownian driver. -/
lemma gateTuple_solvesScheme {p : ℕ} (hp : p.Prime) (hbig : 4194304 ≤ p) :
    SolvesScheme P 1 p 0 S.meanGateGen (Bridges.gridValues 1 p S.W) (gateTuple p) where
  forward i := ae_of_all _ fun ω => by
    have hlaw : law P ((gateTuple p : Tuple Ω 1 1 1 p).Θ i)
        = Measure.dirac (Triple.mk (oneVec (gateX p i)) (oneVec 1) 0) := by
      rw [show (gateTuple p : Tuple Ω 1 1 1 p).Θ i
          = fun _ => Triple.mk (oneVec (gateX p i)) (oneVec 1) 0 from rfl, law_const]
    rw [hlaw]
    have h := S.gate_step hp hbig i ω
    ext k
    fin_cases k
    simp [meanGateGen, gateTuple, Tuple.Θ, integral_dirac, increment, Bridges.gridValues,
      mulVec_oneMat, BrownianSetting.B] at h ⊢
    linarith
  backward i := ae_of_all _ fun ω => by
    simp [meanGateGen, gateTuple, increment]
  initial := ae_of_all _ fun ω => by
    simp [gateTuple, gateX]
  terminal := ae_of_all _ fun ω => by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp1 : p ≠ 1 := hp.one_lt.ne'
    simp [meanGateGen, gateTuple, gateX, hp.ne_zero, hp1, hp0]

/-- The zero tuple solves (2.1) for `meanGateGen S` with the initial value `0`, whatever the
driver: its law is `δ₀`, at which the mean terms vanish. -/
lemma zero_solvesScheme_meanGate (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) :
    SolvesScheme P 1 N 0 S.meanGateGen W 0 where
  forward i := ae_of_all _ fun ω => by
    have hlaw : law P ((0 : Tuple Ω 1 1 1 N).Θ i) = Measure.dirac 0 := by
      rw [show (0 : Tuple Ω 1 1 1 N).Θ i = fun _ => (0 : Triple 1 1 1) from
        funext fun _ => Acceptance.tripleMk_zero, law_const]
    rw [hlaw]
    have h0 : (0 : Tuple Ω 1 1 1 N).Θ i ω = 0 := Acceptance.tripleMk_zero
    rw [h0]
    simp [meanGateGen, integral_dirac, increment, oneMat]
  backward i := ae_of_all _ fun ω => by simp [meanGateGen, increment]
  initial := ae_of_all _ fun ω => rfl
  terminal := ae_of_all _ fun ω => rfl

end BrownianSetting

namespace BrownianSetting

section Refutation

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

open Bridges in
/-- No threshold `N₀` makes the scheme (2.1) for `meanGateGen S`, driven by the Brownian motion,
uniquely solvable among the literal members of `𝒮_N` for all `N ≥ N₀`: on a prime grid `π_p` with
`p ≥ max(N₀, 2^22)` the step extensions of the zero tuple and of `gateTuple p` are literal
solutions from `ξ₀ = 0` whose values `Y_0` are `0` and `1`. -/
lemma meanGate_not_unique {N₀ : ℕ}
    (hall : ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : Sources Ω 1 1 1 N, s.Admissible P S.filtration 1 N →
      ∀ ξ₀ : Ω → Vec 1, MemL2At P (S.filtration 0) ξ₀ →
      ∀ (X : ℝ → Ω → Vec 1) (Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1) (M : ℝ → Ω → Vec 1)
        (X' : ℝ → Ω → Vec 1) (Y' : ℝ → Ω → Vec 1) (Z' : ℝ → Ω → Mat 1 1)
        (M' : ℝ → Ω → Vec 1),
        LiteralInSN P S.filtration 1 N S.W X Y Z M →
        SolvesLambda P 1 N 1 (1 / 4) 0 lam ξ₀ S.meanGateGen s (gridValues 1 N S.W)
          (literalTuple 1 N X Y Z M) →
        LiteralInSN P S.filtration 1 N S.W X' Y' Z' M' →
        SolvesLambda P 1 N 1 (1 / 4) 0 lam ξ₀ S.meanGateGen s (gridValues 1 N S.W)
          (literalTuple 1 N X' Y' Z' M') →
        (literalTuple 1 N X Y Z M).AEEq P (literalTuple 1 N X' Y' Z' M')) : False := by
  obtain ⟨p, hp₀, hp⟩ := Nat.exists_infinite_primes (N₀ + 4194304)
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.gridW 1 p)) rfl S.W
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (gateTuple_inSN P S.filtration p (S.gridW 1 p)) rfl S.W
  have key := hall p hp1 (by omega) 1 ⟨zero_le_one, le_rfl⟩ 0
    (Sources.zero_admissible _ _ _ _) 0 memL2At_zero _ _ _ _ _ _ _ _ h0
    (by rw [e0]; exact solvesLambda_one_of_solvesScheme 1 _ _ (S.zero_solvesScheme_meanGate p _))
    h1
    (by rw [e1]; exact solvesLambda_one_of_solvesScheme 1 _ _
          (S.gateTuple_solvesScheme hp (by omega)))
  rw [e0, e1] at key
  obtain ⟨ω, hω⟩ := (key.2.1 0).exists
  have h := congrArg (fun v : Vec 1 => v 0) hω
  simp [gateTuple] at h

end Refutation

end BrownianSetting

end MVFBSDE

namespace MVFBSDE.Acceptance

open Bridges

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) as printed, read literally
with one driver, fails on the completed Wiener space with its augmented filtration: for
`meanGateGen S` and the Brownian driver, on every prime grid `π_p` with `p ≥ 2^22`, the scheme
(2.1) with the initial value `0` has the zero solution and the step extension of
`gateTuple p`, both in the literal `𝒮_p`, whose values at `t_0` differ. -/
theorem uniqueness_bwd_imp_single_admissible : ¬ PaperSpec.uniqueness_bwd_imp_single := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration S.meanGateGen 1 1 (1 / 4) 0 4 (S.meanGateGen_isMeasurable 1)
    (S.meanGateGen_monotone 1) (S.meanGateGen_lipschitz 1)
    (S.meanGateGen_coeffIntegrability _ 1) S.W fun N _ => S.isContinuousDriver_W one_pos N
  exact S.meanGate_not_unique hall

/-- The generator `meanGateGen S` is not adapted: with adapted coefficients, Corollary 2.2 read
literally holds (`uniqueness_bwd_imp_literal_adapted`, here for the constant family of
Brownian drivers), and `meanGateGen S` violates its conclusion. -/
theorem not_meanGateGen_isAdapted {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : BrownianSetting P 1) :
    ¬ S.meanGateGen.IsAdapted S.filtration 1 := by
  intro had
  obtain ⟨N₀, -, hall⟩ := uniqueness_bwd_imp_literal_adapted 1 1 1 one_pos one_pos one_pos 1
    one_pos Ω _ P inferInstance S.filtration S.meanGateGen 1 1 (1 / 4) 0 4
    (S.meanGateGen_isMeasurable 1) (S.meanGateGen_monotone 1) (S.meanGateGen_lipschitz 1)
    (S.meanGateGen_coeffIntegrability _ 1) had (fun _ => S.W)
    fun N _ => S.isContinuousDriver_W one_pos N
  exact S.meanGate_not_unique hall

/-- The hypotheses of Corollary 2.2 read literally with one driver, `uniqueness_bwd_imp_single`,
hold together on the completed Wiener space: `meanGateGen S` satisfies (H.1) with the initial
value `0` and is not adapted; the Brownian motion is a driver on `[0, 1]` for every grid; and on
every prime grid `π_p` with `p ≥ 2^22`, so beyond every threshold, at `λ = 1` with zero sources,
the step extensions of the zero tuple and of `gateTuple p` are literal solutions of (2.3) from
`ξ₀ = 0`, and the two tuples differ. -/
theorem uniqueness_bwd_imp_single_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 0 S.meanGateGen 1 1 (1 / 4) 0 4 ∧
      ¬ S.meanGateGen.IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ p : ℕ, p.Prime → 4194304 ≤ p →
        (LiteralInSN P S.filtration 1 p S.W
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        SolvesLambda P 1 p 1 (1 / 4) 0 1 0 S.meanGateGen 0 (gridValues 1 p S.W)
          (0 : Tuple Ω 1 1 1 p)) ∧
        (LiteralInSN P S.filtration 1 p S.W
          (stepExtension 1 p (gateTuple p : Tuple Ω 1 1 1 p).X)
          (stepExtension 1 p (gateTuple p : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (gateTuple p : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (gateTuple p : Tuple Ω 1 1 1 p).M) ∧
        SolvesLambda P 1 p 1 (1 / 4) 0 1 0 S.meanGateGen 0 (gridValues 1 p S.W)
          (gateTuple p)) ∧
        ¬ (0 : Tuple Ω 1 1 1 p).AEEq P (gateTuple p) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  refine ⟨Ω, _, P, inferInstance, S, S.meanGateGen_assumptionH1, not_meanGateGen_isAdapted S,
    fun N _ => S.isContinuousDriver_W one_pos N, fun p hp hbig => ?_⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨h0, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.gridW 1 p)) rfl S.W
  obtain ⟨h1, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (gateTuple_inSN P S.filtration p (S.gridW 1 p)) rfl S.W
  refine ⟨⟨h0, solvesLambda_one_of_solvesScheme 1 _ _ (S.zero_solvesScheme_meanGate p _)⟩,
    ⟨h1, solvesLambda_one_of_solvesScheme 1 _ _ (S.gateTuple_solvesScheme hp hbig)⟩, ?_⟩
  intro hae
  obtain ⟨ω, hω⟩ := (hae.2.1 0).exists
  have h := congrArg (fun v : Vec 1 => v 0) hω
  simp [gateTuple] at h

/-- Corollary 2.2 with adapted coefficients, read literally with one driver: the constant family
of `uniqueness_bwd_imp_literal_adapted`. -/
theorem uniqueness_bwd_imp_single_adapted : PaperSpec.uniqueness_bwd_imp_single_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 gen G α β₁ β₂ L hmeas hmono hlip hci had W hW
  exact uniqueness_bwd_imp_literal_adapted n m d hn hm hd T hT Ω m0 P hP 𝓕 gen G α β₁ β₂ L
    hmeas hmono hlip hci had (fun _ => W) hW

/-- The hypotheses of Corollary 2.2 read literally with one driver and adapted coefficients,
`uniqueness_bwd_imp_single_adapted`, hold together on the completed Wiener space:
`cGrowthGenerator 0` satisfies the parts of (H.1) the corollary asks and is adapted; the
Brownian motion is a driver on `[0, 1]` for every grid; on every grid, at `λ₀ = 1` with zero
sources and the initial value `1`, the step extension of `unitTuple N` is a literal solution of
(2.3). -/
theorem uniqueness_bwd_imp_single_adapted_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsMeasurable (m0 := m0) 1 ∧
      MonotonicityH1 P 1 (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) ∧
      LipschitzH1 P 1 (cGrowthGenerator fun _ _ => 0) 2 ∧
      CoeffIntegrability P S.filtration 1 (cGrowthGenerator fun _ _ => 0) ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ N : ℕ, 1 ≤ N →
        (0 : Sources Ω 1 1 1 N).Admissible P S.filtration 1 N ∧
        MemL2At P (S.filtration 0) unitInit ∧
        LiteralInSN P S.filtration 1 N S.W
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M) ∧
        SolvesLambda P 1 N 1 0 (3 / 4) 1 unitInit (cGrowthGenerator fun _ _ => 0) 0
          (gridValues 1 N S.W)
          (literalTuple 1 N (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
            (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := cGrowthGenerator_assumptionH1 (c := fun (_ : Ω) (_ : ℝ) => (0 : ℝ))
    (fun _ => measurable_const) (fun _ _ => by simp) P S.filtration 1
  refine ⟨Ω, _, P, inferInstance, S, H.measurable, H.monotone, H.lipschitz, H.integrable.coeff,
    cGrowthGenerator_zero_isAdapted _ 1, fun N _ => S.isContinuousDriver_W one_pos N,
    fun N hN => ?_⟩
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN
    (unitTuple_inSN P S.filtration N (S.gridW 1 N)) rfl S.W
  refine ⟨Sources.zero_admissible _ _ _ _, memL2At_const _, h1, ?_⟩
  rw [e1]
  exact solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (unitTuple_solvesScheme P _)

end MVFBSDE.Acceptance
