/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.OneCoin
import MVFBSDE.Examples.FutureCoin

/-!
# Two coins, one of them never revealed

A finite setting in the class the paper assumes, for the one-step grid of `[0, 1]`
(`T = 1`, `N = 1`). The space is `Bool × Bool` with the product of two fair coins: every set is
measurable and the only null set is `∅`, so the measure is complete
(`pairMeasure_isComplete`) and every σ-algebra contains the null sets. The filtration
`pairFiltration` is trivial before time `1` and reveals the first coin from time `1` on; it is
right-continuous (`pairFiltration_isRightContinuous`). The second coin is revealed at no time.

* `pairWalk` (`W_0 = 0`, `W_1 = ±1`, the sign of the first coin) is a driving martingale
  (`isDrivingMartingale_pairWalk`).
* `signDriftGenerator c` is the generator in dimension one with `b = -y + c · x`, `σ = -z`,
  `f = x`, `g = x`, for a random sign `c`; it satisfies (H.1) with `G = I_1`, `α = 1`,
  `β₁ = β₂ = 1/2`, `L = 2` (`signDriftGenerator_assumptionH1`), and its coefficients do not
  depend on `t` or the law, so they are measurable jointly in `(ω, t, x, y, z)`
  (`signDriftGenerator_jointlyMeasurable`).
* With `c` the sign of the second coin (`secondSign`), the auxiliary processes of Section 3 built
  from the constant tuple `X = 1`, `Y = Z = M = 0` do not lie in `𝒮_1`
  (`not_inSN_auxiliary_pair`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

/-- Two fair coins. -/
def pairMeasure : Measure (Bool × Bool) := fairCoin.prod fairCoin

instance : IsProbabilityMeasure pairMeasure := by unfold pairMeasure; infer_instance

lemma pairMeasure_singleton (p : Bool × Bool) : pairMeasure {p} = 2⁻¹ * 2⁻¹ := by
  rw [pairMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod, fairCoin_singleton,
    fairCoin_singleton]

/-- The only null set of `pairMeasure` is `∅`. -/
lemma pairMeasure_null_iff {A : Set (Bool × Bool)} : pairMeasure A = 0 ↔ A = ∅ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hA
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hA
  have := measure_mono_null (Set.singleton_subset_iff.2 hp) h
  rw [pairMeasure_singleton] at this
  simp at this

lemma measurableSet_pair (A : Set (Bool × Bool)) : MeasurableSet A := (Set.toFinite A).measurableSet

/-- The probability space of two coins is complete. -/
instance pairMeasure_isComplete : pairMeasure.IsComplete :=
  ⟨fun s _ => measurableSet_pair s⟩

/-- The filtration revealing the first coin at time `1`. -/
def pairFiltration : Filtration ℝ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq t := if t < 1 then ⊥ else MeasurableSpace.comap Prod.fst inferInstance
  mono' s t h := by
    change (if s < 1 then ⊥ else _) ≤ (if t < 1 then ⊥ else _)
    by_cases ht : t < 1
    · simp [lt_of_le_of_lt h ht, ht]
    · by_cases hs : s < 1 <;> simp [hs, ht]
  le' t := by
    split_ifs
    · exact bot_le
    · exact measurable_fst.comap_le

lemma pairFiltration_apply (t : ℝ) :
    pairFiltration t = if t < 1 then ⊥ else MeasurableSpace.comap Prod.fst inferInstance := rfl

/-- Every σ-algebra of `pairFiltration` contains the null sets. -/
lemma pairFiltration_null (t : ℝ) {A : Set (Bool × Bool)} (hA : pairMeasure A = 0) :
    MeasurableSet[pairFiltration t] A := by
  rw [pairMeasure_null_iff.1 hA]; exact @MeasurableSet.empty _ (pairFiltration t)

/-- `pairFiltration` is right-continuous. -/
instance pairFiltration_isRightContinuous : pairFiltration.IsRightContinuous := by
  refine ⟨fun t => ?_⟩
  rw [Filtration.rightCont_eq]
  by_cases ht : t < 1
  · refine (iInf₂_le ((t + 1) / 2) (by linarith)).trans ?_
    rw [pairFiltration_apply, pairFiltration_apply, if_pos (by linarith), if_pos ht]
  · refine (iInf₂_le (t + 1) (by linarith)).trans ?_
    rw [pairFiltration_apply, pairFiltration_apply, if_neg (by linarith), if_neg ht]

@[simp] lemma pairFiltration_gridTime_zero : pairFiltration (gridTime 1 1 0) = ⊥ := by
  simp [pairFiltration_apply, gridTime]

@[simp] lemma pairFiltration_gridTime_one :
    pairFiltration (gridTime 1 1 1) = MeasurableSpace.comap Prod.fst inferInstance := by
  simp [pairFiltration_apply, gridTime, stepSize]

/-- The sign of a coin. -/
def coinPairSign (b : Bool) : ℝ := if b then 1 else -1

lemma abs_coinPairSign (b : Bool) : |coinPairSign b| = 1 := by cases b <;> simp [coinPairSign]

/-- The walk of the first coin: `W_0 = 0`, `W_1 = ±1`. -/
def pairWalk : Fin 2 → Bool × Bool → Vec 1 :=
  ![fun _ => 0, fun ω => EuclideanSpace.single 0 (coinPairSign ω.1)]

@[simp] lemma pairWalk_zero (ω : Bool × Bool) : pairWalk 0 ω = 0 := rfl

@[simp] lemma pairWalk_one (ω : Bool × Bool) :
    pairWalk 1 ω = EuclideanSpace.single 0 (coinPairSign ω.1) := rfl

@[simp] lemma increment_pairWalk (i : Fin 1) (ω : Bool × Bool) :
    increment pairWalk i ω = EuclideanSpace.single 0 (coinPairSign ω.1) := by
  rw [Subsingleton.elim i 0]
  simp [increment]

lemma memLp_pair {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : Bool × Bool → E) (p : ℝ≥0∞) : MemLp f p pairMeasure :=
  MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable
    (∑ q : Bool × Bool, ‖f q‖)
    (ae_of_all _ fun q => Finset.single_le_sum (f := fun q => ‖f q‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ q))

lemma integral_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Bool × Bool → E) :
    ∫ ω, f ω ∂pairMeasure = ((2 : ℝ)⁻¹ * 2⁻¹) • ∑ q : Bool × Bool, f q := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Measure.real, pairMeasure_singleton]

/-- The walk of the first coin is a driving martingale on the one-step grid of `[0, 1]`. -/
theorem isDrivingMartingale_pairWalk :
    IsDrivingMartingale pairMeasure pairFiltration 1 1 pairWalk := by
  have hadapt : ∀ i : Fin 2, StronglyMeasurable[pairFiltration (gridTime 1 1 i)]
      (pairWalk i) := by
    intro i
    fin_cases i
    · exact stronglyMeasurable_const
    · change StronglyMeasurable[pairFiltration (gridTime 1 1 1)] (pairWalk 1)
      rw [pairFiltration_gridTime_one]
      exact (((measurable_of_countable fun b : Bool => (EuclideanSpace.single 0 (coinPairSign b)
        : Vec 1)).comp (comap_measurable (Prod.fst : Bool × Bool → Bool)))).stronglyMeasurable
  have hmart : IsGridMartingale pairMeasure pairFiltration 1 1 pairWalk := by
    refine ⟨hadapt, fun i => (memLp_pair _ 1).integrable le_rfl, fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.val_zero,
      pairFiltration_gridTime_zero, condExp_bot, integral_pair]
    refine ae_of_all _ fun ω => ?_
    ext j
    fin_cases j
    simp [Fintype.sum_prod_type, coinPairSign]
  refine ⟨fun i => ⟨hadapt i, memLp_pair _ 2⟩, hmart, fun i => ?_⟩
  have hconst : (fun ω => Mat.outer (increment pairWalk i ω) (increment pairWalk i ω)) =
      fun _ => stepSize 1 1 • Mat.identity 1 := by
    funext ω
    simp only [increment_pairWalk]
    ext ⟨p, q⟩
    fin_cases p; fin_cases q
    cases ω.1 <;> simp [Mat.identity, coinPairSign, stepSize]
  rw [hconst, condExp_const (pairFiltration.le _)]

section SignDrift

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The generator in dimension one with `b = -y + c · x`, `σ = -z`, `f = x`, `g = x`, for a
random coefficient `c`. -/
def signDriftGenerator (c : Ω → ℝ) : Generator Ω 1 1 1 where
  b ω _ θ _ := -θ.y + c ω • θ.x
  σ _ _ θ _ := -θ.z
  f _ _ θ _ := θ.x
  g _ x _ := x

variable {c : Ω → ℝ}

/-- The coefficients of `signDriftGenerator c` are measurable jointly in `(ω, t, θ)` (and `g`
in `(ω, x)`), for every law. -/
lemma signDriftGenerator_jointlyMeasurable (hc : Measurable c) (μ : Measure (Triple 1 1 1))
    (ν : Measure (Vec 1)) :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 => (signDriftGenerator c).b p.1 p.2.1 p.2.2 μ) ∧
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 => (signDriftGenerator c).σ p.1 p.2.1 p.2.2 μ) ∧
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 => (signDriftGenerator c).f p.1 p.2.1 p.2.2 μ) ∧
    Measurable fun p : Ω × Vec 1 => (signDriftGenerator c).g p.1 p.2 ν :=
  ⟨(Triple.continuous_y.measurable.comp (measurable_snd.comp measurable_snd)).neg.add
      ((hc.comp measurable_fst).smul
        (Triple.continuous_x.measurable.comp (measurable_snd.comp measurable_snd))),
    (Triple.continuous_z.measurable.comp (measurable_snd.comp measurable_snd)).neg,
    Triple.continuous_x.measurable.comp (measurable_snd.comp measurable_snd),
    measurable_snd⟩

lemma signDriftGenerator_isMeasurable (hc : Measurable c) (T : ℝ) :
    (signDriftGenerator c).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg.add
    ((hc.comp measurable_fst).smul (Triple.continuous_x.measurable.comp measurable_snd))
  σ _ _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

/-- `signDriftGenerator c` satisfies (H.1)(2) with `L = 2` when `|c| = 1`. -/
lemma signDriftGenerator_lipschitz (habs : ∀ ω, |c ω| = 1) (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (signDriftGenerator c) 2 where
  nonneg := zero_le_two
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have hy := Triple.norm_y_le (θ₁ - θ₂)
      have hx := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      have heq : (-θ₁.y + c ω • θ₁.x) - (-θ₂.y + c ω • θ₂.x)
          = -(θ₁ - θ₂).y + c ω • (θ₁ - θ₂).x := by
        simp only [Triple.y_sub, Triple.x_sub, smul_sub]; abel
      change ‖(-θ₁.y + c ω • θ₁.x) - (-θ₂.y + c ω • θ₂.x)‖ ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs, habs, one_mul]
      linarith
    · have := Triple.norm_z_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖-θ₁.z - -θ₂.z‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev, ← Triple.z_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖θ₁.x - θ₂.x‖ ≤ _
      rw [← Triple.x_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW ν₁ ν₂
      change ‖x₁ - x₂‖ ≤ _
      nlinarith [norm_nonneg (x₁ - x₂)]

/-- The constants `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2` satisfy the conditions of (H.1)(1). -/
lemma monotonicityConstants_half :
    MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (1 / 2) (1 / 2) where
  rank := by simp
  alpha_nonneg := zero_le_one
  beta₁_nonneg := by norm_num
  beta₂_nonneg := by norm_num
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt h := absurd h (lt_irrefl 1)
  alpha_pos_of_gt h := absurd h (lt_irrefl 1)
  beta₂_pos_of_gt h := absurd h (lt_irrefl 1)

lemma integrable_norm_sq_sub {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    {U V : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Integrable (fun ω => ‖U ω - V ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm (hU.sub hV).1).1 (hU.sub hV)

/-- `signDriftGenerator c` satisfies (H.1)(1) with `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2` when `c`
is measurable and `|c| = 1`. -/
lemma signDriftGenerator_monotone (hc : Measurable c) (habs : ∀ ω, |c ω| = 1) (P : Measure Ω)
    (T : ℝ) : MonotonicityH1 P T (signDriftGenerator c) 1 1 (1 / 2) (1 / 2) where
  constants := monotonicityConstants_half
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [signDriftGenerator, Triple.x_mk, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one]
    have hb : ∀ ω, ⟪(-Y₁ ω + c ω • X₁ ω) - (-Y₂ ω + c ω • X₂ ω), Y₁ ω - Y₂ ω⟫_ℝ
        = -‖Y₁ ω - Y₂ ω‖ ^ 2 + c ω * ⟪X₁ ω - X₂ ω, Y₁ ω - Y₂ ω⟫_ℝ := fun ω => by
      have : (-Y₁ ω + c ω • X₁ ω) - (-Y₂ ω + c ω • X₂ ω)
          = -(Y₁ ω - Y₂ ω) + c ω • (X₁ ω - X₂ ω) := by
        rw [smul_sub]; abel
      rw [this, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hZ : ∀ ω, ⟪-Z₁ ω - -Z₂ ω, Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hb, hZ, hX, integral_neg]
    have iX := integrable_norm_sq_sub hX₁ hX₂
    have iY := integrable_norm_sq_sub hY₁ hY₂
    have h1 : ∀ ω, |c ω * ⟪X₁ ω - X₂ ω, Y₁ ω - Y₂ ω⟫_ℝ| ≤ ‖X₁ ω - X₂ ω‖ * ‖Y₁ ω - Y₂ ω‖ :=
      fun ω => by rw [abs_mul, habs, one_mul]; exact abs_real_inner_le_norm _ _
    have hpt : ∀ ω, -‖Y₁ ω - Y₂ ω‖ ^ 2 + c ω * ⟪X₁ ω - X₂ ω, Y₁ ω - Y₂ ω⟫_ℝ
        ≤ -(1 / 2) * ‖Y₁ ω - Y₂ ω‖ ^ 2 + (1 / 2) * ‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      nlinarith [abs_le.1 (h1 ω), sq_nonneg (‖X₁ ω - X₂ ω‖ - ‖Y₁ ω - Y₂ ω‖)]
    have hmeas : AEStronglyMeasurable (fun ω => -‖Y₁ ω - Y₂ ω‖ ^ 2
        + c ω * ⟪X₁ ω - X₂ ω, Y₁ ω - Y₂ ω⟫_ℝ) P :=
      iY.1.neg.add (hc.aestronglyMeasurable.mul ((hX₁.sub hX₂).1.inner (hY₁.sub hY₂).1))
    have ia : Integrable (fun ω => -‖Y₁ ω - Y₂ ω‖ ^ 2
        + c ω * ⟪X₁ ω - X₂ ω, Y₁ ω - Y₂ ω⟫_ℝ) P := by
      refine Integrable.mono' ((iX.add iY).add iY) hmeas (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith [h1 ω, sq_nonneg (‖X₁ ω - X₂ ω‖ - ‖Y₁ ω - Y₂ ω‖)]
    have hmono := integral_mono ia ((iY.const_mul (-(1 / 2))).add (iX.const_mul (1 / 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (iY.const_mul _) (iX.const_mul _), integral_const_mul,
      integral_const_mul] at hmono
    have hZ0 : 0 ≤ ∫ ω, ‖Z₁ ω - Z₂ ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [signDriftGenerator, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

/-- `signDriftGenerator c` satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2`, `L = 2`
for every initial value in `L²(𝓕_0)`, when `c` is measurable and `|c| = 1`. -/
theorem signDriftGenerator_assumptionH1 (hc : Measurable c) (habs : ∀ ω, |c ω| = 1)
    (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ (inferInstance : MeasurableSpace Ω))
    (T : ℝ) {ξ₀ : Ω → Vec 1} (hξ₀ : MemL2At P (𝓕 0) ξ₀) :
    AssumptionH1 P 𝓕 T ξ₀ (signDriftGenerator c) 1 1 (1 / 2) (1 / 2) 2 where
  measurable := signDriftGenerator_isMeasurable hc T
  monotone := signDriftGenerator_monotone hc habs P T
  lipschitz := signDriftGenerator_lipschitz habs P T
  integrable :=
    { init := hξ₀
      coeff :=
        { b := fun _ _ => by simpa [signDriftGenerator] using memL2At_const (P := P) (0 : Vec 1)
          σ := fun _ _ => by
            simpa [signDriftGenerator] using memL2At_const (P := P) (0 : Mat 1 1)
          f := fun _ _ => by simpa [signDriftGenerator] using memL2At_const (P := P) (0 : Vec 1)
          g := memL2At_const _ } }

end SignDrift

/-- The sign of the second coin, which `pairFiltration` never reveals. -/
def secondSign (ω : Bool × Bool) : ℝ := coinPairSign ω.2

lemma measurable_secondSign : Measurable secondSign := measurable_of_finite _

lemma abs_secondSign (ω : Bool × Bool) : |secondSign ω| = 1 := abs_coinPairSign _

/-- The constant initial value `1` on two coins. -/
def pairInit : Bool × Bool → Vec 1 := fun _ => EuclideanSpace.single 0 1

/-- The constant tuple `X = 1`, `Y = Z = M = 0` on the one-step grid. -/
def pairConstTuple : Tuple (Bool × Bool) 1 1 1 1 where
  X _ _ := EuclideanSpace.single 0 1
  Y _ _ := 0
  Z _ _ := 0
  M _ _ := 0

lemma pairConstTuple_inSN : InSN pairMeasure pairFiltration 1 1 pairWalk pairConstTuple := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) pairMeasure pairFiltration 1 1 pairWalk
  exact ⟨fun _ => memL2At_const _, h0.Y, h0.Z, h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩

/-- The auxiliary processes of Section 3 built from `pairConstTuple` for the drift
`-y + secondSign · x` do not lie in `𝒮_1`: `X̄_1 = (1 + secondSign) e` is not measurable for
`𝓕_{t_1}`, which does not see the second coin. -/
theorem not_inSN_auxiliary_pair :
    ¬ InSN pairMeasure pairFiltration 1 1 pairWalk
      (pairConstTuple.auxiliary pairMeasure 1 1 (signDriftGenerator secondSign) pairWalk) := by
  intro h
  have hX : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      ((pairConstTuple.auxiliary pairMeasure 1 1 (signDriftGenerator secondSign)
        pairWalk).X 1) := by
    have := (h.X 1).1
    rwa [show pairFiltration (gridTime 1 1 ((1 : Fin 2) : ℕ)) = pairFiltration (gridTime 1 1 1)
      from rfl, pairFiltration_gridTime_one] at this
  have hval : ∀ ω, (pairConstTuple.auxiliary pairMeasure 1 1 (signDriftGenerator secondSign)
      pairWalk).X 1 ω 0 = 1 + secondSign ω := by
    intro ω
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    simp only [Tuple.auxiliary]
    rw [h1, Fin.induction_succ, Fin.castSucc_zero]
    have hz : ∀ (z : Bool × Bool → Vec 1)
        (s : (i : Fin 1) → (Bool × Bool → Vec 1) → Bool × Bool → Vec 1),
        Fin.induction (motive := fun _ => Bool × Bool → Vec 1) z s 0 = z := fun _ _ => rfl
    rw [hz]
    simp [pairConstTuple, signDriftGenerator, Tuple.Θ, stepSize]
  have hm : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
      fun ω : Bool × Bool => 1 + secondSign ω := by
    have := ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      hX).measurable
    simpa [Function.comp_def, hval] using this
  obtain ⟨S, -, hS⟩ := hm (measurableSet_singleton (2 : ℝ))
  have htt : ((true, true) : Bool × Bool) ∈ Prod.fst ⁻¹' S := by
    rw [hS]; norm_num [secondSign, coinPairSign]
  have htf : ((true, false) : Bool × Bool) ∈ Prod.fst ⁻¹' S := htt
  rw [hS] at htf
  norm_num [secondSign, coinPairSign] at htf

end MVFBSDE
