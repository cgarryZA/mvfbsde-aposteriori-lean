/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.OneCoin

/-!
# Two coins: a one-step driving martingale in `ℝ²` without the representation property

A filtered probability space with a driving martingale in dimension `d = 2` on the grid of
`[0, 1]` with one step, for the claims of Remark 2.1 (arXiv v3, lines 888–911); no statement of
the paper is proved here.

* The space is `Bool × Bool` with two independent fair coins, `twoCoins`.
* `twoCoinsFiltration t` is trivial for `t < 1` and the whole σ-algebra for `t ≥ 1`. The space
  is complete (every set is measurable), and the filtration is right-continuous and contains the
  null sets (only `∅`), the usual conditions the paper assumes.
* `twoCoinsWalk` is `W_0 = 0`, `W_1 = (±1, ±1)` (the signs of the two coins), a driving
  martingale for `T = 1`, `N = 1` (`isDrivingMartingale_twoCoinsWalk`). Each coordinate of its
  increment takes two values, the increment is independent of `W_0`, and the filtration is
  generated at the grid times by `W`, the trivial σ-algebra and the null sets.
* `twoCoinsProd` is the grid martingale `U_0 = 0`, `U_1 = ε₁ ε₂` (the product of the two
  signs), in `ℝ¹`; `twoCoins_not_representable`: there is no `Z_0` with `ΔU_0 = Z_0 ΔW_0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

/-- The sample space of two coins. -/
abbrev TwoCoins : Type := Bool × Bool

/-- The law of two independent fair coins. -/
def twoCoins : Measure TwoCoins := fairCoin.prod fairCoin

instance : IsProbabilityMeasure twoCoins := by unfold twoCoins; infer_instance

lemma twoCoins_singleton (x : TwoCoins) : twoCoins {x} = 2⁻¹ * 2⁻¹ := by
  obtain ⟨a, b⟩ := x
  rw [twoCoins, ← Set.singleton_prod_singleton, Measure.prod_prod, fairCoin_singleton,
    fairCoin_singleton]

lemma twoCoins_singleton_ne_zero (x : TwoCoins) : twoCoins {x} ≠ 0 := by
  rw [twoCoins_singleton]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

/-- On two coins a property holds almost surely exactly when it holds at every outcome. -/
lemma twoCoins_ae_iff {p : TwoCoins → Prop} : (∀ᵐ x ∂twoCoins, p x) ↔ ∀ x, p x := by
  refine ⟨fun h x => ?_, fun h => ae_of_all _ h⟩
  by_contra hx
  have hnull : twoCoins {y | ¬ p y} = 0 := ae_iff.1 h
  have := measure_mono_null (show ({x} : Set TwoCoins) ⊆ {y | ¬ p y} from by simpa using hx)
    hnull
  exact twoCoins_singleton_ne_zero x this

/-- The only null set of two coins is the empty set. -/
lemma twoCoins_null_iff {A : Set TwoCoins} : twoCoins A = 0 ↔ A = ∅ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hA
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hA
  exact twoCoins_singleton_ne_zero x (measure_mono_null (Set.singleton_subset_iff.2 hx) h)

/-- The integral under two coins is the mean of the four values. -/
lemma integral_twoCoins {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : TwoCoins → E) :
    ∫ x, f x ∂twoCoins = (2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • (f (true, true) + f (true, false))
      + (2 : ℝ)⁻¹ • (f (false, true) + f (false, false))) := by
  rw [twoCoins, integral_prod f Integrable.of_finite, integral_fairCoin]
  simp only [integral_fairCoin]

lemma memLp_twoCoins {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : TwoCoins → E) (p : ℝ≥0∞) : MemLp f p twoCoins :=
  MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ x, ‖f x‖)
    (ae_of_all _ fun x => Finset.single_le_sum (f := fun x => ‖f x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x))

lemma stronglyMeasurable_top_twoCoins {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (f : TwoCoins → E) : StronglyMeasurable[⊤] f :=
  (@measurable_from_top _ _ _ f).stronglyMeasurable

/-- The filtration of two coins: trivial before time `1`, everything from time `1` on. -/
def twoCoinsFiltration : Filtration ℝ (inferInstance : MeasurableSpace TwoCoins) where
  seq t := if t < 1 then ⊥ else ⊤
  mono' s t h := by
    change (if s < 1 then ⊥ else ⊤) ≤ (if t < 1 then ⊥ else ⊤)
    by_cases ht : t < 1
    · simp [lt_of_le_of_lt h ht, ht]
    · by_cases hs : s < 1 <;> simp [hs, ht]
  le' t := by
    split_ifs
    · exact bot_le
    · exact fun s _ => (Set.toFinite s).measurableSet

lemma twoCoinsFiltration_apply (t : ℝ) :
    twoCoinsFiltration t = if t < 1 then ⊥ else ⊤ := rfl

@[simp] lemma twoCoinsFiltration_gridTime_zero : twoCoinsFiltration (gridTime 1 1 0) = ⊥ := by
  simp [twoCoinsFiltration_apply, gridTime]

@[simp] lemma twoCoinsFiltration_gridTime_one : twoCoinsFiltration (gridTime 1 1 1) = ⊤ := by
  simp [twoCoinsFiltration_apply, gridTime, stepSize]

/-- Two coins form a complete probability space: every set is measurable. -/
instance twoCoins_isComplete : twoCoins.IsComplete :=
  ⟨fun s _ => (Set.toFinite s).measurableSet⟩

/-- The filtration of two coins is right-continuous: `⋂_{u > t} 𝓕_u = 𝓕_t`. -/
instance twoCoinsFiltration_isRightContinuous : twoCoinsFiltration.IsRightContinuous := by
  refine ⟨fun t => ?_⟩
  rw [Filtration.rightCont_eq]
  by_cases ht : t < 1
  · refine iInf₂_le_of_le ((t + 1) / 2) (by linarith) ?_
    change (if (t + 1) / 2 < 1 then ⊥ else ⊤) ≤ twoCoinsFiltration t
    rw [if_pos (by linarith)]
    exact bot_le
  · change _ ≤ (if t < 1 then ⊥ else ⊤)
    rw [if_neg ht]
    exact le_top

/-- The filtration of two coins contains the null sets at every time: the only one is `∅`. -/
lemma twoCoinsFiltration_null (t : ℝ) {A : Set TwoCoins} (hA : twoCoins A = 0) :
    MeasurableSet[twoCoinsFiltration t] A := by
  rw [twoCoins_null_iff.1 hA]
  exact @MeasurableSet.empty _ (twoCoinsFiltration t)

lemma twoCoinsFiltration_gridTime (i : Fin 2) :
    twoCoinsFiltration (gridTime 1 1 i) = if (i : ℕ) = 0 then ⊥ else ⊤ := by
  fin_cases i <;> simp

/-- The sign `±1` shown by a coin. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma boolSign_true : boolSign true = 1 := rfl

@[simp] lemma boolSign_false : boolSign false = -1 := rfl

lemma boolSign_injective : Function.Injective boolSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; norm_num [boolSign] at h)

/-- The step `(ε₁, ε₂) ∈ ℝ²` of the signs of the two coins. -/
def twoCoinsStep (x : TwoCoins) : Vec 2 := WithLp.toLp 2 ![boolSign x.1, boolSign x.2]

@[simp] lemma twoCoinsStep_zero (x : TwoCoins) : twoCoinsStep x 0 = boolSign x.1 := rfl

@[simp] lemma twoCoinsStep_one (x : TwoCoins) : twoCoinsStep x 1 = boolSign x.2 := rfl

lemma twoCoinsStep_injective : Function.Injective twoCoinsStep := by
  intro x y h
  have h0 := congrArg (fun v : Vec 2 => v 0) h
  have h1 := congrArg (fun v : Vec 2 => v 1) h
  simp only [twoCoinsStep_zero, twoCoinsStep_one] at h0 h1
  exact Prod.ext (boolSign_injective h0) (boolSign_injective h1)

/-- The walk of two coins: `W_0 = 0` and `W_1 = (ε₁, ε₂)`, in `ℝ²`. -/
def twoCoinsWalk : Fin 2 → TwoCoins → Vec 2 := ![fun _ => 0, twoCoinsStep]

@[simp] lemma twoCoinsWalk_zero (x : TwoCoins) : twoCoinsWalk 0 x = 0 := rfl

@[simp] lemma twoCoinsWalk_one (x : TwoCoins) : twoCoinsWalk 1 x = twoCoinsStep x := rfl

@[simp] lemma increment_twoCoinsWalk (i : Fin 1) (x : TwoCoins) :
    increment twoCoinsWalk i x = twoCoinsStep x := by
  rw [Subsingleton.elim i 0]
  simp [increment]

lemma stronglyMeasurable_twoCoins_grid {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (U : Fin 2 → TwoCoins → E)
    (h0 : ∃ c, U 0 = fun _ => c) (i : Fin 2) :
    StronglyMeasurable[twoCoinsFiltration (gridTime 1 1 i)] (U i) := by
  rw [twoCoinsFiltration_gridTime]
  by_cases h : (i : ℕ) = 0
  · rw [if_pos h]
    have hi : i = 0 := Fin.ext h
    subst hi
    obtain ⟨c, hc⟩ := h0
    rw [hc]
    exact stronglyMeasurable_const
  · rw [if_neg h]
    exact stronglyMeasurable_top_twoCoins _

/-- The walk of two coins is a driving martingale on the one-step grid of `[0, 1]`. -/
theorem isDrivingMartingale_twoCoinsWalk :
    IsDrivingMartingale twoCoins twoCoinsFiltration 1 1 twoCoinsWalk := by
  have hadapt := stronglyMeasurable_twoCoins_grid twoCoinsWalk ⟨0, rfl⟩
  have hmart : IsGridMartingale twoCoins twoCoinsFiltration 1 1 twoCoinsWalk := by
    refine ⟨hadapt, fun i => (memLp_twoCoins _ 1).integrable le_rfl, fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.val_zero,
      twoCoinsFiltration_gridTime_zero, condExp_bot, integral_twoCoins]
    refine ae_of_all _ fun x => ?_
    ext j
    fin_cases j <;> simp
  refine ⟨fun i => ⟨hadapt i, memLp_twoCoins _ 2⟩, hmart, fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  simp only [Fin.val_zero, twoCoinsFiltration_gridTime_zero, condExp_bot, integral_twoCoins,
    increment_twoCoinsWalk]
  refine ae_of_all _ fun x => ?_
  ext ⟨p, q⟩
  fin_cases p <;> fin_cases q <;> simp [Mat.outer_apply, Mat.identity, stepSize] <;> norm_num

/-- Each coordinate of the increment of the walk of two coins takes the two values `±1`. -/
lemma twoCoinsWalk_increment_values : ∀ (i : Fin 1) (k : Fin 2), ∃ a b : ℝ,
    ∀ᵐ x ∂twoCoins, increment twoCoinsWalk i x k = a ∨ increment twoCoinsWalk i x k = b := by
  intro i k
  refine ⟨1, -1, ae_of_all _ fun x => ?_⟩
  rw [increment_twoCoinsWalk]
  obtain ⟨a, b⟩ := x
  fin_cases k <;> cases a <;> cases b <;> simp

/-- The increment of the walk of two coins is independent of the walk up to its start. -/
lemma twoCoinsWalk_increment_indep : ∀ i : Fin 1,
    Indep (MeasurableSpace.comap (increment twoCoinsWalk i) inferInstance)
      (⨆ (j : Fin 2) (_ : j ≤ i.castSucc),
        MeasurableSpace.comap (twoCoinsWalk j) inferInstance) twoCoins := by
  intro i
  refine indep_of_indep_of_le_right (indep_bot_right _) (iSup₂_le fun j hj => ?_)
  rw [Subsingleton.elim i 0, Fin.castSucc_zero, nonpos_iff_eq_zero] at hj
  rw [hj]
  exact (MeasurableSpace.comap_const _).le

/-- At the grid times the filtration of two coins is generated by the trivial σ-algebra (which
is independent of the walk), the walk up to that time and the null sets. -/
theorem twoCoinsFiltration_generated :
    ∃ 𝓖 : MeasurableSpace TwoCoins, 𝓖 ≤ Prod.instMeasurableSpace ∧
      Indep 𝓖 (⨆ j : Fin 2, MeasurableSpace.comap (twoCoinsWalk j) inferInstance) twoCoins ∧
      ∀ i : Fin 2, twoCoinsFiltration (gridTime 1 1 i) =
        𝓖 ⊔ (⨆ (j : Fin 2) (_ : j ≤ i), MeasurableSpace.comap (twoCoinsWalk j) inferInstance)
          ⊔ MeasurableSpace.generateFrom
              {A | MeasurableSet[Prod.instMeasurableSpace] A ∧ twoCoins A = 0} := by
  have hnull : MeasurableSpace.generateFrom
      {A | MeasurableSet[Prod.instMeasurableSpace] A ∧ twoCoins A = 0} = ⊥ := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun A hA => ?_) bot_le
    rw [twoCoins_null_iff.1 hA.2]
    exact @MeasurableSet.empty _ ⊥
  have hW0 : MeasurableSpace.comap (twoCoinsWalk 0) (inferInstance : MeasurableSpace (Vec 2)) =
      ⊥ :=
    MeasurableSpace.comap_const _
  have hW1 : MeasurableSpace.comap (twoCoinsWalk 1) (inferInstance : MeasurableSpace (Vec 2)) =
      ⊤ :=
    le_antisymm le_top fun s _ =>
      ⟨twoCoinsWalk 1 '' s, (Set.toFinite _).measurableSet,
        Set.preimage_image_eq s twoCoinsStep_injective⟩
  refine ⟨⊥, bot_le, indep_bot_left _, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, twoCoinsFiltration_gridTime_zero]
    refine le_antisymm bot_le (sup_le (sup_le le_rfl (iSup₂_le fun j hj => ?_)) hnull.le)
    rw [nonpos_iff_eq_zero.1 hj, hW0]
  · simp only [Fin.mk_one, twoCoinsFiltration_gridTime_one]
    exact le_antisymm (le_sup_of_le_left (le_sup_of_le_right
      (hW1 ▸ le_iSup₂_of_le (f := fun (j : Fin 2) (_ : j ≤ 1) =>
        MeasurableSpace.comap (twoCoinsWalk j) inferInstance) (1 : Fin 2) le_rfl le_rfl)))
      le_top

/-- The grid martingale `U_0 = 0`, `U_1 = ε₁ ε₂` of the product of the two signs, in `ℝ¹`. -/
def twoCoinsProd : Fin 2 → TwoCoins → Vec 1 :=
  ![fun _ => 0, fun x => EuclideanSpace.single 0 (boolSign x.1 * boolSign x.2)]

lemma twoCoinsProd_adaptedL2 : GridAdaptedL2 twoCoins twoCoinsFiltration 1 1 twoCoinsProd :=
  fun i => ⟨stronglyMeasurable_twoCoins_grid twoCoinsProd ⟨0, rfl⟩ i, memLp_twoCoins _ 2⟩

/-- The product of the two signs is a grid martingale. -/
lemma isGridMartingale_twoCoinsProd :
    IsGridMartingale twoCoins twoCoinsFiltration 1 1 twoCoinsProd := by
  refine ⟨stronglyMeasurable_twoCoins_grid twoCoinsProd ⟨0, rfl⟩,
    fun i => (memLp_twoCoins _ 1).integrable le_rfl, fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.val_zero,
    twoCoinsFiltration_gridTime_zero, condExp_bot, integral_twoCoins]
  refine ae_of_all _ fun x => ?_
  ext j
  fin_cases j
  simp [twoCoinsProd]

/-- The product of the two signs has no representation `ΔU_0 = Z_0 ΔW_0` by an adapted
square-integrable `Z`: `Z_0` is constant, and `Z_0 ΔW_0` takes opposite values at the outcomes
`(+, +)` and `(-, -)`, where `ε₁ ε₂ = 1`. -/
theorem twoCoins_not_representable :
    ¬ ∃ Z : Fin 1 → TwoCoins → Mat 1 2, GridAdaptedL2 twoCoins twoCoinsFiltration 1 1 Z ∧
      ∀ i : Fin 1, increment twoCoinsProd i =ᵐ[twoCoins]
        fun x => Mat.mulVec (Z i x) (increment twoCoinsWalk i x) := by
  rintro ⟨Z, hZ, hrep⟩
  have hm : StronglyMeasurable[⊥] (Z 0) := by
    have h0 : StronglyMeasurable[twoCoinsFiltration (gridTime 1 1 0)] (Z 0) := (hZ 0).1
    rwa [twoCoinsFiltration_gridTime_zero] at h0
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.1 hm
  have h := twoCoins_ae_iff.1 (hrep 0)
  have h1 := congrArg (fun v : Vec 1 => v 0) (h (true, true))
  have h2 := congrArg (fun v : Vec 1 => v 0) (h (false, false))
  simp [increment, twoCoinsProd, Mat.mulVec_apply, Fin.sum_univ_two, hc] at h1 h2
  linarith

end MVFBSDE
