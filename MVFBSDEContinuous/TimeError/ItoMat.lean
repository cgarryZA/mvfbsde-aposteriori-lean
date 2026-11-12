/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.ItoGrid
import MVFBSDEContinuous.Ito

/-!
# The matrix Itô integral against its Euler sum

For an integrand `H` with values in `ℝ^{k×d}` on `[0, T]` and weights `V_j ∈ L²(𝓕_{t_j})` on the
uniform grid `π_N`,
`𝔼|∫_0^{t_{i+1}} H dW - ∫_0^0 H dW - ∑_{j ≤ i} V_j ΔW_j|²
≤ d ∑_{j < N} 𝔼 ∫_{t_j}^{t_{j+1}} |H_s - V_j|² ds`,
from the scalar bound `ito_sub_euler_sq_le` row by row and coordinate by coordinate; the factor
`d` comes from the Cauchy–Schwarz inequality over the coordinates of `W`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma sum_comm3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (X : α → β → γ → M) : ∑ a, ∑ b, ∑ c, X a b c = ∑ c, ∑ a, ∑ b, X a b c := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma lintegral_sum_sum_swap {α β X Y : Type*} [Fintype α] [Fintype β] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (F : α → β → X × Y → ℝ≥0∞) (hF : ∀ a b, Measurable (F a b)) :
    ∑ a, ∑ b, ∫⁻ x, ∫⁻ y, F a b (x, y) ∂ν ∂μ = ∫⁻ x, ∫⁻ y, ∑ a, ∑ b, F a b (x, y) ∂ν ∂μ := by
  have hG : ∀ a b, Measurable fun x => ∫⁻ y, F a b (x, y) ∂ν := fun a b =>
    (hF a b).lintegral_prod_right'
  have hFs : ∀ x a b, Measurable fun y => F a b (x, y) := fun x a b =>
    (hF a b).comp measurable_prodMk_left
  rw [Finset.sum_congr rfl fun a _ => (lintegral_finsetSum _ fun b _ => hG a b).symm,
    ← lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun b _ => hG a b]
  refine lintegral_congr fun x => ?_
  rw [Finset.sum_congr rfl fun a _ => (lintegral_finsetSum _ fun b _ => hFs x a b).symm,
    ← lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun b _ => hFs x a b]

/-- **The matrix Itô integral against its Euler sum.** -/
theorem meanSq_ito_sub_euler_le {d k : ℕ} (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H)
    (V : Fin N → Ω → Mat k d)
    (hV : ∀ j : Fin N, StronglyMeasurable[S.filtration (gridTime T N j)] (V j))
    (hV2 : ∀ j, MemLp (V j) 2 P) (i : Fin N) :
    meanSq P (fun ω => S.itoIntegral hH (gridTime T N (i + 1)) ω - S.itoIntegral hH 0 ω
      - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω))
    ≤ (d : ℝ≥0∞) * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖H s ω - V j ω‖ₑ ^ 2 ∂volume ∂P := by
  classical
  set t := gridTime T N ((i : ℕ) + 1) with ht_def
  let I : Fin k → Fin d → ℝ → Ω → ℝ := fun a l u =>
    stochasticIntegralBrownian (S.motion.W l) S.filtration (S.isBrownianFiltration l)
      (fun ω s => extendByZero T H s ω (a, l)) (hH.measurable_entry a l)
      (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) u
  let w : Fin d → ℕ → Ω → ℝ := fun l q ω => (S.motion.W l).W (gridTime T N q) ω
  let r : Fin k → Fin d → Ω → ℝ := fun a l ω => I a l t ω - I a l 0 ω
    - ∑ j ∈ Finset.Iic i, V j ω (a, l) * (w l ((j : ℕ) + 1) ω - w l j ω)
  have hR : ∀ ω (a : Fin k), (S.itoIntegral hH t ω - S.itoIntegral hH 0 ω
      - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω)) a
      = ∑ l, r a l ω := by
    intro ω a
    have hI : ∀ u, S.itoIntegral hH u ω a = ∑ l, I a l u ω := fun u => rfl
    have hmv : ∀ j : Fin N, (Mat.mulVec (V j ω) (increment (S.gridW T N) j ω)) a
        = ∑ l, V j ω (a, l) * (w l ((j : ℕ) + 1) ω - w l j ω) := by
      intro j
      simp [Mat.mulVec, Mat.toMatrix, Matrix.mulVec, dotProduct, BrownianSetting.gridW, w]
    simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, hI, hmv]
    simp only [r, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have hpt : ∀ ω, ‖S.itoIntegral hH t ω - S.itoIntegral hH 0 ω
      - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω)‖ₑ ^ 2
      ≤ (d : ℝ≥0∞) * ∑ a, ∑ l, (‖r a l ω‖₊ : ℝ≥0∞) ^ 2 := by
    intro ω
    rw [enorm_sq_eq_ofReal, EuclideanSpace.norm_sq_eq]
    simp only [hR, Real.norm_eq_abs, sq_abs, sq_nnnorm_eq_ofReal_sq]
    have e : ∑ a, ∑ l, ENNReal.ofReal (r a l ω ^ 2)
        = ENNReal.ofReal (∑ a, ∑ l, r a l ω ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun a _ =>
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun a _ => ?_)
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun l => r a l ω)
    simpa using this
  have hIm : ∀ a l u, Measurable (I a l u) := fun a l u =>
    ((stochasticIntegralBrownian_stronglyAdapted _ _ _ _ _ _ _ u).mono
      (S.filtration.le u)).measurable
  have hVm : ∀ j, Measurable (V j) := fun j => (hV j).measurable.mono (S.filtration.le _) le_rfl
  have hVe : ∀ j a l, Measurable fun ω => V j ω (a, l) := fun j a l =>
    (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp (hVm j)
  have hwm : ∀ l q, Measurable (w l q) := fun l q => (S.motion.W l).measurable_eval _
  have hrm : ∀ a l, Measurable fun ω => (‖r a l ω‖₊ : ℝ≥0∞) ^ 2 := by
    intro a l
    refine (((hIm a l t).sub (hIm a l 0)).sub (Finset.measurable_sum _ fun j _ =>
      (hVe j a l).mul ((hwm l _).sub (hwm l _)))).nnnorm.coe_nnreal_ennreal.pow_const 2
  have hr : ∀ a l, ∫⁻ ω, (‖r a l ω‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
          (‖extendByZero T H s ω (a, l) - V j ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
    intro a l
    exact ito_sub_euler_sq_le (S.motion.W l) S.filtration (S.isBrownianFiltration l) hT hN
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l)
      (fun j ω => V j ω (a, l))
      (fun j => (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        (hV j))
      (fun j => (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).comp_memLp' (hV2 j)) i
  have hFm : ∀ (j : Fin N) a l, Measurable fun p : Ω × ℝ =>
      (‖extendByZero T H p.2 p.1 (a, l) - V j p.1 (a, l)‖₊ : ℝ≥0∞) ^ 2 := by
    intro j a l
    exact (((EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp
      hH.measurable).sub ((hVe j a l).comp measurable_fst)).nnnorm.coe_nnreal_ennreal.pow_const 2
  have hcell : ∀ (j : Fin N) ω, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
      ∑ a, ∑ l, (‖extendByZero T H s ω (a, l) - V j ω (a, l)‖₊ : ℝ≥0∞) ^ 2
      ≤ ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), ‖H s ω - V j ω‖ₑ ^ 2 := by
    intro j ω
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_))
      (lintegral_mono_set Set.Ioc_subset_Icc_self)
    have hs0 : s ∈ Set.Icc 0 T := by
      refine ⟨(gridTime_nonneg hT.le N j).trans hs.1.le, hs.2.trans ?_⟩
      have := gridTime_mono hT.le N (show (j : ℕ) + 1 ≤ N by omega)
      rwa [show gridTime T N N = T from by simp only [gridTime, stepSize]; field_simp] at this
    rw [enorm_sq_eq_ofReal, Mat.norm_sq_eq]
    simp only [extendByZero, Set.indicator_of_mem hs0, sq_nnnorm_eq_ofReal_sq, PiLp.sub_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  calc meanSq P (fun ω => S.itoIntegral hH t ω - S.itoIntegral hH 0 ω
        - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω))
      ≤ ∫⁻ ω, (d : ℝ≥0∞) * ∑ a, ∑ l, (‖r a l ω‖₊ : ℝ≥0∞) ^ 2 ∂P := lintegral_mono hpt
    _ = (d : ℝ≥0∞) * ∑ a, ∑ l, ∫⁻ ω, (‖r a l ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun a _ =>
          Finset.measurable_sum _ fun l _ => hrm a l), lintegral_finsetSum _ fun a _ =>
          Finset.measurable_sum _ fun l _ => hrm a l]
        congr 1
        exact Finset.sum_congr rfl fun a _ => lintegral_finsetSum _ fun l _ => hrm a l
    _ ≤ (d : ℝ≥0∞) * ∑ a, ∑ l, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j)
          (gridTime T N (j + 1)), (‖extendByZero T H s ω (a, l) - V j ω (a, l)‖₊ : ℝ≥0∞) ^ 2
          ∂volume ∂P := by
        gcongr with a _ l _
        exact hr a l
    _ = (d : ℝ≥0∞) * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j)
          (gridTime T N (j + 1)), ∑ a, ∑ l,
            (‖extendByZero T H s ω (a, l) - V j ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
        rw [sum_comm3]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        exact lintegral_sum_sum_swap (fun a l p =>
          (‖extendByZero T H p.2 p.1 (a, l) - V j p.1 (a, l)‖₊ : ℝ≥0∞) ^ 2) (hFm j)
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun j _ => lintegral_mono fun ω => hcell j ω) _

end MVFBSDE.ItoStep
