/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PathRegularity.LagAverage

/-!
# The conditional time average against an adapted value

For an Itô integrand `Z` on `[0, T]` and a value `η ∈ L²(𝓕_{t_j})`, the conditional time average
`Z̄_j = τ_N⁻¹ 𝔼_j[∫_{t_j}^{t_{j+1}} Z_s ds]` is as good as `η` up to a factor `4`:
`𝔼 ∫_{t_j}^{t_{j+1}} |Z_t - Z̄_j|² dt ≤ 4 𝔼 ∫_{t_j}^{t_{j+1}} |Z_t - η|² dt`.
The conditional expectation is a contraction of `L²`, and the time average over the cell is
controlled by the integral of the square.

* `ae_integrableOn_itoIntegrand`: almost every path of `Z` is integrable on `[0, T]`.
* `lintegral_cell_sub_zBar_le`: the bound.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE.PathReg

open MVFBSDE.ItoStep

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0} {m d : ℕ}

omit [IsProbabilityMeasure P] in
/-- Almost every path of an Itô integrand, extended by zero, is square integrable on `[0, T]`. -/
lemma ae_lintegral_extendByZero_lt_top {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {Z : ℝ → Ω → E}
    (hZm : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1)
    (hZq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z s ω‖ₑ ^ 2 ∂volume ∂P < ∞) :
    ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Z s ω‖ₑ ^ 2 < ∞ := by
  have hm : Measurable fun ω => ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Z s ω‖ₑ ^ 2 :=
    (hZm.enorm.pow_const 2).lintegral_prod_right'
  have heq : ∀ ω, ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Z s ω‖ₑ ^ 2
      = ∫⁻ s in Set.Icc 0 T, ‖Z s ω‖ₑ ^ 2 := fun ω =>
    setLIntegral_congr_fun measurableSet_Icc fun s hs => by
      simp [extendByZero, Set.indicator_of_mem hs]
  refine ae_lt_top hm ?_
  simp_rw [heq]
  exact hZq.ne

omit [IsProbabilityMeasure P] in
/-- Almost every path of an Itô integrand is integrable on `[0, T]`. -/
lemma ae_integrableOn_itoIntegrand {T : ℝ} {Z : ℝ → Ω → Mat m d}
    (hZ : IsItoIntegrand P 𝓕 T Z) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s => extendByZero T Z s ω) (Set.Icc 0 T) ∧
      IntegrableOn (fun s => Z s ω) (Set.Icc 0 T) := by
  filter_upwards [ae_lintegral_extendByZero_lt_top hZ.measurable hZ.sq_integrable] with ω hω
  have hsm : AEStronglyMeasurable (fun s => extendByZero T Z s ω)
      (volume.restrict (Set.Icc 0 T)) :=
    (hZ.measurable.comp measurable_prodMk_left).aestronglyMeasurable
  have hmem : MemLp (fun s => extendByZero T Z s ω) 2 (volume.restrict (Set.Icc 0 T)) := by
    refine ⟨hsm, ?_⟩
    have h := meanSq_eq_eLpNorm_sq (P := volume.restrict (Set.Icc (0 : ℝ) T))
      (fun s => extendByZero T Z s ω)
    have h' : meanSq (volume.restrict (Set.Icc (0 : ℝ) T)) (fun s => extendByZero T Z s ω)
        < ∞ := hω
    rw [h] at h'
    exact lt_of_le_of_ne le_top fun htop => by simp [htop] at h'
  have hi := hmem.integrable one_le_two
  refine ⟨hi, IntegrableOn.congr_fun (f := fun s => extendByZero T Z s ω) (s := Set.Icc 0 T) hi
    (fun s hs => ?_) measurableSet_Icc⟩
  simp [extendByZero, Set.indicator_of_mem hs]

/-- **The conditional time average against an adapted value.** For an Itô integrand `Z` on
`[0, T]`, a cell `[t_j, t_{j+1}]` of `π_N` and `η ∈ L²(𝓕_{t_j})`,
`𝔼 ∫_{t_j}^{t_{j+1}} |Z_t - Z̄_j|² dt ≤ 4 𝔼 ∫_{t_j}^{t_{j+1}} |Z_t - η|² dt`. -/
theorem lintegral_cell_sub_zBar_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {Z : ℝ → Ω → Mat m d} (hZ : IsItoIntegrand P 𝓕 T Z) (j : Fin N) {η : Ω → Mat m d}
    (hη : StronglyMeasurable[𝓕 (gridTime T N j)] η) (hη2 : MemLp η 2 P) :
    ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖Z t ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 ∂volume ∂P
      ≤ 4 * ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖Z t ω - η ω‖ₑ ^ 2 ∂volume ∂P := by
  set I := Set.Icc (gridTime T N j) (gridTime T N (j + 1)) with hI
  set τ := stepSize T N with hτ_def
  have hτ : 0 < τ := stepSize_pos' hT hN
  have hIT : I ⊆ Set.Icc 0 T := cell_subset hT j
  have h𝓖le : 𝓕 (gridTime T N j) ≤ m0 := 𝓕.le _
  have hηm : Measurable η := (hη.mono h𝓖le).measurable
  set A : Ω → Mat m d := fun ω' => ∫ s in I, Z s ω' with hA
  have hAe : A = fun ω' => ∫ s in I, extendByZero T Z s ω' := by
    funext ω'
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp [extendByZero, Set.indicator_of_mem (hIT hs)]
  have hAm : StronglyMeasurable A := by
    rw [hAe]
    exact (hZ.measurable.stronglyMeasurable).integral_prod_right'
      (f := fun p : Ω × ℝ => extendByZero T Z p.2 p.1)
  have hA2 : MemLp A 2 P := by
    refine memLp_of_meanSq_lt_top hAm.aestronglyMeasurable ?_
    have hpt : ∀ ω, ‖A ω‖ₑ ^ 2
        ≤ ENNReal.ofReal τ * ∫⁻ s in I, ‖extendByZero T Z s ω‖ₑ ^ 2 := by
      intro ω
      rw [hAe]
      refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
      have := sq_setLIntegral_le (volume.restrict I) (g := fun s => ‖extendByZero T Z s ω‖ₑ)
        (hZ.measurable.comp measurable_prodMk_left).enorm.aemeasurable
      rwa [Measure.restrict_apply_univ, volume_cell] at this
    calc meanSq P A ≤ ∫⁻ ω, ENNReal.ofReal τ *
          ∫⁻ s in I, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂volume ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal τ * ∫⁻ ω, ∫⁻ s in I, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂volume ∂P := by
          rw [lintegral_const_mul _ (hZ.measurable.enorm.pow_const 2).lintegral_prod_right']
      _ ≤ ENNReal.ofReal τ * ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z s ω‖ₑ ^ 2 ∂volume ∂P := by
          refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
          refine (lintegral_mono_set hIT).trans_eq ?_
          refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
          simp [extendByZero, Set.indicator_of_mem hs]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ.sq_integrable
  set a : Ω → Mat m d := τ⁻¹ • A with ha
  have ha2 : MemLp a 2 P := hA2.const_smul τ⁻¹
  -- the integrand on the cell, as a jointly measurable function
  set F : Ω → ℝ≥0∞ := fun ω => ∫⁻ t in I, ‖Z t ω - η ω‖ₑ ^ 2 with hF
  have hFe : F = fun ω => ∫⁻ t in I, ‖extendByZero T Z t ω - η ω‖ₑ ^ 2 := by
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp [extendByZero, Set.indicator_of_mem (hIT hs)]
  have hFm : Measurable F := by
    rw [hFe]
    exact ((hZ.measurable.sub (hηm.comp measurable_fst)).enorm.pow_const 2).lintegral_prod_right'
  -- step 1: split off `η`
  have hstep1 : ∀ ω, ∫⁻ t in I, ‖Z t ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2
      ≤ 2 * F ω + 2 * (ENNReal.ofReal τ * ‖η ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2) := by
    intro ω
    calc ∫⁻ t in I, ‖Z t ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2
        ≤ ∫⁻ t in I, (2 * ‖Z t ω - η ω‖ₑ ^ 2 + 2 * ‖η ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2) := by
          refine lintegral_mono fun t => ?_
          rw [show Z t ω - zBar P 𝓕 T N Z j ω = (Z t ω - η ω) + (η ω - zBar P 𝓕 T N Z j ω)
            by abel]
          exact enorm_add_sq_le _ _
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const, Measure.restrict_apply_univ, hI, volume_cell]
          ring
  -- step 2: the conditional expectation is a contraction
  have hzb : zBar P 𝓕 T N Z j =ᵐ[P] P[a | 𝓕 (gridTime T N j)] := by
    have h := condExp_smul (μ := P) (m := 𝓕 (gridTime T N j)) τ⁻¹ A
    filter_upwards [h] with ω hω
    rw [hω]
    rfl
  have hstep2 : meanSq P (fun ω => η ω - zBar P 𝓕 T N Z j ω)
      ≤ meanSq P (fun ω => η ω - a ω) := by
    have hce : (fun ω => η ω - zBar P 𝓕 T N Z j ω)
        =ᵐ[P] P[fun ω => η ω - a ω | 𝓕 (gridTime T N j)] := by
      have h1 := condExp_sub (m := 𝓕 (gridTime T N j)) (hη2.integrable one_le_two)
        (ha2.integrable one_le_two)
      have h2 : P[η | 𝓕 (gridTime T N j)] = η :=
        condExp_of_stronglyMeasurable h𝓖le hη (hη2.integrable one_le_two)
      filter_upwards [h1, hzb] with ω h1 h3
      change _ = P[η - a | 𝓕 (gridTime T N j)] ω
      rw [h1, Pi.sub_apply, h2, h3]
    rw [meanSq_congr_ae hce, meanSq_eq_eLpNorm_sq, meanSq_eq_eLpNorm_sq]
    gcongr
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  -- step 3: the average against `η`
  have hstep3 : ENNReal.ofReal τ * meanSq P (fun ω => η ω - a ω) ≤ ∫⁻ ω, F ω ∂P := by
    rw [meanSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_integrableOn_itoIntegrand hZ] with ω hω
    have hint : IntegrableOn (fun s => Z s ω) I := hω.2.mono_set hIT
    have heq : η ω - a ω = τ⁻¹ • ∫ s in I, (η ω - Z s ω) := by
      have hc : Integrable (fun _ : ℝ => η ω) (volume.restrict I) :=
        integrableOn_const (by rw [hI, volume_cell]; exact ENNReal.ofReal_ne_top)
      rw [integral_sub hc hint, setIntegral_const, Measure.real, hI, volume_cell,
        ENNReal.toReal_ofReal hτ.le, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
      rfl
    rw [heq]
    have hmeas : AEMeasurable (fun s => ‖η ω - Z s ω‖ₑ) (volume.restrict (cellSet T N j)) := by
      have hm : Measurable fun s => ‖η ω - extendByZero T Z s ω‖ₑ :=
        (measurable_const.sub (hZ.measurable.comp measurable_prodMk_left)).enorm
      refine hm.aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem (by exact measurableSet_Icc)] with s hs
      simp [extendByZero, Set.indicator_of_mem (hIT hs)]
    have h := ofReal_mul_enorm_avg_sq_le hT hN j hmeas
    refine h.trans_eq ?_
    refine setLIntegral_congr_fun (by exact measurableSet_Icc) fun s _ => ?_
    rw [← enorm_neg, neg_sub]
  calc ∫⁻ ω, ∫⁻ t in I, ‖Z t ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, (2 * F ω + 2 * (ENNReal.ofReal τ * ‖η ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2)) ∂P :=
        lintegral_mono hstep1
    _ = 2 * ∫⁻ ω, F ω ∂P + 2 * (ENNReal.ofReal τ *
          meanSq P (fun ω => η ω - zBar P 𝓕 T N Z j ω)) := by
        rw [lintegral_add_left (hFm.const_mul 2), lintegral_const_mul _ hFm,
          lintegral_const_mul' _ _ (by norm_num), meanSq,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * ∫⁻ ω, F ω ∂P + 2 * ∫⁻ ω, F ω ∂P := by
        gcongr
        exact (mul_le_mul_right hstep2 _).trans hstep3
    _ = _ := by rw [hF]; ring

end MVFBSDE.PathReg
