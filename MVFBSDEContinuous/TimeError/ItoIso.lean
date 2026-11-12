/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.ItoMat
import LevyStochCalc.Brownian.CrossOrthogonalityLimit

/-!
# The matrix Itô isometry against the Euler sum

For an integrand `H` with values in `ℝ^{k×d}` on `[0, T]` and weights `V_j ∈ L²(𝓕_{t_j})` on the
uniform grid `π_N`,
`𝔼|∫_0^{t_{i+1}} H dW - ∫_0^0 H dW - ∑_{j ≤ i} V_j ΔW_j|²
≤ ∑_{j < N} 𝔼 ∫_{t_j}^{t_{j+1}} |H_s - V_j|² ds`,
with no factor depending on `d`: the residual of each entry `(a, l)` is the Itô integral against
`W^l` of one integrand (`ito_sub_euler_ae_eq`), and Itô integrals against distinct coordinates
of `W` are orthogonal in `L²`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The residual of the Itô integral against its Euler sum on the grid is, almost surely, the Itô
integral at `t_{i+1}` of one integrand. -/
theorem ito_sub_euler_ae_eq (W : BrownianMotion P) (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (h𝓕 : IsBrownianFiltration W 𝓕) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {h : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry h))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 h)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (v : Fin N → Ω → ℝ) (hva : ∀ j : Fin N, StronglyMeasurable[𝓕 (gridTime T N j)] (v j))
    (hv2 : ∀ j, MemLp (v j) 2 P) (i : Fin N) :
    ∃ (D : Ω → ℝ → ℝ) (hDm : Measurable (Function.uncurry D))
      (hDp : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 D)
      (hDq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖D ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤),
      (fun ω => stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq (gridTime T N (i + 1)) ω
        - stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq 0 ω
        - ∑ j ∈ Finset.Iic i, v j ω * (W.W (gridTime T N (j + 1)) ω - W.W (gridTime T N j) ω))
      =ᵐ[P] stochasticIntegralBrownian W 𝓕 h𝓕 D hDm hDp hDq (gridTime T N (i + 1)) := by
  classical
  set t := gridTime T N ((i : ℕ) + 1) with ht_def
  have ht : 0 < t := lt_of_le_of_lt (gridTime_nonneg hT.le N i) (gridTime_lt_succ hT hN i)
  have htT : t ≤ T := by
    have := gridTime_mono hT.le N (show (i : ℕ) + 1 ≤ N by omega)
    rwa [show gridTime T N N = T from by simp only [gridTime, stepSize]; field_simp] at this
  -- the cells
  set c : Fin N → Ω → ℝ → ℝ := fun j ω s =>
    v j ω * indIoc Ω (gridTime T N j) (gridTime T N (j + 1)) ω s with hc
  have hvm : ∀ j, Measurable (v j) := fun j =>
    (hva j).measurable.mono (𝓕.le _) le_rfl
  have hv2' : ∀ j, ∫⁻ ω, (‖v j ω‖₊ : ℝ≥0∞) ^ 2 ∂P < ∞ := by
    intro j
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num)
      (by norm_num) (hv2 j).2
    simpa [enorm_eq_nnnorm] using h
  have hcm : ∀ j, Measurable (Function.uncurry (c j)) := fun j =>
    ((hvm j).comp measurable_fst).mul (measurable_uncurry_indIoc _ _)
  have hcp : ∀ j, LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 (c j) := fun j =>
    progressivelyMeasurable_mul_indIoc' 𝓕 (hva j)
  have hcq : ∀ j, ∀ T', 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖c j ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
    intro j T' _
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s =>
      (show (‖c j ω s‖₊ : ℝ≥0∞) ^ 2 ≤ (‖v j ω‖₊ : ℝ≥0∞) ^ 2 from
        sq_nnnorm_le_of_abs_le (by
          rw [hc, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_indIoc_le_one _ _ ω s)))) ?_
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (hv2' j) ENNReal.ofReal_lt_top
  obtain ⟨hπm, hπp, hπq, hπ⟩ :=
    exists_stochasticIntegralBrownian_finsetSum W 𝓕 h𝓕 c hcm hcp hcq Finset.univ ht
  -- the difference
  have hDm : Measurable (Function.uncurry fun ω s => h ω s - ∑ j ∈ Finset.univ, c j ω s) :=
    hm.sub hπm
  have hDp : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕
      fun ω s => h ω s - ∑ j ∈ Finset.univ, c j ω s := hp.sub hπp
  have hDq := lintegral_energy_lt_top_of_bound (P := P)
    (K := fun ω s => h ω s - ∑ j ∈ Finset.univ, c j ω s)
    (fun ω s => sq_nnnorm_sub_le_two_mul _ _) hm hπm hq hπq
  have hsub := stochasticIntegralBrownian_sub W 𝓕 h𝓕 hm hπm hp hπp hq hπq hDm hDp hDq ht
  have hzero := stochasticIntegralBrownian_ae_zero_of_nonpos W 𝓕 h𝓕 h hm hp hq
    (le_refl (0 : ℝ))
  have hcells : ∀ j : Fin N, stochasticIntegralBrownian W 𝓕 h𝓕 (c j) (hcm j) (hcp j) (hcq j) t
      =ᵐ[P] fun ω => v j ω * (W.W (min (gridTime T N (j + 1)) t) ω
        - W.W (min (gridTime T N j) t) ω) := fun j =>
    ito_cell W 𝓕 h𝓕 (gridTime_nonneg hT.le N j) (gridTime_lt_succ hT hN j) (hva j) (hv2 j)
      (hcm j) (hcp j) (hcq j) ht
  have hsum : ∀ ω, ∑ j : Fin N, v j ω * (W.W (min (gridTime T N (j + 1)) t) ω
        - W.W (min (gridTime T N j) t) ω)
      = ∑ j ∈ Finset.Iic i, v j ω * (W.W (gridTime T N (j + 1)) ω - W.W (gridTime T N j) ω) := by
    intro ω
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i)) fun j _ hj => ?_]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hji : (j : ℕ) ≤ i := Fin.le_iff_val_le_val.1 (Finset.mem_Iic.1 hj)
      rw [min_eq_left (gridTime_mono hT.le N (by omega)),
        min_eq_left (gridTime_mono hT.le N (by omega))]
    · have hji : (i : ℕ) < j := by
        simp only [Finset.mem_Iic, not_le] at hj; exact hj
      rw [min_eq_right (gridTime_mono hT.le N (by omega)),
        min_eq_right (gridTime_mono hT.le N (by omega)), sub_self, mul_zero]
  have hres : (fun ω => stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq (gridTime T N (i + 1)) ω
        - stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq 0 ω
        - ∑ j ∈ Finset.Iic i, v j ω * (W.W (gridTime T N (j + 1)) ω - W.W (gridTime T N j) ω))
      =ᵐ[P] stochasticIntegralBrownian W 𝓕 h𝓕 _ hDm hDp hDq t := by
    filter_upwards [hsub, hzero, hπ, ae_all_iff.2 hcells] with ω h1 h2 h3 h4
    rw [h1, h3, ← hsum ω, Finset.sum_congr rfl fun j _ => h4 j]
    simp only [Pi.zero_apply] at h2
    rw [h2, sub_zero]
  exact ⟨_, hDm, hDp, hDq, hres⟩

omit [IsProbabilityMeasure P] in
/-- The second moment of a finite sum of pairwise orthogonal square-integrable real random
variables is the sum of their second moments. -/
lemma lintegral_sq_sum_of_orthogonal {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ)
    (hf : ∀ l, MemLp (f l) 2 P) (horth : ∀ l l', l ≠ l' → ∫ ω, f l ω * f l' ω ∂P = 0) :
    ∫⁻ ω, (‖∑ l, f l ω‖₊ : ℝ≥0∞) ^ 2 ∂P = ∑ l, ∫⁻ ω, (‖f l ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by
  classical
  have hprod : ∀ l l', Integrable (fun ω => f l ω * f l' ω) P := fun l l' =>
    (hf l).integrable_mul (hf l')
  have hsq : ∀ ω, (∑ l, f l ω) ^ 2 = ∑ l, ∑ l', f l ω * f l' ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  have hint : Integrable (fun ω => (∑ l, f l ω) ^ 2) P := by
    simp_rw [hsq]
    exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hprod l l'
  have hdiag : ∫ ω, (∑ l, f l ω) ^ 2 ∂P = ∑ l, ∫ ω, f l ω ^ 2 ∂P := by
    simp_rw [hsq]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hprod l l']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun l' _ => hprod l l', Finset.sum_eq_single l]
    · simp_rw [sq]
    · intro l' _ hl'
      exact horth l l' (Ne.symm hl')
    · simp
  simp_rw [sq_nnnorm_eq_ofReal_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg _), hdiag,
    ENNReal.ofReal_sum_of_nonneg fun l _ => integral_nonneg fun ω => sq_nonneg _]
  exact Finset.sum_congr rfl fun l _ =>
    ofReal_integral_eq_lintegral_ofReal (hf l).integrable_sq (ae_of_all _ fun ω => sq_nonneg _)

/-- **The matrix Itô isometry against the Euler sum.** The bound of `meanSq_ito_sub_euler_le`
without the factor `d`. -/
theorem meanSq_ito_sub_euler_le_iso {d k : ℕ} (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H)
    (V : Fin N → Ω → Mat k d)
    (hV : ∀ j : Fin N, StronglyMeasurable[S.filtration (gridTime T N j)] (V j))
    (hV2 : ∀ j, MemLp (V j) 2 P) (i : Fin N) :
    meanSq P (fun ω => S.itoIntegral hH (gridTime T N (i + 1)) ω - S.itoIntegral hH 0 ω
      - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω))
    ≤ ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖H s ω - V j ω‖ₑ ^ 2 ∂volume ∂P := by
  classical
  set t := gridTime T N ((i : ℕ) + 1) with ht_def
  have ht0 : 0 ≤ t := gridTime_nonneg hT.le N _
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
      = ∑ a, (‖∑ l, r a l ω‖₊ : ℝ≥0∞) ^ 2 := by
    intro ω
    rw [enorm_sq_eq_ofReal, EuclideanSpace.norm_sq_eq]
    simp only [hR, Real.norm_eq_abs, sq_abs, sq_nnnorm_eq_ofReal_sq]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have hIm : ∀ a l u, Measurable (I a l u) := fun a l u =>
    ((stochasticIntegralBrownian_stronglyAdapted _ _ _ _ _ _ _ u).mono
      (S.filtration.le u)).measurable
  have hVm : ∀ j, Measurable (V j) := fun j => (hV j).measurable.mono (S.filtration.le _) le_rfl
  have hVe : ∀ j a l, Measurable fun ω => V j ω (a, l) := fun j a l =>
    (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp (hVm j)
  have hwm : ∀ l q, Measurable (w l q) := fun l q => (S.motion.W l).measurable_eval _
  have hr0 : ∀ a l, Measurable (r a l) := fun a l =>
    ((hIm a l t).sub (hIm a l 0)).sub (Finset.measurable_sum _ fun j _ =>
      (hVe j a l).mul ((hwm l _).sub (hwm l _)))
  -- each entry of the residual is an Itô integral against one coordinate
  have hrep : ∀ a l, ∃ (D : Ω → ℝ → ℝ) (hDm : Measurable (Function.uncurry D))
      (hDp : LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration D)
      (hDq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖D ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤),
      r a l =ᵐ[P] stochasticIntegralBrownian (S.motion.W l) S.filtration
        (S.isBrownianFiltration l) D hDm hDp hDq t := fun a l =>
    ito_sub_euler_ae_eq (S.motion.W l) S.filtration (S.isBrownianFiltration l) hT hN
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l)
      (fun j ω => V j ω (a, l))
      (fun j => (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        (hV j))
      (fun j => (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).comp_memLp' (hV2 j)) i
  have hmem : ∀ a l, MemLp (r a l) 2 P := by
    intro a l
    obtain ⟨D, hDm, hDp, hDq, he⟩ := hrep a l
    exact ((MeasureTheory.Lp.memLp _).ae_eq (stochasticIntegralBrownian_ae_eq (S.motion.W l)
      S.filtration (S.isBrownianFiltration l) D hDm hDp hDq t).symm).ae_eq he.symm
  have horth : ∀ a l l', l ≠ l' → ∫ ω, r a l ω * r a l' ω ∂P = 0 := by
    intro a l l' hll'
    obtain ⟨D, hDm, hDp, hDq, he⟩ := hrep a l
    obtain ⟨D', hDm', hDp', hDq', he'⟩ := hrep a l'
    refine (integral_congr_ae (he.mul he')).trans ?_
    exact Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero S.motion hll'
      S.isBrownianFiltration hDm hDp hDq hDm' hDp' hDq' ht0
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
      = ∑ a, ∑ l, ∫⁻ ω, (‖r a l ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by
        unfold meanSq
        rw [lintegral_congr hpt, lintegral_finsetSum _ fun a _ =>
          (Finset.measurable_sum _ fun l _ => hr0 a l).nnnorm.coe_nnreal_ennreal.pow_const 2]
        exact Finset.sum_congr rfl fun a _ =>
          lintegral_sq_sum_of_orthogonal (r a) (hmem a) (horth a)
    _ ≤ ∑ a, ∑ l, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j)
          (gridTime T N (j + 1)), (‖extendByZero T H s ω (a, l) - V j ω (a, l)‖₊ : ℝ≥0∞) ^ 2
          ∂volume ∂P := by
        gcongr with a _ l _
        exact hr a l
    _ = ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j)
          (gridTime T N (j + 1)), ∑ a, ∑ l,
            (‖extendByZero T H s ω (a, l) - V j ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
        rw [sum_comm3]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact lintegral_sum_sum_swap (fun a l p =>
          (‖extendByZero T H p.2 p.1 (a, l) - V j p.1 (a, l)‖₊ : ℝ≥0∞) ^ 2) (hFm j)
    _ ≤ _ := Finset.sum_le_sum fun j _ => lintegral_mono fun ω => hcell j ω

end MVFBSDE.ItoStep
