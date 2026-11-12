/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.ItoCell
import MVFBSDE.CondExp

/-!
# The Itô integral against its Euler sum on the grid

For a Brownian motion `W`, an integrand `h` and weights `v_j` that are `𝓕_{t_j}`-measurable and
square integrable on the uniform grid `π_N` of `[0, T]`,
`𝔼|∫_0^{t_{i+1}} h dW - ∑_{j ≤ i} v_j (W_{t_{j+1}} - W_{t_j})|²
≤ ∑_{j < N} 𝔼 ∫_{(t_j, t_{j+1}]} |h_s - v_j|² ds`:
the Euler sum is the Itô integral of the step process `∑_j v_j 1_{(t_j, t_{j+1}]}`, and the Itô
isometry applies to the difference.

* `lintegral_Icc_le_sum_Ioc`: a lower integral over `[0, T]` is at most the sum over the cells.
* `ito_sub_euler_sq_le`: the bound above.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

lemma stepSize_pos' {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) : 0 < stepSize T N :=
  div_pos hT (by exact_mod_cast hN)

lemma gridTime_lt_succ {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    gridTime T N k < gridTime T N (k + 1) := by
  have hτ : 0 < stepSize T N := stepSize_pos' hT hN
  simp only [gridTime]
  push_cast
  nlinarith

lemma gridTime_succ_sub' (T : ℝ) (N k : ℕ) :
    gridTime T N (k + 1) - gridTime T N k = stepSize T N := by
  simp only [gridTime]; push_cast; ring

lemma gridTime_nonneg {T : ℝ} (hT : 0 ≤ T) (N k : ℕ) : 0 ≤ gridTime T N k :=
  mul_nonneg k.cast_nonneg (stepSize_nonneg hT N)

/-- The cells `(t_j, t_{j+1}]`, `j < N`, cover `(0, T]`. -/
lemma mem_cell_of_mem_Ioc {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 T) :
    ∃ j : Fin N, s ∈ Set.Ioc (gridTime T N j) (gridTime T N (j + 1)) := by
  have hτ : 0 < stepSize T N := stepSize_pos' hT hN
  set k := ⌈s / stepSize T N⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by
    rw [hk]; exact (Nat.ceil_pos.2 (div_pos hs.1 hτ)).ne')
  have hkN : k ≤ N := by
    rw [hk, Nat.ceil_le]
    rw [div_le_iff₀ hτ]
    have : (N : ℝ) * stepSize T N = T := by
      simp only [stepSize]; field_simp
    linarith [hs.2]
  refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one (div_pos hs.1 hτ).le
    rw [← hk] at h1
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    simp only [gridTime, this]
    have := (lt_div_iff₀ hτ).1 (by linarith : (k : ℝ) - 1 < s / stepSize T N)
    linarith
  · have h2 : s / stepSize T N ≤ k := Nat.le_ceil _
    have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk1]; simp
    simp only [gridTime]
    push_cast
    rw [this]
    exact (div_le_iff₀ hτ).1 h2

/-- The cells `(t_j, t_{j+1}]` are pairwise disjoint. -/
lemma cell_eq_of_mem {T : ℝ} (hT : 0 < T) {N : ℕ} {j l : Fin N} {s : ℝ}
    (hj : s ∈ Set.Ioc (gridTime T N j) (gridTime T N (j + 1)))
    (hl : s ∈ Set.Ioc (gridTime T N l) (gridTime T N (l + 1))) : j = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : gridTime T N ((j : ℕ) + 1) ≤ gridTime T N l :=
      gridTime_mono hT.le N (by exact_mod_cast h)
    linarith [hj.2, hl.1]
  · have : gridTime T N ((l : ℕ) + 1) ≤ gridTime T N j :=
      gridTime_mono hT.le N (by exact_mod_cast h)
    linarith [hl.2, hj.1]

/-- A lower integral over `[0, T]` is at most the sum of the lower integrals over the cells. -/
lemma lintegral_Icc_le_sum_Ioc {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Icc (0 : ℝ) T, f s
      ≤ ∑ j : Fin N, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)), f s := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  calc ∫⁻ s in Set.Ioc (0 : ℝ) T, f s
      ≤ ∫⁻ s in ⋃ j : Fin N, Set.Ioc (gridTime T N j) (gridTime T N (j + 1)), f s :=
        lintegral_mono_set fun s hs => Set.mem_iUnion.2 (mem_cell_of_mem_Ioc hT hN hs)
    _ ≤ ∑' j : Fin N, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)), f s :=
        lintegral_iUnion_le _ _
    _ = _ := tsum_fintype _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The Itô integral against its Euler sum.** For `T > 0`, `N ≥ 1`, an integrand `h` and weights
`v_j ∈ L²(𝓕_{t_j})`, and `i < N`,
`𝔼|∫_0^{t_{i+1}} h dW - ∫_0^0 h dW - ∑_{j ≤ i} v_j (W_{t_{j+1}} - W_{t_j})|²
≤ ∑_{j < N} 𝔼 ∫_{(t_j, t_{j+1}]} |h_s - v_j|² ds`. -/
theorem ito_sub_euler_sq_le (W : BrownianMotion P) (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (h𝓕 : IsBrownianFiltration W 𝓕) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {h : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry h))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 h)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (v : Fin N → Ω → ℝ) (hva : ∀ j : Fin N, StronglyMeasurable[𝓕 (gridTime T N j)] (v j))
    (hv2 : ∀ j, MemLp (v j) 2 P) (i : Fin N) :
    ∫⁻ ω, (‖stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq (gridTime T N (i + 1)) ω
        - stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq 0 ω
        - ∑ j ∈ Finset.Iic i, v j ω * (W.W (gridTime T N (j + 1)) ω - W.W (gridTime T N j) ω)‖₊
          : ℝ≥0∞) ^ 2 ∂P
      ≤ ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
          (‖h ω s - v j ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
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
  have hcellval : ∀ (j : Fin N) ω s, s ∈ Set.Ioc (gridTime T N j) (gridTime T N (j + 1)) →
      ∑ l ∈ Finset.univ, c l ω s = v j ω := by
    intro j ω s hs
    rw [Finset.sum_eq_single j]
    · simp [hc, indIoc, Set.indicator_of_mem hs]
    · intro l _ hlj
      have : s ∉ Set.Ioc (gridTime T N l) (gridTime T N (l + 1)) := fun hl =>
        hlj (cell_eq_of_mem hT hl hs)
      simp [hc, indIoc, Set.indicator_of_notMem this]
    · simp
  have hmeasj : ∀ j : Fin N, Measurable fun ω => ∫⁻ s in Set.Ioc (gridTime T N j)
      (gridTime T N (j + 1)), (‖h ω s - ∑ l ∈ Finset.univ, c l ω s‖₊ : ℝ≥0∞) ^ 2 := fun j =>
    (((measurable_nnnorm.comp hDm).coe_nnreal_ennreal).pow_const 2).lintegral_prod_right'
  calc _ = ∫⁻ ω, (‖stochasticIntegralBrownian W 𝓕 h𝓕 _ hDm hDp hDq t ω‖₊ : ℝ≥0∞) ^ 2 ∂P :=
        lintegral_congr_ae (hres.mono fun ω hω =>
          congrArg (fun x : ℝ => (‖x‖₊ : ℝ≥0∞) ^ 2) hω)
    _ = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t,
          (‖h ω s - ∑ l ∈ Finset.univ, c l ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
        isometry_stochasticIntegralBrownian W 𝓕 h𝓕 _ hDm hDp hDq ht
    _ ≤ ∫⁻ ω, ∑ j : Fin N, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
          (‖h ω s - ∑ l ∈ Finset.univ, c l ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
        refine lintegral_mono fun ω => ?_
        exact (lintegral_mono_set (Set.Icc_subset_Icc le_rfl htT)).trans
          (lintegral_Icc_le_sum_Ioc hT hN _)
    _ = ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
          (‖h ω s - ∑ l ∈ Finset.univ, c l ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
        lintegral_finsetSum _ fun j _ => hmeasj j
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => lintegral_congr fun ω => ?_
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [hcellval j ω s hs]

end MVFBSDE.ItoStep
