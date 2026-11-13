/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.ItoIso
import MVFBSDEContinuous.Examples5.LQGeneralTest
import LevyStochCalc.Brownian.PRPPerpBridge

/-!
# Identifying the control from increments

For an Itô integrand `Z` with values in `ℝ^{k×d}` and a row `a`, write `M = (∫ Z dW)_a`. If a
continuous deterministic `c : [0, T] → ℝ^d` satisfies, for `0 ≤ t ≤ u ≤ T`,
`𝔼|M_u - M_t - ∑_l c_l(u) (W^l_u - W^l_t)|² ≤ K (u - t) (G_u - G_t) + K (u - t)²` with `G`
monotone and finite, then `Z^{a l} = c_l` `dt ⊗ dP`-almost everywhere on `[0, T] × Ω`. On the
grid `π_N` the step process `c(t_{j+1})` on `(t_j, t_{j+1}]` is at `L²` distance at most
`O(N^{-1/2})` from `Z^a` (the Itô isometry against the Euler sum, and the orthogonality of
martingale increments), and at distance `o(1)` from `c` (uniform continuity).

* `ito_sub_euler_sq_ge`: the isometry against the Euler sum, as a lower bound on the residual.
* `integral_mul_increment_eq_zero_of_martingale`: orthogonality of a martingale increment to the
  past.
* `ae_eq_of_increment_bound`: the identification.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

/-- The sum of the lower integrals over the cells is at most the lower integral over `[0, T]`. -/
lemma sum_Ioc_le_lintegral_Icc {T : ℝ} (hT : 0 < T) {N : ℕ} (f : ℝ → ℝ≥0∞) :
    ∑ j : Fin N, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)), f s
      ≤ ∫⁻ s in Icc (0 : ℝ) T, f s := by
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin N)),
    ← lintegral_iUnion (fun j => measurableSet_Ioc) (fun j l hjl => by
    refine Set.disjoint_left.2 fun s hj hl => hjl (cell_eq_of_mem hT hj hl))]
  refine lintegral_mono_set ?_
  intro s hs
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
  refine ⟨(gridTime_nonneg hT.le N j).trans hj.1.le, hj.2.trans ?_⟩
  have := gridTime_mono hT.le N (show (j : ℕ) + 1 ≤ N by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos j).ne'
  rwa [show gridTime T N N = T from by simp only [gridTime, stepSize]; field_simp] at this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The Itô integral against its Euler sum, from below.** For `T > 0`, `N ≥ 1`, an integrand
`h` and weights `v_j ∈ L²(𝓕_{t_j})`,
`∑_{j < N} 𝔼 ∫_{(t_j, t_{j+1}]} |h_s - v_j|² ds
≤ 𝔼|∫_0^T h dW - ∫_0^0 h dW - ∑_{j < N} v_j (W_{t_{j+1}} - W_{t_j})|²`. -/
theorem ito_sub_euler_sq_ge (W : BrownianMotion P) (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (h𝓕 : IsBrownianFiltration W 𝓕) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {h : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry h))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 h)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (v : Fin N → Ω → ℝ) (hva : ∀ j : Fin N, StronglyMeasurable[𝓕 (gridTime T N j)] (v j))
    (hv2 : ∀ j, MemLp (v j) 2 P) :
    ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
          (‖h ω s - v j ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, (‖stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq T ω
        - stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq 0 ω
        - ∑ j : Fin N, v j ω * (W.W (gridTime T N (j + 1)) ω - W.W (gridTime T N j) ω)‖₊
          : ℝ≥0∞) ^ 2 ∂P := by
  classical
  have hNT : gridTime T N N = T := by simp only [gridTime, stepSize]; field_simp
  have hle : ∀ j : Fin N, gridTime T N ((j : ℕ) + 1) ≤ T := fun j => by
    have := gridTime_mono hT.le N (show (j : ℕ) + 1 ≤ N by omega)
    rwa [hNT] at this
  have hle' : ∀ j : Fin N, gridTime T N (j : ℕ) ≤ T := fun j => by
    have := gridTime_mono hT.le N (show (j : ℕ) ≤ N by omega)
    rwa [hNT] at this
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
    exists_stochasticIntegralBrownian_finsetSum W 𝓕 h𝓕 c hcm hcp hcq Finset.univ hT
  have hDm : Measurable (Function.uncurry fun ω s => h ω s - ∑ j ∈ Finset.univ, c j ω s) :=
    hm.sub hπm
  have hDp : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕
      fun ω s => h ω s - ∑ j ∈ Finset.univ, c j ω s := hp.sub hπp
  have hDq := lintegral_energy_lt_top_of_bound (P := P)
    (K := fun ω s => h ω s - ∑ j ∈ Finset.univ, c j ω s)
    (fun ω s => sq_nnnorm_sub_le_two_mul _ _) hm hπm hq hπq
  have hsub := stochasticIntegralBrownian_sub W 𝓕 h𝓕 hm hπm hp hπp hq hπq hDm hDp hDq hT
  have hzero := stochasticIntegralBrownian_ae_zero_of_nonpos W 𝓕 h𝓕 h hm hp hq
    (le_refl (0 : ℝ))
  have hcells : ∀ j : Fin N, stochasticIntegralBrownian W 𝓕 h𝓕 (c j) (hcm j) (hcp j) (hcq j) T
      =ᵐ[P] fun ω => v j ω * (W.W (min (gridTime T N (j + 1)) T) ω
        - W.W (min (gridTime T N j) T) ω) := fun j =>
    ito_cell W 𝓕 h𝓕 (gridTime_nonneg hT.le N j) (gridTime_lt_succ hT hN j) (hva j) (hv2 j)
      (hcm j) (hcp j) (hcq j) hT
  have hres : (fun ω => stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq T ω
        - stochasticIntegralBrownian W 𝓕 h𝓕 h hm hp hq 0 ω
        - ∑ j : Fin N, v j ω * (W.W (gridTime T N (j + 1)) ω - W.W (gridTime T N j) ω))
      =ᵐ[P] stochasticIntegralBrownian W 𝓕 h𝓕 _ hDm hDp hDq T := by
    filter_upwards [hsub, hzero, hπ, ae_all_iff.2 hcells] with ω h1 h2 h3 h4
    rw [h1, h3, Finset.sum_congr rfl fun j _ => h4 j]
    simp only [Pi.zero_apply] at h2
    rw [h2, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [min_eq_left (hle j), min_eq_left (hle' j)]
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
  refine ge_iff_le.1 ?_
  calc _ = ∫⁻ ω, (‖stochasticIntegralBrownian W 𝓕 h𝓕 _ hDm hDp hDq T ω‖₊ : ℝ≥0∞) ^ 2 ∂P :=
        lintegral_congr_ae (hres.mono fun ω hω =>
          congrArg (fun x : ℝ => (‖x‖₊ : ℝ≥0∞) ^ 2) hω)
    _ = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
          (‖h ω s - ∑ l ∈ Finset.univ, c l ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
        isometry_stochasticIntegralBrownian W 𝓕 h𝓕 _ hDm hDp hDq hT
    _ ≥ ∫⁻ ω, ∑ j : Fin N, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
          (‖h ω s - ∑ l ∈ Finset.univ, c l ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
        lintegral_mono fun ω => sum_Ioc_le_lintegral_Icc hT _
    _ = ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridTime T N j) (gridTime T N (j + 1)),
          (‖h ω s - ∑ l ∈ Finset.univ, c l ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
        lintegral_finsetSum _ fun j _ => hmeasj j
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => lintegral_congr fun ω => ?_
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [hcellval j ω s hs]


/-- The residual of row `a` of the Itô integral against an Euler sum with deterministic weights
`v_j ∈ ℝ^d`, from below. -/
theorem row_sub_euler_sq_ge {d k : ℕ} (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (a : Fin k)
    (v : Fin N → Fin d → ℝ) :
    ∑ l : Fin d, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)),
        (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, (‖S.itoIntegral hH T ω a - S.itoIntegral hH 0 ω a
        - ∑ j : Fin N, ∑ l : Fin d, v j l * ((S.motion.W l).W (gridTime T N (j + 1)) ω
          - (S.motion.W l).W (gridTime T N j) ω)‖₊ : ℝ≥0∞) ^ 2 ∂P := by
  classical
  let I : Fin d → ℝ → Ω → ℝ := fun l u =>
    stochasticIntegralBrownian (S.motion.W l) S.filtration (S.isBrownianFiltration l)
      (fun ω s => extendByZero T H s ω (a, l)) (hH.measurable_entry a l)
      (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) u
  let w : Fin d → ℕ → Ω → ℝ := fun l q ω => (S.motion.W l).W (gridTime T N q) ω
  let r : Fin d → Ω → ℝ := fun l ω => I l T ω - I l 0 ω
    - ∑ j : Fin N, v j l * (w l ((j : ℕ) + 1) ω - w l j ω)
  have hR : ∀ ω, S.itoIntegral hH T ω a - S.itoIntegral hH 0 ω a
      - ∑ j : Fin N, ∑ l : Fin d, v j l * ((S.motion.W l).W (gridTime T N (j + 1)) ω
          - (S.motion.W l).W (gridTime T N j) ω) = ∑ l, r l ω := by
    intro ω
    have hI : ∀ u, S.itoIntegral hH u ω a = ∑ l, I l u ω := fun u => rfl
    simp only [hI, r, w, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have hNT : gridTime T N N = T := by simp only [gridTime, stepSize]; field_simp
  set i₀ : Fin N := ⟨N - 1, by omega⟩
  have hi₀ : gridTime T N ((i₀ : ℕ) + 1) = T := by
    rw [show (i₀ : ℕ) + 1 = N by simp only [i₀]; omega, hNT]
  have hIic : Finset.Iic i₀ = Finset.univ :=
    Finset.eq_univ_of_forall fun j => Finset.mem_Iic.2 (Fin.le_iff_val_le_val.2 (by
      simp only [i₀]; omega))
  have hconst : ∀ l (j : Fin N), StronglyMeasurable[S.filtration (gridTime T N j)]
      (fun _ : Ω => v j l) := fun _ _ => stronglyMeasurable_const
  have hrep : ∀ l, ∃ (D : Ω → ℝ → ℝ) (hDm : Measurable (Function.uncurry D))
      (hDp : LevyStochCalc.Probability.ProgressivelyMeasurable S.filtration D)
      (hDq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖D ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤),
      r l =ᵐ[P] stochasticIntegralBrownian (S.motion.W l) S.filtration
        (S.isBrownianFiltration l) D hDm hDp hDq T := fun l => by
    obtain ⟨D, hDm, hDp, hDq, he⟩ := ito_sub_euler_ae_eq (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) hT hN (hH.measurable_entry a l) (hH.progressive_entry a l)
      (hH.lintegral_entry_lt_top a l) (fun j _ => v j l) (hconst l)
      (fun _ => memLp_const _) i₀
    rw [hi₀, hIic] at he
    exact ⟨D, hDm, hDp, hDq, he⟩
  have hmem : ∀ l, MemLp (r l) 2 P := by
    intro l
    obtain ⟨D, hDm, hDp, hDq, he⟩ := hrep l
    exact ((MeasureTheory.Lp.memLp _).ae_eq (stochasticIntegralBrownian_ae_eq (S.motion.W l)
      S.filtration (S.isBrownianFiltration l) D hDm hDp hDq T).symm).ae_eq he.symm
  have horth : ∀ l l', l ≠ l' → ∫ ω, r l ω * r l' ω ∂P = 0 := by
    intro l l' hll'
    obtain ⟨D, hDm, hDp, hDq, he⟩ := hrep l
    obtain ⟨D', hDm', hDp', hDq', he'⟩ := hrep l'
    refine (integral_congr_ae (he.mul he')).trans ?_
    exact Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero S.motion hll'
      S.isBrownianFiltration hDm hDp hDq hDm' hDp' hDq' hT.le
  rw [lintegral_congr fun ω => by rw [hR ω], lintegral_sq_sum_of_orthogonal r hmem horth]
  refine Finset.sum_le_sum fun l _ => ?_
  exact ito_sub_euler_sq_ge (S.motion.W l) S.filtration (S.isBrownianFiltration l) hT hN
    (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l)
    (fun j _ => v j l) (hconst l) (fun _ => memLp_const _)

/-- The residual of row `a` against an Euler sum with deterministic weights is the sum of its
increments over the cells, which are orthogonal. -/
theorem row_sub_euler_sq_eq {d k : ℕ} (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (a : Fin k)
    (v : Fin N → Fin d → ℝ) :
    ∫⁻ ω, (‖S.itoIntegral hH T ω a - S.itoIntegral hH 0 ω a
        - ∑ j : Fin N, ∑ l : Fin d, v j l * ((S.motion.W l).W (gridTime T N (j + 1)) ω
          - (S.motion.W l).W (gridTime T N j) ω)‖₊ : ℝ≥0∞) ^ 2 ∂P
      = ∑ j : Fin N, ∫⁻ ω, (‖S.itoIntegral hH (gridTime T N (j + 1)) ω a
        - S.itoIntegral hH (gridTime T N j) ω a
        - ∑ l : Fin d, v j l * ((S.motion.W l).W (gridTime T N (j + 1)) ω
          - (S.motion.W l).W (gridTime T N j) ω)‖₊ : ℝ≥0∞) ^ 2 ∂P := by
  classical
  let I : Fin d → ℝ → Ω → ℝ := fun l u =>
    stochasticIntegralBrownian (S.motion.W l) S.filtration (S.isBrownianFiltration l)
      (fun ω s => extendByZero T H s ω (a, l)) (hH.measurable_entry a l)
      (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) u
  have hI : ∀ u ω, S.itoIntegral hH u ω a = ∑ l, I l u ω := fun u ω => rfl
  let w : Fin d → ℝ → Ω → ℝ := fun l u ω => (S.motion.W l).W u ω
  let R : Fin N → Ω → ℝ := fun j ω => S.itoIntegral hH (gridTime T N (j + 1)) ω a
    - S.itoIntegral hH (gridTime T N j) ω a
    - ∑ l : Fin d, v j l * (w l (gridTime T N (j + 1)) ω - w l (gridTime T N j) ω)
  have hNT : gridTime T N N = T := by simp only [gridTime, stepSize]; field_simp
  have hsum : ∀ ω, ∑ j, R j ω = S.itoIntegral hH T ω a - S.itoIntegral hH 0 ω a
      - ∑ j : Fin N, ∑ l : Fin d, v j l * ((S.motion.W l).W (gridTime T N (j + 1)) ω
          - (S.motion.W l).W (gridTime T N j) ω) := by
    intro ω
    simp only [R, Finset.sum_sub_distrib]
    congr 1
    have := Finset.sum_range_sub (fun q : ℕ => S.itoIntegral hH (gridTime T N q) ω a) N
    rw [← Fin.sum_univ_eq_sum_range (fun q : ℕ => S.itoIntegral hH (gridTime T N (q + 1)) ω a
      - S.itoIntegral hH (gridTime T N q) ω a)] at this
    rw [Finset.sum_sub_distrib] at this
    rw [this, hNT]
    simp [gridTime]
  have hIm : ∀ l u, StronglyMeasurable[S.filtration u] (I l u) := fun l u =>
    stochasticIntegralBrownian_stronglyAdapted _ _ _ _ _ _ _ u
  have hwm : ∀ l u, StronglyMeasurable[S.filtration u] (w l u) := fun l u =>
    ((S.isBrownianFiltration l).measurable u).stronglyMeasurable
  have hRm : ∀ j : Fin N, ∀ q, gridTime T N (j + 1) ≤ q →
      StronglyMeasurable[S.filtration q] (R j) := by
    intro j q hq
    have hq' : gridTime T N j ≤ q :=
      (gridTime_mono hT.le N (Nat.le_succ _)).trans hq
    have e : R j = fun ω => ∑ l, I l (gridTime T N (j + 1)) ω - ∑ l, I l (gridTime T N j) ω
        - ∑ l : Fin d, v j l * (w l (gridTime T N (j + 1)) ω - w l (gridTime T N j) ω) := by
      funext ω; simp only [R, hI]
    rw [e]
    refine ((Finset.stronglyMeasurable_fun_sum _ fun l _ => (hIm l _).mono
      (S.filtration.mono hq)).sub (Finset.stronglyMeasurable_fun_sum _ fun l _ => (hIm l _).mono
      (S.filtration.mono hq'))).sub (Finset.stronglyMeasurable_fun_sum _ fun l _ =>
      stronglyMeasurable_const.mul (((hwm l _).mono (S.filtration.mono hq)).sub
        ((hwm l _).mono (S.filtration.mono hq'))))
  have hRmem : ∀ j, MemLp (R j) 2 P := by
    intro j
    have hle := gridTime_mono hT.le N (Nat.le_succ (j : ℕ))
    have e : R j = fun ω => ∑ l, I l (gridTime T N (j + 1)) ω - ∑ l, I l (gridTime T N j) ω
        - ∑ l : Fin d, v j l * (w l (gridTime T N (j + 1)) ω - w l (gridTime T N j) ω) := by
      funext ω; simp only [R, hI]
    rw [e]
    refine ((memLp_finsetSum _ fun l _ => stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _).sub
      (memLp_finsetSum _ fun l _ => stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _)).sub
      (memLp_finsetSum _ fun l _ => (Multidim.MultidimBrownianMotion.memLp_two_increment_of_le
        (S.motion.W l) (gridTime_nonneg hT.le N j) hle).const_mul _)
  have horth1 : ∀ j k : Fin N, j < k → ∫ ω, R j ω * R k ω ∂P = 0 := by
    intro j k hjk
    have hk : gridTime T N ((j : ℕ) + 1) ≤ gridTime T N k :=
      gridTime_mono hT.le N (by exact_mod_cast hjk)
    have hk1 := gridTime_lt_succ hT hN (k : ℕ)
    have hRj := hRm j _ hk
    have hRjm : Measurable (R j) := hRj.measurable.mono (S.filtration.le _) le_rfl
    have hterm : ∀ l, ∫ ω, R j ω * (I l (gridTime T N (k + 1)) ω - I l (gridTime T N k) ω
        - v k l * (w l (gridTime T N (k + 1)) ω - w l (gridTime T N k) ω)) ∂P = 0 := by
      intro l
      have h1 := LevyStochCalc.Brownian.Ito.integral_mul_increment_eq_zero (S.motion.W l)
        (S.isBrownianFiltration l) _ (hH.measurable_entry a l) (hH.progressive_entry a l)
        (hH.lintegral_entry_lt_top a l) (hRmem j) hRj.aestronglyMeasurable hk1.le
      have h2 := Multidim.MultidimBrownianMotion.integral_mul_increment_eq_zero (S.motion.W l)
        (S.isBrownianFiltration l) (gridTime_nonneg hT.le N k) hk1 hRj hRjm
      have hi1 : Integrable (fun ω => R j ω * (I l (gridTime T N (k + 1)) ω
          - I l (gridTime T N k) ω)) P :=
        (hRmem j).integrable_mul ((stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _).sub
          (stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _))
      have hi2 : Integrable (fun ω => R j ω * (w l (gridTime T N (k + 1)) ω
          - w l (gridTime T N k) ω)) P :=
        (hRmem j).integrable_mul (Multidim.MultidimBrownianMotion.memLp_two_increment_of_le
          (S.motion.W l) (gridTime_nonneg hT.le N k) hk1.le)
      have e : (fun ω => R j ω * (I l (gridTime T N (k + 1)) ω - I l (gridTime T N k) ω
          - v k l * (w l (gridTime T N (k + 1)) ω - w l (gridTime T N k) ω)))
          = fun ω => R j ω * (I l (gridTime T N (k + 1)) ω - I l (gridTime T N k) ω)
            - v k l * (R j ω * (w l (gridTime T N (k + 1)) ω - w l (gridTime T N k) ω)) := by
        funext ω; ring
      rw [e, integral_sub hi1 (hi2.const_mul _), integral_const_mul]
      simp only [I, w] at h1 h2 ⊢
      rw [h1, h2]; ring
    have e : (fun ω => R j ω * R k ω) = fun ω => ∑ l, R j ω * (I l (gridTime T N (k + 1)) ω
        - I l (gridTime T N k) ω - v k l * (w l (gridTime T N (k + 1)) ω
          - w l (gridTime T N k) ω)) := by
      funext ω
      simp only [R, hI, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [e, integral_finsetSum]
    · exact Finset.sum_eq_zero fun l _ => hterm l
    · intro l _
      exact (hRmem j).integrable_mul ((((stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _).sub
        (stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _))).sub
        ((Multidim.MultidimBrownianMotion.memLp_two_increment_of_le (S.motion.W l)
          (gridTime_nonneg hT.le N k) hk1.le).const_mul _))
  have horth : ∀ j k : Fin N, j ≠ k → ∫ ω, R j ω * R k ω ∂P = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact horth1 j k h
    · rw [← horth1 k j h]; congr 1; funext ω; ring
  rw [lintegral_congr fun ω => by rw [← hsum ω], lintegral_sq_sum_of_orthogonal R hRmem horth]

lemma sum_grid_telescope {T : ℝ} {N : ℕ} (hN : 1 ≤ N) (G : ℝ → ℝ) :
    ∑ j : Fin N, (G (gridTime T N (j + 1)) - G (gridTime T N j)) = G T - G 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun q => G (gridTime T N (q + 1)) - G (gridTime T N q)),
    Finset.sum_range_sub (fun q => G (gridTime T N q))]
  have hNT : gridTime T N N = T := by
    have : (N : ℝ) ≠ 0 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                             exact this.ne'
    simp only [gridTime, stepSize]; field_simp
  rw [hNT]
  simp [gridTime]

/-- **Identifying the control from increments.** If `c` is continuous on `[0, T]` and the
increments of row `a` of `∫ H dW` satisfy
`𝔼|M_u - M_t - ∑_l c_l(u) (W^l_u - W^l_t)|² ≤ K (u - t) (G_u - G_t) + K (u - t)²` for
`0 ≤ t ≤ u ≤ T`, with `G` monotone on `[0, T]`, then `H^{a l} = c_l`
`dt ⊗ dP`-almost everywhere on `[0, T] × Ω`. -/
theorem ae_eq_of_increment_bound {d k : ℕ} (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T)
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (a : Fin k)
    {c : ℝ → Fin d → ℝ} (hcm : Measurable c) (hc : ContinuousOn c (Icc 0 T)) {K : ℝ}
    (hK : 0 ≤ K) {G : ℝ → ℝ} (hG : MonotoneOn G (Icc 0 T))
    (hR : ∀ t u, 0 ≤ t → t ≤ u → u ≤ T → ∫⁻ ω, (‖S.itoIntegral hH u ω a
        - S.itoIntegral hH t ω a - ∑ l : Fin d, c u l * ((S.motion.W l).W u ω
          - (S.motion.W l).W t ω)‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ ENNReal.ofReal (K * (u - t) * (G u - G t) + K * (u - t) ^ 2)) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))), ∀ l, H p.2 p.1 (a, l) = c p.2 l := by
  classical
  set F : Ω × ℝ → ℝ≥0∞ := fun p => ∑ l : Fin d,
    (‖extendByZero T H p.2 p.1 (a, l) - c p.2 l‖₊ : ℝ≥0∞) ^ 2 with hFdef
  have hHe : ∀ l, Measurable fun p : Ω × ℝ => extendByZero T H p.2 p.1 (a, l) := fun l =>
    (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp hH.measurable
  have hce : ∀ l, Measurable fun p : Ω × ℝ => c p.2 l := fun l =>
    (measurable_pi_apply l).comp (hcm.comp measurable_snd)
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun l _ =>
    ((hHe l).sub (hce l)).nnnorm.coe_nnreal_ennreal.pow_const 2
  have hGT : G 0 ≤ G T := hG ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  -- the bound for each grid
  have hbound : ∀ (N : ℕ), 1 ≤ N → ∀ η : ℝ, 0 ≤ η →
      (∀ j : Fin N, ∀ s ∈ Ioc (gridTime T N j) (gridTime T N (j + 1)), ∀ l,
        |c (gridTime T N (j + 1)) l - c s l| ≤ η) →
      ∫⁻ p, F p ∂(P.prod (volume.restrict (Icc (0 : ℝ) T)))
        ≤ 2 * ENNReal.ofReal (K * stepSize T N * (G T - G 0) + K * T * stepSize T N)
          + 2 * ENNReal.ofReal (d * η ^ 2 * T) := by
    intro N hN η hη hcη
    set δ := stepSize T N
    have hδ : 0 < δ := stepSize_pos' hT hN
    have hNδ : (N : ℝ) * δ = T := by simp only [δ, stepSize]; field_simp
    set v : Fin N → Fin d → ℝ := fun j => c (gridTime T N (j + 1))
    have hcell_sub : ∀ j : Fin N, Ioc (gridTime T N j) (gridTime T N (j + 1)) ⊆ Icc 0 T := by
      intro j s hs
      refine ⟨(gridTime_nonneg hT.le N j).trans hs.1.le, hs.2.trans ?_⟩
      have := gridTime_mono hT.le N (show (j : ℕ) + 1 ≤ N by omega)
      rwa [show gridTime T N N = T from by simp only [gridTime, stepSize]; field_simp] at this
    -- the pointwise split
    have hsplit : ∀ (j : Fin N) ω, ∀ s ∈ Ioc (gridTime T N j) (gridTime T N (j + 1)),
        F (ω, s) ≤ 2 * ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
          + 2 * ENNReal.ofReal (d * η ^ 2) := by
      intro j ω s hs
      have h1 : ∀ l, (‖extendByZero T H s ω (a, l) - c s l‖₊ : ℝ≥0∞) ^ 2
          ≤ 2 * (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
            + 2 * ENNReal.ofReal (η ^ 2) := by
        intro l
        have := sq_nnnorm_sub_le_two_mul (extendByZero T H s ω (a, l) - v j l) (c s l - v j l)
        rw [show extendByZero T H s ω (a, l) - v j l - (c s l - v j l)
          = extendByZero T H s ω (a, l) - c s l by ring] at this
        refine this.trans ?_
        rw [mul_add]
        gcongr
        rw [sq_nnnorm_eq_ofReal_sq]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hcη j s hs l
        rw [abs_sub_comm] at this
        nlinarith [abs_nonneg (c s l - v j l), sq_abs (c s l - v j l)]
      calc F (ω, s) ≤ ∑ l : Fin d, (2 * (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
            + 2 * ENNReal.ofReal (η ^ 2)) := Finset.sum_le_sum fun l _ => h1 l
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast]
            ring
    have hA : ∀ j : Fin N, Measurable fun p : Ω × ℝ => ∑ l : Fin d,
        (‖extendByZero T H p.2 p.1 (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2 := fun j =>
      Finset.measurable_fun_sum _ fun l _ =>
        ((hHe l).sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const 2
    calc ∫⁻ p, F p ∂(P.prod (volume.restrict (Icc (0 : ℝ) T)))
        = ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, F (ω, s) ∂volume ∂P := lintegral_prod _ hFm.aemeasurable
      _ ≤ ∫⁻ ω, (∑ j : Fin N, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)), F (ω, s))
          ∂P := lintegral_mono fun ω => lintegral_Icc_le_sum_Ioc hT hN _
      _ ≤ ∫⁻ ω, (∑ j : Fin N, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)),
            (2 * ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
              + 2 * ENNReal.ofReal (d * η ^ 2))) ∂P := by
          refine lintegral_mono fun ω => Finset.sum_le_sum fun j _ => ?_
          exact setLIntegral_mono' measurableSet_Ioc fun s hs => hsplit j ω s hs
      _ = ∑ j : Fin N, (2 * (∫⁻ ω, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)),
            ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P)
          + 2 * ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ) := by
          have hmeas : ∀ j : Fin N, Measurable fun ω => ∫⁻ s in Ioc (gridTime T N j)
              (gridTime T N (j + 1)), ∑ l : Fin d,
                (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2 := fun j =>
            (hA j).lintegral_prod_right'
          rw [lintegral_finsetSum _ fun j _ => ?_]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hin : ∀ ω, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)),
                (2 * ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
                  + 2 * ENNReal.ofReal (d * η ^ 2))
                = 2 * (∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)), ∑ l : Fin d,
                    (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2)
                  + 2 * ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ := by
              intro ω
              rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
                setLIntegral_const, Real.volume_Ioc, gridTime_succ_sub']
            rw [lintegral_congr hin, lintegral_add_right _ measurable_const,
              lintegral_const_mul _ (hmeas j), lintegral_const, measure_univ, mul_one]
          · exact (((hA j).const_mul 2).add measurable_const).lintegral_prod_right'
              (ν := volume.restrict (Ioc (gridTime T N j) (gridTime T N (j + 1))))
      _ = 2 * (∑ l : Fin d, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Ioc (gridTime T N j)
            (gridTime T N (j + 1)), (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
              ∂volume ∂P)
          + 2 * ENNReal.ofReal (d * η ^ 2 * T) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          congr 1
          · congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← lintegral_finsetSum _ fun l _ => ?_]
            · refine lintegral_congr fun ω => ?_
              rw [lintegral_finsetSum]
              intro l _
              exact (((hHe l).sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const 2).comp
                measurable_prodMk_left
            · exact (((hHe l).sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const 2
                ).lintegral_prod_right'
          · have e : ENNReal.ofReal (d * η ^ 2 * T)
                = N * (ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ) := by
              rw [← hNδ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
              ring_nf
            rw [e]
            ring
      _ ≤ _ := by
          gcongr
          refine (row_sub_euler_sq_ge S hT hN hH a v).trans ?_
          rw [row_sub_euler_sq_eq S hT hN hH a v]
          calc ∑ j : Fin N, ∫⁻ ω, (‖S.itoIntegral hH (gridTime T N (j + 1)) ω a
                - S.itoIntegral hH (gridTime T N j) ω a
                - ∑ l : Fin d, v j l * ((S.motion.W l).W (gridTime T N (j + 1)) ω
                  - (S.motion.W l).W (gridTime T N j) ω)‖₊ : ℝ≥0∞) ^ 2 ∂P
              ≤ ∑ j : Fin N, ENNReal.ofReal (K * δ * (G (gridTime T N (j + 1))
                  - G (gridTime T N j)) + K * δ ^ 2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h := hR (gridTime T N j) (gridTime T N (j + 1)) (gridTime_nonneg hT.le N j)
                  (gridTime_lt_succ hT hN j).le
                  ((hcell_sub j ⟨gridTime_lt_succ hT hN j, le_rfl⟩).2)
                rwa [gridTime_succ_sub'] at h
            _ = ENNReal.ofReal (∑ j : Fin N, (K * δ * (G (gridTime T N (j + 1))
                  - G (gridTime T N j)) + K * δ ^ 2)) := by
                rw [ENNReal.ofReal_sum_of_nonneg]
                intro j _
                have hj0 := gridTime_nonneg hT.le N j
                have hj1 := (hcell_sub j ⟨gridTime_lt_succ hT hN j, le_rfl⟩)
                have := hG ⟨hj0, (gridTime_lt_succ hT hN j).le.trans hj1.2⟩ hj1
                  (gridTime_lt_succ hT hN j).le
                have : 0 ≤ G (gridTime T N (j + 1)) - G (gridTime T N j) := by linarith
                positivity
            _ = _ := by
                congr 1
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_grid_telescope hN,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hNδ]
                ring
  -- the integral of `F` vanishes
  have hQ : ∫⁻ p, F p ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
    rw [zero_add]
    have hε' : (0 : ℝ) < ε := hε
    set B : ℝ := 2 * K * (G T - G 0 + T) with hB
    have hB0 : 0 ≤ B := by have := hT.le; positivity
    set η : ℝ := Real.sqrt (ε / (4 * (d + 1) * T)) with hη
    have hη0 : 0 < η := Real.sqrt_pos.2 (by positivity)
    have hη2 : 2 * (d * η ^ 2 * T) ≤ ε / 2 := by
      rw [hη, Real.sq_sqrt (by positivity)]
      have hd : (d : ℝ) ≤ d + 1 := by linarith
      have : (d : ℝ) * (ε / (4 * (d + 1) * T)) * T ≤ ε / 4 := by
        rw [show (d : ℝ) * (ε / (4 * (d + 1) * T)) * T = d / (d + 1) * (ε / 4) by
          field_simp]
        have : (d : ℝ) / (d + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith
      linarith
    obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) η hη0
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ₀ + 2 * T * B / ε + 1)
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < N := by
        have : 0 ≤ T / δ₀ + 2 * T * B / ε := by positivity
        linarith
      exact_mod_cast this.le
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hδ : stepSize T N < δ₀ := by
      simp only [stepSize]
      rw [div_lt_iff₀ hNpos]
      have : T / δ₀ < N := by
        have : 0 ≤ 2 * T * B / ε + 1 := by positivity
        linarith
      rwa [div_lt_iff₀ hδ₀, mul_comm] at this
    have hδB : 2 * (K * stepSize T N * (G T - G 0) + K * T * stepSize T N) ≤ ε / 2 := by
      have e : 2 * (K * stepSize T N * (G T - G 0) + K * T * stepSize T N)
          = B * T / N := by simp only [hB, stepSize]; ring
      rw [e, div_le_iff₀ hNpos]
      have : 2 * T * B / ε < N := by
        have : 0 ≤ T / δ₀ + 1 := by positivity
        linarith
      rw [div_lt_iff₀ hε'] at this
      nlinarith
    have hcells : ∀ j : Fin N, ∀ s ∈ Ioc (gridTime T N j) (gridTime T N (j + 1)), ∀ l,
        |c (gridTime T N (j + 1)) l - c s l| ≤ η := by
      intro j s hs l
      have hj1 : gridTime T N ((j : ℕ) + 1) ≤ T := by
        have := gridTime_mono hT.le N (show (j : ℕ) + 1 ≤ N by omega)
        rwa [show gridTime T N N = T from by simp only [gridTime, stepSize]; field_simp] at this
      have hsI : s ∈ Icc 0 T := ⟨(gridTime_nonneg hT.le N j).trans hs.1.le, hs.2.trans hj1⟩
      have htI : gridTime T N ((j : ℕ) + 1) ∈ Icc 0 T :=
        ⟨gridTime_nonneg hT.le N _, hj1⟩
      have hdist : dist (gridTime T N ((j : ℕ) + 1)) s < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.2])]
        have := gridTime_succ_sub' T N j
        linarith [hs.1]
      have h := hunif _ htI _ hsI hdist
      have := dist_le_pi_dist (c (gridTime T N ((j : ℕ) + 1))) (c s) l
      rw [Real.dist_eq] at this
      linarith
    refine (hbound N hN1 η hη0.le hcells).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by
        have := hG ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
        have := stepSize_nonneg hT.le N
        have : 0 ≤ G T - G 0 := by linarith
        positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have hF0 := (lintegral_eq_zero_iff hFm).1 hQ
  filter_upwards [hF0, ae_snd_mem_Icc T] with p hp hpI l
  have h1 := (Finset.sum_eq_zero_iff.1 hp) l (Finset.mem_univ _)
  simp only [extendByZero, Set.indicator_of_mem hpI, pow_eq_zero_iff, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_eq_zero, nnnorm_eq_zero,
    sub_eq_zero] at h1
  exact h1

end MVFBSDE.ItoStep
