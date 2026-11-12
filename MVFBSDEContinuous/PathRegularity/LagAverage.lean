/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.Solution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Averages over the preceding cell of the grid

For a function `f` on `[0, T]` and the grid `π_N`, the lagged average on the `k`-th cell
`[t_k, t_{k+1}]` is the average of `f` over the cell before it, `[t_{k-1}, t_k]` (and `0` on the
first cell). The squared `L²` distance of `f` from its lagged averages,
`D_N(f) = ∑_{k<N} ∫_{t_k}^{t_{k+1}} |f_t - lagAvg_k f|² dt`, is at most `4 ∫_0^T |f|²` and tends
to `0` as `N → ∞` for every `f ∈ L²(0, T)`: for continuous `f` by uniform continuity, and in
general by density of bounded continuous functions in `L²(0, T)`.

* `cellSet T N k` is `[t_k, t_{k+1}]`.
* `lagAvg T N f k` is the lagged average, `lagDefect T N f` is `D_N(f)`.
* `lagDefect_le`, `tendsto_lagDefect`: the bound and the convergence.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE.PathReg

open MVFBSDE.ItoStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The `k`-th closed cell `[t_k, t_{k+1}]` of the grid `π_N` of `[0, T]`. -/
def cellSet (T : ℝ) (N k : ℕ) : Set ℝ := Set.Icc (gridTime T N k) (gridTime T N (k + 1))

/-- The lagged average of `f` on the `k`-th cell: its average `τ_N⁻¹ ∫_{t_{k-1}}^{t_k} f` over
the preceding cell, and `0` on the first cell. -/
def lagAvg (T : ℝ) (N : ℕ) (f : ℝ → E) (k : ℕ) : E :=
  if k = 0 then 0 else (stepSize T N)⁻¹ • ∫ s in cellSet T N (k - 1), f s

/-- The squared distance `∑_{k<N} ∫_{t_k}^{t_{k+1}} |f_t - lagAvg_k f|² dt` of `f` from its
lagged averages. -/
def lagDefect (T : ℝ) (N : ℕ) (f : ℝ → E) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, ∫⁻ t in cellSet T N k, ‖f t - lagAvg T N f k‖ₑ ^ 2

lemma volume_cellSet (T : ℝ) (N k : ℕ) :
    volume (cellSet T N k) = ENNReal.ofReal (stepSize T N) := volume_cell T N k

lemma cellSet_subset {T : ℝ} (hT : 0 < T) {N k : ℕ} (hk : k < N) :
    cellSet T N k ⊆ Set.Icc 0 T :=
  Set.Icc_subset_Icc (gridTime_nonneg hT.le N k) (gridTime_le_T hT (by omega))

/-- The cells of the grid overlap only at their endpoints: the sum of the lower integrals over the
cells is at most the lower integral over `[0, T]`. -/
lemma sum_cellSet_le {T : ℝ} (hT : 0 < T) (N : ℕ) (F : ℝ → ℝ≥0∞) :
    ∑ k ∈ Finset.range N, ∫⁻ t in cellSet T N k, F t ≤ ∫⁻ t in Set.Icc 0 T, F t := by
  have hIoc : ∀ k, ∫⁻ t in cellSet T N k, F t
      = ∫⁻ t in Set.Ioc (gridTime T N k) (gridTime T N (k + 1)), F t := fun k => by
    rw [cellSet, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp_rw [hIoc]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      fun k => Set.Ioc (gridTime T N k) (gridTime T N (k + 1)) :=
    ((gridTime_mono hT.le N).pairwise_disjoint_on_Ioc_succ).set_pairwise _
  rw [← lintegral_biUnion_finset hdisj fun _ _ => measurableSet_Ioc]
  refine lintegral_mono_set ?_
  intro t ht
  simp only [Set.mem_iUnion, Finset.mem_range] at ht
  obtain ⟨k, hk, htk⟩ := ht
  exact cellSet_subset hT hk (Set.Ioc_subset_Icc_self htk)

omit [CompleteSpace E] in
/-- The average over a cell is controlled by the integral of the square:
`τ_N |τ_N⁻¹ ∫_{cell} f|² ≤ ∫_{cell} |f|²`. -/
lemma ofReal_mul_enorm_avg_sq_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {f : ℝ → E} (hf : AEMeasurable (fun t => ‖f t‖ₑ) (volume.restrict (cellSet T N k))) :
    ENNReal.ofReal (stepSize T N) * ‖(stepSize T N)⁻¹ • ∫ s in cellSet T N k, f s‖ₑ ^ 2
      ≤ ∫⁻ t in cellSet T N k, ‖f t‖ₑ ^ 2 := by
  have hτ : 0 < stepSize T N := stepSize_pos' hT hN
  have hCS := sq_setLIntegral_le (volume.restrict (cellSet T N k)) hf
  rw [Measure.restrict_apply_univ, volume_cellSet] at hCS
  have hsm : ‖(stepSize T N)⁻¹ • ∫ s in cellSet T N k, f s‖ₑ
      = ENNReal.ofReal (stepSize T N)⁻¹ * ‖∫ s in cellSet T N k, f s‖ₑ := by
    rw [enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hτ.le)]
  have hone : ENNReal.ofReal (stepSize T N) * ENNReal.ofReal (stepSize T N)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hτ.le, mul_inv_cancel₀ hτ.ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal (stepSize T N) * ‖(stepSize T N)⁻¹ • ∫ s in cellSet T N k, f s‖ₑ ^ 2
      ≤ ENNReal.ofReal (stepSize T N) * (ENNReal.ofReal (stepSize T N)⁻¹ ^ 2 *
          (∫⁻ t in cellSet T N k, ‖f t‖ₑ) ^ 2) := by
        rw [hsm, mul_pow]
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ ENNReal.ofReal (stepSize T N) * (ENNReal.ofReal (stepSize T N)⁻¹ ^ 2 *
          (ENNReal.ofReal (stepSize T N) * ∫⁻ t in cellSet T N k, ‖f t‖ₑ ^ 2)) := by
        gcongr
    _ = (ENNReal.ofReal (stepSize T N) * ENNReal.ofReal (stepSize T N)⁻¹) ^ 2
          * ∫⁻ t in cellSet T N k, ‖f t‖ₑ ^ 2 := by ring
    _ = _ := by rw [hone, one_pow, one_mul]

omit [CompleteSpace E] in
/-- **The bound.** `D_N(f) ≤ 4 ∫_0^T |f|²`. -/
lemma lagDefect_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T))) :
    lagDefect T N f ≤ 4 * ∫⁻ t in Set.Icc 0 T, ‖f t‖ₑ ^ 2 := by
  set A : ℕ → ℝ≥0∞ := fun k => ∫⁻ t in cellSet T N k, ‖f t‖ₑ ^ 2 with hA
  set B : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (stepSize T N) * ‖lagAvg T N f k‖ₑ ^ 2 with hB
  have hfk : ∀ k, k < N → AEMeasurable (fun t => ‖f t‖ₑ) (volume.restrict (cellSet T N k)) :=
    fun k hk => (hf.mono_measure (Measure.restrict_mono (cellSet_subset hT hk) le_rfl)).enorm
  have hterm : ∀ k, k < N → ∫⁻ t in cellSet T N k, ‖f t - lagAvg T N f k‖ₑ ^ 2
      ≤ 2 * A k + 2 * B k := by
    intro k hk
    calc ∫⁻ t in cellSet T N k, ‖f t - lagAvg T N f k‖ₑ ^ 2
        ≤ ∫⁻ t in cellSet T N k, (2 * ‖f t‖ₑ ^ 2 + 2 * ‖lagAvg T N f k‖ₑ ^ 2) := by
          refine lintegral_mono fun t => ?_
          rw [sub_eq_add_neg]
          refine (enorm_add_sq_le _ _).trans ?_
          rw [enorm_neg]
      _ = 2 * A k + 2 * B k := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const, Measure.restrict_apply_univ, volume_cellSet]
          simp only [hA, hB]
          ring
  have hB0 : B 0 = 0 := by simp [hB, lagAvg]
  have hBs : ∀ k, k + 1 < N → B (k + 1) ≤ A k := by
    intro k hk
    have := ofReal_mul_enorm_avg_sq_le hT hN k (hfk k (by omega))
    simpa [hB, hA, lagAvg] using this
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hsumB : ∑ k ∈ Finset.range (n + 1), B k ≤ ∑ k ∈ Finset.range (n + 1), A k := by
    rw [Finset.sum_range_succ', hB0, add_zero]
    calc ∑ k ∈ Finset.range n, B (k + 1) ≤ ∑ k ∈ Finset.range n, A k :=
          Finset.sum_le_sum fun k hk => hBs k (by simp at hk; omega)
      _ ≤ ∑ k ∈ Finset.range (n + 1), A k :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have hsumA : ∑ k ∈ Finset.range (n + 1), A k ≤ ∫⁻ t in Set.Icc 0 T, ‖f t‖ₑ ^ 2 :=
    sum_cellSet_le hT _ _
  calc lagDefect T (n + 1) f ≤ ∑ k ∈ Finset.range (n + 1), (2 * A k + 2 * B k) :=
        Finset.sum_le_sum fun k hk => hterm k (by simpa using hk)
    _ = 2 * ∑ k ∈ Finset.range (n + 1), A k + 2 * ∑ k ∈ Finset.range (n + 1), B k := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (∫⁻ t in Set.Icc 0 T, ‖f t‖ₑ ^ 2) + 2 * ∫⁻ t in Set.Icc 0 T, ‖f t‖ₑ ^ 2 :=
        add_le_add (mul_le_mul_right hsumA 2) (mul_le_mul_right (hsumB.trans hsumA) 2)
    _ = _ := by ring

/-- A sequence in `[0, ∞]` tends to `0` when it is eventually below every positive real. -/
lemma tendsto_zero_of_forall_ofReal {u : ℕ → ℝ≥0∞}
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ N in atTop, u N ≤ ENNReal.ofReal e) :
    Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, _, h0r, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  filter_upwards [h r (ENNReal.ofReal_pos.1 h0r)] with N hN
  exact hN.trans hrε.le

lemma tendsto_stepSize {T : ℝ} : Tendsto (fun N : ℕ => stepSize T N) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat T

/-- **Continuous functions.** For `f` continuous, `D_N(f) → 0`. -/
lemma tendsto_lagDefect_of_continuous {T : ℝ} (hT : 0 < T) {g : ℝ → E} (hg : Continuous g) :
    Tendsto (fun N => lagDefect T N g) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_ofReal fun e he => ?_
  have hK : IsCompact (Set.Icc 0 T) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  set η : ℝ := min 1 (e / (2 * (T + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηT : η ^ 2 * T ≤ e / 2 := by
    have h1 : η ^ 2 ≤ e / (2 * (T + 1)) := by
      nlinarith [min_le_right 1 (e / (2 * (T + 1)))]
    calc η ^ 2 * T ≤ e / (2 * (T + 1)) * T := by gcongr
      _ ≤ e / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) η hη0
  have hτ := tendsto_stepSize (T := T)
  have hev1 : ∀ᶠ N : ℕ in atTop, 2 * stepSize T N < δ := by
    have := (hτ.const_mul 2).eventually (gt_mem_nhds (a := δ) (by simpa using hδ))
    simpa using this
  have hev2 : ∀ᶠ N : ℕ in atTop, M ^ 2 * stepSize T N ≤ e / 2 := by
    have := (hτ.const_mul (M ^ 2)).eventually (ge_mem_nhds (a := e / 2) (by
      simpa using half_pos he))
    simpa using this
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with N h1 h2 hN
  have hτ0 : 0 < stepSize T N := stepSize_pos' hT hN
  have hvol : ∀ k, (volume (cellSet T N k)).toReal = stepSize T N := fun k => by
    rw [volume_cellSet, ENNReal.toReal_ofReal hτ0.le]
  -- the first cell
  have hfirst : ∫⁻ t in cellSet T N 0, ‖g t - lagAvg T N g 0‖ₑ ^ 2
      ≤ ENNReal.ofReal (M ^ 2 * stepSize T N) := by
    calc ∫⁻ t in cellSet T N 0, ‖g t - lagAvg T N g 0‖ₑ ^ 2
        ≤ ∫⁻ _t in cellSet T N 0, ENNReal.ofReal (M ^ 2) := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          rw [show lagAvg T N g 0 = 0 by simp [lagAvg], sub_zero, enorm_sq_eq_ofReal]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hM t (cellSet_subset hT (by omega) ht)
          nlinarith [norm_nonneg (g t)]
      _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, volume_cellSet,
            ← ENNReal.ofReal_mul (sq_nonneg _)]
  -- the later cells
  have hlater : ∀ k, k + 1 < N → ∫⁻ t in cellSet T N (k + 1),
      ‖g t - lagAvg T N g (k + 1)‖ₑ ^ 2 ≤ ENNReal.ofReal (η ^ 2 * stepSize T N) := by
    intro k hk
    have hint : IntegrableOn g (cellSet T N k) := hg.integrableOn_Icc
    have hpt : ∀ t ∈ cellSet T N (k + 1), ‖g t - lagAvg T N g (k + 1)‖ ≤ η := by
      intro t ht
      have heq : g t - lagAvg T N g (k + 1)
          = (stepSize T N)⁻¹ • ∫ s in cellSet T N k, (g t - g s) := by
        simp only [lagAvg, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k)]
        have hc : Integrable (fun _ : ℝ => g t) (volume.restrict (cellSet T N k)) :=
          integrableOn_const (by rw [volume_cellSet]; exact ENNReal.ofReal_ne_top)
        rw [integral_sub hc hint,
          setIntegral_const, Measure.real, hvol, smul_sub, smul_smul,
          inv_mul_cancel₀ hτ0.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτ0)]
      have hb : ‖∫ s in cellSet T N k, (g t - g s)‖ ≤ η * stepSize T N := by
        have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cellSet T N k)
          (f := fun s => g t - g s) (C := η) (by rw [volume_cellSet]; exact ENNReal.ofReal_lt_top)
          (fun s hs => by
            have hsT := cellSet_subset hT (by omega) hs
            have htT := cellSet_subset hT hk ht
            rw [← dist_eq_norm]
            refine (hδg t htT s hsT ?_).le
            rw [Real.dist_eq]
            have e1 := gridTime_succ_sub' T N k
            have e2 := gridTime_succ_sub' T N (k + 1)
            simp only [cellSet, Set.mem_Icc] at hs ht
            rw [abs_lt]
            constructor <;> linarith)
        rwa [Measure.real, hvol] at this
      calc (stepSize T N)⁻¹ * ‖∫ s in cellSet T N k, (g t - g s)‖
          ≤ (stepSize T N)⁻¹ * (η * stepSize T N) := by gcongr
        _ = η := by field_simp
    calc ∫⁻ t in cellSet T N (k + 1), ‖g t - lagAvg T N g (k + 1)‖ₑ ^ 2
        ≤ ∫⁻ _t in cellSet T N (k + 1), ENNReal.ofReal (η ^ 2) := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          rw [enorm_sq_eq_ofReal]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hpt t ht
          nlinarith [norm_nonneg (g t - lagAvg T N g (k + 1))]
      _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, volume_cellSet,
            ← ENNReal.ofReal_mul (sq_nonneg _)]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  unfold lagDefect
  rw [Finset.sum_range_succ']
  refine le_trans (add_le_add (Finset.sum_le_sum fun k hk => hlater k ?_) hfirst) ?_
  · simp at hk; omega
  calc ∑ _k ∈ Finset.range n, ENNReal.ofReal (η ^ 2 * stepSize T (n + 1))
        + ENNReal.ofReal (M ^ 2 * stepSize T (n + 1))
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := by
        gcongr
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ hηT)
          have hNτ : ((n + 1 : ℕ) : ℝ) * stepSize T (n + 1) = T := by
            simp only [stepSize]; field_simp
          have : (n : ℝ) * (η ^ 2 * stepSize T (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) *
              (η ^ 2 * stepSize T (n + 1)) := by
            gcongr; linarith
          calc (n : ℝ) * (η ^ 2 * stepSize T (n + 1)) ≤ _ := this
            _ = η ^ 2 * (((n + 1 : ℕ) : ℝ) * stepSize T (n + 1)) := by ring
            _ = η ^ 2 * T := by rw [hNτ]
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

omit [CompleteSpace E] in
lemma lagAvg_sub {T : ℝ} (hT : 0 < T) {N : ℕ} {f g : ℝ → E} (hf : IntegrableOn f (Set.Icc 0 T))
    (hg : IntegrableOn g (Set.Icc 0 T)) {k : ℕ} (hk : k < N) :
    lagAvg T N (f - g) k = lagAvg T N f k - lagAvg T N g k := by
  unfold lagAvg
  split_ifs with h
  · simp
  · have hsub := cellSet_subset hT (N := N) (k := k - 1) (by omega)
    rw [← smul_sub, ← integral_sub (hf.mono_set hsub) (hg.mono_set hsub)]
    rfl

omit [CompleteSpace E] in
/-- `D_N(f) ≤ 2 D_N(g) + 2 D_N(f - g)` for `f` integrable on `[0, T]` and `g` continuous. -/
lemma lagDefect_le_add {T : ℝ} (hT : 0 < T) {N : ℕ} {f g : ℝ → E}
    (hf : IntegrableOn f (Set.Icc 0 T)) (hg : Continuous g) :
    lagDefect T N f ≤ 2 * lagDefect T N g + 2 * lagDefect T N (f - g) := by
  unfold lagDefect
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k < N := by simpa using hk
  have hgI : IntegrableOn g (Set.Icc 0 T) := hg.integrableOn_Icc
  have hpt : ∀ t, f t - lagAvg T N f k
      = (g t - lagAvg T N g k) + ((f - g) t - lagAvg T N (f - g) k) := fun t => by
    rw [lagAvg_sub hT hf hgI hk', Pi.sub_apply]
    abel
  have hm : AEMeasurable (fun t => 2 * ‖g t - lagAvg T N g k‖ₑ ^ 2)
      (volume.restrict (cellSet T N k)) :=
    (((hg.sub continuous_const).aestronglyMeasurable.enorm).pow_const 2).const_mul 2
  calc ∫⁻ t in cellSet T N k, ‖f t - lagAvg T N f k‖ₑ ^ 2
      ≤ ∫⁻ t in cellSet T N k, (2 * ‖g t - lagAvg T N g k‖ₑ ^ 2
          + 2 * ‖(f - g) t - lagAvg T N (f - g) k‖ₑ ^ 2) :=
        lintegral_mono fun t => by rw [hpt t]; exact enorm_add_sq_le _ _
    _ = _ := by
        rw [lintegral_add_left' hm, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]

/-- **Convergence.** For `f ∈ L²(0, T)`, `D_N(f) → 0` as `N → ∞`. -/
theorem tendsto_lagDefect {T : ℝ} (hT : 0 < T) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf2 : ∫⁻ t in Set.Icc 0 T, ‖f t‖ₑ ^ 2 < ∞) :
    Tendsto (fun N => lagDefect T N f) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_ofReal fun e he => ?_
  set μ := volume.restrict (Set.Icc (0 : ℝ) T) with hμ
  have hmem : MemLp f 2 μ := by
    refine ⟨hf, ?_⟩
    have h := meanSq_eq_eLpNorm_sq (P := μ) f
    have h' : meanSq μ f < ∞ := hf2
    rw [h] at h'
    exact lt_of_le_of_ne le_top fun htop => by simp [htop] at h'
  have hfI : IntegrableOn f (Set.Icc 0 T) := hmem.integrable one_le_two
  set r : ℝ := Real.sqrt (e / 16) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  obtain ⟨g, hg, -⟩ := hmem.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr0).ne'
  have hfg : ∫⁻ t in Set.Icc 0 T, ‖(f - (g : ℝ → E)) t‖ₑ ^ 2 ≤ ENNReal.ofReal (e / 16) := by
    have h := meanSq_eq_eLpNorm_sq (P := μ) (f - (g : ℝ → E))
    change meanSq μ (f - (g : ℝ → E)) ≤ _
    rw [h]
    calc eLpNorm (f - (g : ℝ → E)) 2 μ ^ 2 ≤ ENNReal.ofReal r ^ 2 := by gcongr
      _ = ENNReal.ofReal (e / 16) := by
          rw [← ENNReal.ofReal_pow hr0.le, hr, Real.sq_sqrt (by positivity)]
  have hfgm : AEStronglyMeasurable (f - (g : ℝ → E)) μ :=
    hf.sub g.continuous.aestronglyMeasurable
  have hev := (tendsto_lagDefect_of_continuous hT g.continuous).eventually
    (Iic_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < e / 4)))
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  calc lagDefect T N f ≤ 2 * lagDefect T N g + 2 * lagDefect T N (f - (g : ℝ → E)) :=
        lagDefect_le_add hT hfI g.continuous
    _ ≤ 2 * ENNReal.ofReal (e / 4) + 2 * (4 * ENNReal.ofReal (e / 16)) := by
        gcongr
        exact (lagDefect_le hT hN1 hfgm).trans (by gcongr)
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1
        ring

end MVFBSDE.PathReg
