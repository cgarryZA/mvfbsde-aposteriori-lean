/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Equation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# A progressively measurable version of an adapted process

An adapted process `U` on `[0, T]` that is jointly measurable and square integrable has a
progressively measurable version: a process `V` with `V = U` for `dt ⊗ dP`-almost every `(t, ω)`
in `[0, T] × Ω`, which is an integrand of the Itô integral (`IsItoIntegrand`). The agreement is
`dt ⊗ dP`-almost everywhere, not at every fixed time.

The construction is the classical one by shifted grid evaluations: for a step `δ` and a shift
`s`, the process `t ↦ U_{s + δ ⌊(t - s) / δ⌋}` evaluates `U` at a time at most `t`, so it is
progressive; averaged over the shift `s ∈ [0, 1]` its `L²(dt ⊗ dP)` distance to `U` is bounded by
the `L²` modulus of continuity of translation, which tends to zero. One shift and a sequence of
steps along which the distances are summable give `dt ⊗ dP`-almost everywhere convergence, and
the pointwise limit is the version.

* `tendsto_lintegral_shift_sub`: continuity of translation in `L²(ℝ)`.
* `InM2.exists_isItoIntegrand_ae_eq`: the progressive version.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace ProgressiveVersion

variable {E : Type*} [NormedAddCommGroup E]

/-- The integral of the squared norm is the square of the `L²` seminorm. -/
lemma lintegral_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → E) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- A function of `[0, ∞]` tends to `0` when its square does. -/
lemma tendsto_zero_of_sq {ι : Type*} {l : Filter ι} {e : ι → ℝ≥0∞}
    (h : Tendsto (fun i => e i ^ 2) l (𝓝 0)) : Tendsto e l (𝓝 0) := by
  have hc : Continuous fun x : ℝ≥0∞ => x ^ ((1 : ℝ) / 2) := ENNReal.continuous_rpow_const
  have := (hc.tendsto 0).comp h
  simp only [Function.comp_def] at this
  convert this using 1
  · funext i
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · rw [ENNReal.zero_rpow_of_pos (by norm_num)]

/-- For a continuous compactly supported `g`, `∫ |g(t - h) - g(t)|² dt → 0` as `h → 0`. -/
lemma tendsto_lintegral_shift_sub_of_continuous {g : ℝ → E} (hc : Continuous g)
    (hs : HasCompactSupport g) :
    Tendsto (fun h : ℝ => ∫⁻ t, ‖g (t - h) - g t‖ₑ ^ 2) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hs.isCompact.isBounded
  have hsupp : ∀ x, g x ≠ 0 → |x| ≤ R := by
    intro x hx
    have := hR (subset_tsupport g hx)
    simpa [Metric.mem_closedBall, Real.dist_eq] using this
  set B : ℝ → ℝ≥0∞ := (Set.Icc (-(R + 1)) (R + 1)).indicator fun _ => ENNReal.ofReal (2 * C) ^ 2
  have hlim : ∫⁻ _t : ℝ, (0 : ℝ≥0∞) = 0 := lintegral_zero
  rw [← hlim]
  refine tendsto_lintegral_filter_of_dominated_convergence B ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun h =>
      (((ENNReal.continuous_pow 2).comp
        (((hc.comp (continuous_sub_right h)).sub hc).enorm)).measurable)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
    refine Eventually.of_forall fun t => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    by_cases ht : t ∈ Set.Icc (-(R + 1)) (R + 1)
    · simp only [B, Set.indicator_of_mem ht]
      gcongr
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖g (t - h) - g t‖ ≤ ‖g (t - h)‖ + ‖g t‖ := norm_sub_le _ _
        _ ≤ 2 * C := by linarith [hC (t - h), hC t]
    · have h1 : g t = 0 := by
        by_contra h1
        have := hsupp t h1
        exact ht ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have h2 : g (t - h) = 0 := by
        by_contra h2
        have := hsupp _ h2
        have habs : |t| ≤ |t - h| + |h| := by
          calc |t| = |(t - h) + h| := by ring_nf
            _ ≤ |t - h| + |h| := abs_add_le _ _
        exact ht ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simp [h1, h2]
  · simp only [B]
    rw [lintegral_indicator_const measurableSet_Icc]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (by simp)
  · refine Eventually.of_forall fun t => ?_
    have h1 : Tendsto (fun h : ℝ => g (t - h)) (𝓝 0) (𝓝 (g t)) := by
      have := (hc.tendsto (t - 0)).comp ((continuous_sub_left t).tendsto 0)
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun h : ℝ => ‖g (t - h) - g t‖ₑ ^ 2) (𝓝 0) (𝓝 (‖g t - g t‖ₑ ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp
        ((continuous_enorm.tendsto _).comp (h1.sub tendsto_const_nhds))
    rw [sub_self, enorm_zero, zero_pow two_ne_zero] at h2
    exact h2

variable [NormedSpace ℝ E]

/-- Continuity of translation in `L²(ℝ)`: `∫ |f(t - h) - f(t)|² dt → 0` as `h → 0`. -/
lemma tendsto_lintegral_shift_sub {f : ℝ → E} (hf : MemLp f 2) :
    Tendsto (fun h : ℝ => ∫⁻ t, ‖f (t - h) - f t‖ₑ ^ 2) (𝓝 0) (𝓝 0) := by
  suffices hs : Tendsto (fun h : ℝ => eLpNorm (fun t => f (t - h) - f t) 2 volume) (𝓝 0)
      (𝓝 0) by
    have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp hs
    rw [zero_pow two_ne_zero] at h2
    refine h2.congr fun h => ?_
    exact (lintegral_sq_eq_eLpNorm_sq _ _).symm
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨g, hgs, hfg, hgc, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ε := ε / 3)
      (ENNReal.div_pos_iff.2 ⟨hε.ne', by norm_num⟩).ne'
  have hmid := tendsto_zero_of_sq (l := 𝓝 (0 : ℝ))
    (e := fun h => eLpNorm (fun t => g (t - h) - g t) 2 volume)
      ((tendsto_lintegral_shift_sub_of_continuous hgc hgs).congr fun h =>
        lintegral_sq_eq_eLpNorm_sq _ _)
  rw [ENNReal.tendsto_nhds_zero] at hmid
  filter_upwards [hmid (ε / 3) (ENNReal.div_pos_iff.2 ⟨hε.ne', by norm_num⟩)] with h hh
  have hmp : MeasurePreserving (fun t : ℝ => t - h) volume volume := measurePreserving_sub_right _ h
  have hfm := hf.aestronglyMeasurable
  have hgm' := hgm.aestronglyMeasurable
  have hfh : AEStronglyMeasurable (fun t => f (t - h)) volume :=
    hfm.comp_measurePreserving hmp
  have hgh : AEStronglyMeasurable (fun t => g (t - h)) volume :=
    hgm'.comp_measurePreserving hmp
  have hsplit : (fun t => f (t - h) - f t) =
      (fun t => (f (t - h) - g (t - h)) + (g (t - h) - g t)) + fun t => g t - f t := by
    funext t; simp only [Pi.add_apply]; abel
  have hA : eLpNorm (fun t => f (t - h) - g (t - h)) 2 volume = eLpNorm (f - g) 2 volume :=
    (eLpNorm_comp_measurePreserving (p := 2) (hfm.sub hgm') hmp :)
  have hC : eLpNorm (fun t => g t - f t) 2 volume = eLpNorm (f - g) 2 volume := by
    exact (eLpNorm_sub_comm g f 2 volume :)
  calc eLpNorm (fun t => f (t - h) - f t) 2 volume
      ≤ eLpNorm (fun t => f (t - h) - g (t - h)) 2 volume
        + eLpNorm (fun t => g (t - h) - g t) 2 volume
        + eLpNorm (fun t => g t - f t) 2 volume := by
        rw [hsplit]
        refine (eLpNorm_add_le ((hfh.sub hgh).add (hgh.sub hgm')) (hgm'.sub hfm)
          (by norm_num)).trans ?_
        gcongr
        · exact eLpNorm_add_le (hfh.sub hgh) (hgh.sub hgm') (by norm_num)
        · exact le_rfl
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        rw [hA, hC]
        gcongr
    _ = ε := ENNReal.add_thirds ε

omit [NormedSpace ℝ E] in
/-- `|a - b|² ≤ 2 (|a|² + |b|²)` in `[0, ∞]`. -/
lemma enorm_sub_sq_le (a b : E) : ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  simp only [enorm_eq_nnnorm]
  have h : ‖a - b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ (by positivity) (nnnorm_sub_le a b) 2).trans add_sq_le
  exact_mod_cast h

/-- Continuity of translation in `L²(dP ⊗ dt)` in the time variable: for `F` square integrable on
`Ω × ℝ`, `𝔼 ∫ |F(ω, t - h) - F(ω, t)|² dt → 0` as `h → 0`. -/
lemma tendsto_lintegral_prod_shift_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] {F : Ω × ℝ → E} (hF : StronglyMeasurable F)
    (hsq : ∫⁻ ω, ∫⁻ t, ‖F (ω, t)‖ₑ ^ 2 ∂volume ∂P < ∞) :
    Tendsto (fun h : ℝ => ∫⁻ ω, ∫⁻ t, ‖F (ω, t - h) - F (ω, t)‖ₑ ^ 2 ∂volume ∂P) (𝓝 0)
      (𝓝 0) := by
  have hmeas : ∀ h : ℝ, Measurable fun p : Ω × ℝ => ‖F (p.1, p.2 - h) - F p‖ₑ ^ 2 := fun h =>
    (((hF.comp_measurable (measurable_fst.prodMk (measurable_snd.sub_const h))).sub
      hF).enorm).pow_const 2
  have hFm : Measurable fun p : Ω × ℝ => ‖F p‖ₑ ^ 2 := hF.enorm.pow_const 2
  have hlim : ∫⁻ _ω, (0 : ℝ≥0∞) ∂P = 0 := lintegral_zero
  rw [← hlim]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun ω => 4 * ∫⁻ t, ‖F (ω, t)‖ₑ ^ 2 ∂volume) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun h => (hmeas h).lintegral_prod_right'
  · refine Eventually.of_forall fun h => Eventually.of_forall fun ω => ?_
    calc ∫⁻ t, ‖F (ω, t - h) - F (ω, t)‖ₑ ^ 2 ∂volume
        ≤ ∫⁻ t, 2 * (‖F (ω, t - h)‖ₑ ^ 2 + ‖F (ω, t)‖ₑ ^ 2) ∂volume :=
          lintegral_mono fun t => enorm_sub_sq_le _ _
      _ = 2 * (∫⁻ t, ‖F (ω, t - h)‖ₑ ^ 2 ∂volume + ∫⁻ t, ‖F (ω, t)‖ₑ ^ 2 ∂volume) := by
          have hω : Measurable fun t => ‖F (ω, t)‖ₑ ^ 2 := hFm.comp measurable_prodMk_left
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ hω]
      _ = 4 * ∫⁻ t, ‖F (ω, t)‖ₑ ^ 2 ∂volume := by
          rw [lintegral_sub_right_eq_self (fun t => ‖F (ω, t)‖ₑ ^ 2) h, ← two_mul, ← mul_assoc]
          norm_num
  · rw [lintegral_const_mul _ hFm.lintegral_prod_right']
    exact ENNReal.mul_ne_top (by norm_num) hsq.ne
  · filter_upwards [ae_lt_top hFm.lintegral_prod_right' hsq.ne] with ω hω
    have hmem : MemLp (fun t => F (ω, t)) 2 volume := by
      refine ⟨(hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable, ?_⟩
      rw [lintegral_sq_eq_eLpNorm_sq volume (fun t => F (ω, t))] at hω
      refine lt_of_le_of_ne le_top fun htop => ?_
      rw [htop] at hω
      simp at hω
    exact tendsto_lintegral_shift_sub (f := fun t => F (ω, t)) hmem

/-- The grid evaluation time `t - δ {(t - s) / δ} = s + δ ⌊(t - s) / δ⌋`: the last point at or
before `t` of the grid `s + δ ℤ`. -/
def gridEval (δ s t : ℝ) : ℝ := t - δ * Int.fract ((t - s) / δ)

lemma gridEval_eq {δ : ℝ} (hδ : δ ≠ 0) (s t : ℝ) :
    gridEval δ s t = s + δ * ⌊(t - s) / δ⌋ := by
  unfold gridEval
  rw [Int.fract, mul_sub, mul_div_cancel₀ _ hδ]
  ring

lemma gridEval_le {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) : gridEval δ s t ≤ t :=
  sub_le_self _ (mul_nonneg hδ.le (Int.fract_nonneg _))

lemma sub_gridEval_lt {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) : t - gridEval δ s t < δ := by
  unfold gridEval
  rw [sub_sub_cancel]
  exact mul_lt_of_lt_one_right hδ (Int.fract_lt_one _)

lemma measurable_fract_mul (δ : ℝ) : Measurable fun u : ℝ => δ * Int.fract (u / δ) :=
  measurable_const.mul (measurable_id.div_const δ).fract

omit [NormedSpace ℝ E] in
/-- Averaged over the shift `s ∈ [0, 1]`, the `L²(dP ⊗ dt)` distance between `F` and its grid
evaluation `F(ω, s + δ ⌊(t - s) / δ⌋)` is at most `(T + 2) ε`, where `ε` bounds the translation
modulus of `F` on `[0, δ)` and `F` vanishes outside `[0, T]`. -/
lemma lintegral_gridEval_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {F : Ω × ℝ → E} (hF : StronglyMeasurable F) {T : ℝ}
    (hsupp : ∀ ω t, t ∉ Set.Icc 0 T → F (ω, t) = 0) {δ : ℝ} {ε : ℝ≥0∞} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : ∀ h : ℝ, 0 ≤ h → h < δ →
      ∫⁻ ω, ∫⁻ t, ‖F (ω, t - h) - F (ω, t)‖ₑ ^ 2 ∂volume ∂P ≤ ε) :
    ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ ω, ∫⁻ t, ‖F (ω, gridEval δ s t) - F (ω, t)‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (T + 2) * ε := by
  set φ : ℝ → ℝ := fun u => δ * Int.fract (u / δ) with hφdef
  have hφm : Measurable φ := measurable_fract_mul δ
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => mul_nonneg hδ.le (Int.fract_nonneg _)
  have hφδ : ∀ u, φ u < δ := fun u => mul_lt_of_lt_one_right hδ (Int.fract_lt_one _)
  set K : ℝ → Ω → ℝ → ℝ≥0∞ := fun u ω t => ‖F (ω, t - φ u) - F (ω, t)‖ₑ ^ 2 with hKdef
  have hK : Measurable fun q : ℝ × Ω × ℝ => K q.1 q.2.1 q.2.2 := by
    have h1 : Measurable fun q : ℝ × Ω × ℝ => (q.2.1, q.2.2 - φ q.1) :=
      (measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).sub (hφm.comp measurable_fst))
    have h2 : Measurable fun q : ℝ × Ω × ℝ => (q.2.1, q.2.2) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    exact (((hF.comp_measurable h1).sub (hF.comp_measurable h2)).enorm).pow_const 2
  set I : Set ℝ := Set.Icc (-1) (T + 1) with hIdef
  have hstep : ∀ ω t, ∫⁻ s in Set.Icc (0 : ℝ) 1, K (t - s) ω t ≤ ∫⁻ u in I, K u ω t := by
    intro ω t
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_sub_left_eq_self (fun u => I.indicator (fun u => K u ω t) u) t]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      by_cases hk : K (t - s) ω t = 0
      · rw [hk]; positivity
      have hmem : t - s ∈ I := by
        have hne : F (ω, t - φ (t - s)) ≠ 0 ∨ F (ω, t) ≠ 0 := by
          by_contra hc
          simp only [ne_eq, not_or, not_not] at hc
          apply hk
          simp [hKdef, hc.1, hc.2]
        have ht : 0 ≤ t ∧ t ≤ T + 1 := by
          rcases hne with h | h
          · have := not_imp_comm.1 (hsupp ω _) h
            constructor <;> linarith [this.1, this.2, hφ0 (t - s), hφδ (t - s)]
          · have := not_imp_comm.1 (hsupp ω _) h
            constructor <;> linarith [this.1, this.2]
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hs]; positivity
  have hgoal : ∀ s t ω, ‖F (ω, gridEval δ s t) - F (ω, t)‖ₑ ^ 2 = K (t - s) ω t :=
    fun _ _ _ => rfl
  simp_rw [hgoal]
  calc ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ ω, ∫⁻ t, K (t - s) ω t ∂volume ∂P
      = ∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ t, K (t - s) ω t) ∂P := by
        refine lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        have hm : Measurable fun q : (ℝ × Ω) × ℝ => K (q.2 - q.1.1) q.1.2 q.2 :=
          hK.comp ((measurable_snd.sub (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        exact hm.lintegral_prod_right'
    _ = ∫⁻ ω, (∫⁻ t, ∫⁻ s in Set.Icc (0 : ℝ) 1, K (t - s) ω t) ∂P := by
        refine lintegral_congr fun ω => lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        have hm : Measurable fun q : ℝ × ℝ => K (q.2 - q.1) ω q.2 :=
          hK.comp (f := fun q : ℝ × ℝ => (q.2 - q.1, ω, q.2))
            ((measurable_snd.sub measurable_fst).prodMk
              ((measurable_const (a := ω)).prodMk measurable_snd))
        exact hm
    _ ≤ ∫⁻ ω, (∫⁻ t, ∫⁻ u in I, K u ω t) ∂P :=
        lintegral_mono fun ω => lintegral_mono fun t => hstep ω t
    _ = ∫⁻ ω, (∫⁻ u in I, ∫⁻ t, K u ω t) ∂P := by
        refine lintegral_congr fun ω => lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        have hm : Measurable fun q : ℝ × ℝ => K q.2 ω q.1 :=
          hK.comp (f := fun q : ℝ × ℝ => (q.2, ω, q.1))
            (measurable_snd.prodMk ((measurable_const (a := ω)).prodMk measurable_fst))
        exact hm
    _ = ∫⁻ u in I, (∫⁻ ω, ∫⁻ t, K u ω t ∂volume ∂P) := by
        refine lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        have hm : Measurable fun q : (Ω × ℝ) × ℝ => K q.1.2 q.1.1 q.2 :=
          hK.comp ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        exact hm.lintegral_prod_right'
    _ ≤ ∫⁻ _u in I, ε := lintegral_mono fun u => hε (φ u) (hφ0 u) (hφδ u)
    _ = ENNReal.ofReal (T + 2) * ε := by
        rw [setLIntegral_const, Real.volume_Icc, mul_comm]
        congr 2
        ring

lemma measurable_gridEval (δ : ℝ) : Measurable fun p : ℝ × ℝ => gridEval δ p.1 p.2 :=
  measurable_snd.sub (measurable_const.mul ((measurable_snd.sub measurable_fst).div_const δ).fract)

omit [NormedSpace ℝ E] in
/-- The grid evaluation of `F` restricted to times in `[0, t]` is measurable for `𝓜 ⊗ 𝓑` when
every section `F(·, r)` with `r ≤ t` is `𝓜`-measurable: it takes countably many values
`F(·, s + δ j)`, each on a Borel set of times. -/
lemma measurable_indicator_gridEval [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω × ℝ → E} {δ s t : ℝ} (hδ : 0 < δ)
    (hF : ∀ r ≤ t, Measurable fun ω => F (ω, r)) :
    Measurable fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun r => F (p.1, gridEval δ s r)) p.2 := by
  classical
  set Φ : Ω × ℤ → E := fun q => if s + δ * q.2 ≤ t then F (q.1, s + δ * q.2) else 0
  have hΦ : Measurable Φ := by
    refine measurable_from_prod_countable_left fun j => ?_
    by_cases hj : s + δ * j ≤ t
    · simp only [Φ, hj, if_true]
      exact hF _ hj
    · simp only [Φ, hj, if_false]
      exact measurable_const
  have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun r => F (p.1, gridEval δ s r)) p.2) =
      fun p => (Set.Icc 0 t).indicator (fun r => Φ (p.1, ⌊(r - s) / δ⌋)) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Set.Icc 0 t
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      have hle : s + δ * (⌊(p.2 - s) / δ⌋ : ℝ) ≤ t := by
        rw [← gridEval_eq hδ.ne']
        exact (gridEval_le hδ s p.2).trans hp.2
      simp only [Φ, hle, if_true, gridEval_eq hδ.ne']
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  rw [heq]
  have hm : Measurable fun p : Ω × ℝ => Φ (p.1, ⌊(p.2 - s) / δ⌋) :=
    hΦ.comp (measurable_fst.prodMk ((measurable_snd.sub_const s).div_const δ).floor)
  have hset : MeasurableSet (Prod.snd ⁻¹' Set.Icc (0 : ℝ) t : Set (Ω × ℝ)) :=
    measurable_snd measurableSet_Icc
  have heq2 : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun r => Φ (p.1, ⌊(r - s) / δ⌋)) p.2) =
      (Prod.snd ⁻¹' Set.Icc (0 : ℝ) t).indicator fun p => Φ (p.1, ⌊(p.2 - s) / δ⌋) := by
    funext p
    by_cases hp : p.2 ∈ Set.Icc 0 t
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem
        (show p ∈ (Prod.snd ⁻¹' Set.Icc (0 : ℝ) t : Set (Ω × ℝ)) from hp)]
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Set.Icc (0 : ℝ) t from hp)]
  rw [heq2]
  exact hm.indicator hset

end ProgressiveVersion

open ProgressiveVersion

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- An adapted, jointly measurable, square-integrable process on `[0, T]` (`U ∈ ℳ²`) has a
progressively measurable version: an integrand `V` of the Itô integral on `[0, T]` with `V = U`
for `dt ⊗ dP`-almost every `(t, ω) ∈ [0, T] × Ω`. -/
theorem InM2.exists_isItoIntegrand_ae_eq {P : Measure Ω} [SFinite P] {𝓕 : Filtration ℝ m0}
    {T : ℝ} {U : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) :
    ∃ V : ℝ → Ω → E, IsItoIntegrand P 𝓕 T V ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), V s ω = U s ω := by
  set F : Ω × ℝ → E := fun p => extendByZero T U p.2 p.1 with hFdef
  have hFm : StronglyMeasurable F := hU.measurable.stronglyMeasurable
  have hsupp : ∀ ω t, t ∉ Set.Icc 0 T → F (ω, t) = 0 := fun ω t ht => by
    simp [hFdef, extendByZero, Set.indicator_of_notMem ht]
  have hFsq : ∀ ω, ∫⁻ t, ‖F (ω, t)‖ₑ ^ 2 = ∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ 2 := by
    intro ω
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Icc 0 T
    · simp [hFdef, extendByZero, Set.indicator_of_mem ht]
    · simp [hFdef, extendByZero, Set.indicator_of_notMem ht]
  have hsq : ∫⁻ ω, ∫⁻ t, ‖F (ω, t)‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    simp_rw [hFsq]; exact hU.sq_integrable
  have hG := tendsto_lintegral_prod_shift_sub P hFm hsq
  have hstep : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h : ℝ, 0 ≤ h → h < δ →
      ∫⁻ ω, ∫⁻ t, ‖F (ω, t - h) - F (ω, t)‖ₑ ^ 2 ∂volume ∂P ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by norm_num) k
    obtain ⟨η, hη, hηG⟩ :=
      Metric.eventually_nhds_iff.1 ((ENNReal.tendsto_nhds_zero.1 hG) _ hpos)
    refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun h h0 hh => hηG ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact hh.trans_le (min_le_left _ _)
  choose δ hδ0 hδ1 hδG using hstep
  set a : ℕ → ℝ → ℝ≥0∞ := fun k s =>
    ∫⁻ ω, ∫⁻ t, ‖F (ω, gridEval (δ k) s t) - F (ω, t)‖ₑ ^ 2 ∂volume ∂P with hadef
  have hDm : ∀ k, Measurable fun q : (ℝ × Ω) × ℝ =>
      ‖F (q.1.2, gridEval (δ k) q.1.1 q.2) - F (q.1.2, q.2)‖ₑ ^ 2 := by
    intro k
    have h1 : Measurable fun q : (ℝ × Ω) × ℝ => (q.1.2, gridEval (δ k) q.1.1 q.2) :=
      (measurable_snd.comp measurable_fst).prodMk ((measurable_gridEval (δ k)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have h2 : Measurable fun q : (ℝ × Ω) × ℝ => (q.1.2, q.2) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact (((hFm.comp_measurable h1).sub (hFm.comp_measurable h2)).enorm).pow_const 2
  have ham : ∀ k, Measurable (a k) := by
    intro k
    have h1 : Measurable fun q : ℝ × Ω =>
        ∫⁻ t, ‖F (q.2, gridEval (δ k) q.1 t) - F (q.2, t)‖ₑ ^ 2 :=
      (hDm k).lintegral_prod_right'
    exact h1.lintegral_prod_right'
  have hsum : ∫⁻ s in Set.Icc (0 : ℝ) 1, ∑' k, a k s < ∞ := by
    rw [lintegral_tsum fun k => (ham k).aemeasurable]
    calc ∑' k, ∫⁻ s in Set.Icc (0 : ℝ) 1, a k s
        ≤ ∑' k : ℕ, ENNReal.ofReal (T + 2) * 2⁻¹ ^ k :=
          ENNReal.tsum_le_tsum fun k => lintegral_gridEval_le P hFm hsupp (hδ0 k) (hδ1 k)
            (hδG k)
      _ = ENNReal.ofReal (T + 2) * 2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∑' k, a k s < ∞ :=
    ae_lt_top (Measurable.tsum ham) hsum.ne
  have hne : (volume.restrict (Set.Icc (0 : ℝ) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]; norm_num
  haveI := ae_neBot.2 hne
  obtain ⟨s₀, hs₀⟩ := hae_s.exists
  set A : ℕ → Ω × ℝ → E := fun k p => F (p.1, gridEval (δ k) s₀ p.2) with hAdef
  have hAm : ∀ k, StronglyMeasurable (A k) := fun k =>
    hFm.comp_measurable (measurable_fst.prodMk ((measurable_gridEval (δ k)).comp
      (measurable_const.prodMk measurable_snd)))
  have hdm : ∀ k, Measurable fun p : Ω × ℝ => ‖A k p - F p‖ₑ ^ 2 := fun k =>
    (((hAm k).sub hFm).enorm).pow_const 2
  have hprod : ∫⁻ p, ∑' k, ‖A k p - F p‖ₑ ^ 2 ∂(P.prod volume) < ∞ := by
    rw [lintegral_tsum fun k => (hdm k).aemeasurable]
    have h1 : ∀ k, ∫⁻ p, ‖A k p - F p‖ₑ ^ 2 ∂(P.prod volume) = a k s₀ := fun k =>
      lintegral_prod _ (hdm k).aemeasurable
    simp_rw [h1]
    exact hs₀
  have hconv : ∀ᵐ p ∂(P.prod volume), Tendsto (fun k => A k p) atTop (𝓝 (F p)) := by
    filter_upwards [ae_lt_top (Measurable.tsum hdm) hprod.ne] with p hp
    have h2 := tendsto_zero_of_sq (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hp.ne)
    rw [tendsto_iff_edist_tendsto_0]
    simpa [edist_eq_enorm_sub] using h2
  set V : ℝ → Ω → E := fun t ω => limUnder atTop fun k => A k (ω, t) with hVdef
  have hVm : StronglyMeasurable fun p : Ω × ℝ => V p.2 p.1 := StronglyMeasurable.limUnder hAm
  have hV_eq : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), V s ω = U s ω := by
    have hVae : ∀ᵐ p ∂(P.prod volume), V p.2 p.1 = F p := hconv.mono fun p hp => hp.limUnder_eq
    filter_upwards [Measure.ae_ae_of_ae_prod hVae] with ω hω
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hω] with s hs hsI
    rw [hs]
    simp [hFdef, extendByZero, Set.indicator_of_mem hsI]
  refine ⟨V, ⟨?_, ?_, ?_⟩, hV_eq⟩
  · have heq : (fun p : Ω × ℝ => extendByZero T V p.2 p.1) =
        (Prod.snd ⁻¹' Set.Icc (0 : ℝ) T).indicator fun p => V p.2 p.1 := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc 0 T
      · rw [extendByZero, Set.indicator_of_mem hp, Set.indicator_of_mem
          (show p ∈ (Prod.snd ⁻¹' Set.Icc (0 : ℝ) T : Set (Ω × ℝ)) from hp)]
      · rw [extendByZero, Set.indicator_of_notMem hp, Set.indicator_of_notMem
          (show p ∉ (Prod.snd ⁻¹' Set.Icc (0 : ℝ) T : Set (Ω × ℝ)) from hp)]
    rw [heq]
    exact hVm.measurable.indicator (measurable_snd measurableSet_Icc)
  · intro t _
    have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => V s p.1) p.2) =
        fun p => limUnder atTop fun k => (Set.Icc 0 t).indicator (fun r => A k (p.1, r)) p.2 := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc 0 t
      · simp only [Set.indicator_of_mem hp, hVdef]
      · simp only [Set.indicator_of_notMem hp]
        exact (tendsto_const_nhds.limUnder_eq).symm
    rw [heq]
    letI : MeasurableSpace Ω := 𝓕 t
    refine StronglyMeasurable.limUnder fun k => ?_
    refine Measurable.stronglyMeasurable
      (measurable_indicator_gridEval (F := F) (s := s₀) (t := t) (hδ0 k) fun r hr => ?_)
    by_cases hrT : r ∈ Set.Icc 0 T
    · have h1 : (fun ω => F (ω, r)) = U r := by
        funext ω; simp [hFdef, extendByZero, Set.indicator_of_mem hrT]
      rw [h1]
      exact ((hU.adapted r hrT).mono (𝓕.mono hr)).measurable
    · have h1 : (fun ω => F (ω, r)) = fun _ => 0 := by
        funext ω; exact hsupp ω r hrT
      rw [h1]
      exact measurable_const
  · calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hV_eq.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := hU.sq_integrable

end MVFBSDE
