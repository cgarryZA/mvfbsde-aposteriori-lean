/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.ItoPullOut
import LevyStochCalc.Brownian.ItoFinsetSum
import LevyStochCalc.Brownian.ItoAlgebraAssociativity

/-!
# The Itô integral of a one-cell integrand with a square-integrable weight

For a Brownian motion `W`, times `0 ≤ a < b` and an `𝓕_a`-measurable square-integrable `V`, the
Itô integral of `V 1_{(a, b]}` up to `t > 0` is `V (W_{b ∧ t} - W_{a ∧ t})` almost surely.
LevyStochCalc proves this for bounded `V` (`mul_stochasticIntegralBrownian_indIoc`); the
unbounded case follows by clipping `V` to `[-k, k]` and Fatou's lemma.

* `clip k x` is `x` clipped to `[-k, k]`.
* `ito_cell` is the identity above.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

/-- The real number `x` clipped to `[-k, k]`. -/
def clip (k x : ℝ) : ℝ := max (-k) (min k x)

lemma continuous_clip (k : ℝ) : Continuous (clip k) := by
  unfold clip; fun_prop

lemma abs_clip_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |clip k x| ≤ k := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma abs_clip_sub_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |clip k x - x| ≤ |x| := by
  unfold clip
  rcases le_or_gt x (-k) with hx | hx
  · rw [min_eq_right (by linarith : x ≤ k), max_eq_left hx, abs_le, abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · rcases le_or_gt x k with hx' | hx'
    · rw [min_eq_right hx', max_eq_right hx.le]; simp
    · rw [min_eq_left hx'.le, max_eq_right (by linarith : -k ≤ k), abs_le,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
      constructor <;> linarith

lemma eventually_clip_eq (x : ℝ) : ∀ᶠ k : ℕ in atTop, clip (k : ℝ) x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with k hk
  have hxk : |x| ≤ k := hN.le.trans (by exact_mod_cast hk)
  rw [abs_le] at hxk
  unfold clip
  rw [min_eq_right hxk.2, max_eq_right hxk.1]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The integrand `V 1_{(a, b]}` is progressively measurable when `V` is `𝓕_a`-measurable. -/
lemma progressivelyMeasurable_mul_indIoc' (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) {a b : ℝ}
    {V : Ω → ℝ} (hVa : StronglyMeasurable[𝓕 a] V) :
    LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 fun ω s => V ω * indIoc Ω a b ω s := by
  intro t
  by_cases hta : t ≤ a
  · have h0 : (fun p : Ω × ℝ => (Set.Iic t).indicator
        (fun s => V p.1 * indIoc Ω a b p.1 s) p.2) = fun _ => 0 := by
      funext p
      by_cases hp : p.2 ∈ Set.Iic t
      · rw [Set.indicator_of_mem hp]
        have : p.2 ∉ Set.Ioc a b := fun h => absurd (lt_of_lt_of_le h.1 (le_trans hp hta))
          (lt_irrefl _)
        simp [indIoc, Set.indicator_of_notMem this]
      · rw [Set.indicator_of_notMem hp]
    rw [h0]
    exact stronglyMeasurable_const
  · push Not at hta
    have hV : Measurable[𝓕 t] V := (hVa.mono (𝓕.mono hta.le)).measurable
    have hm : Measurable[(𝓕 t).prod inferInstance] fun p : Ω × ℝ =>
        V p.1 * ((Set.Iic t).indicator (fun _ => (1 : ℝ)) p.2 *
          (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) p.2) :=
      (hV.comp measurable_fst).mul
        (((measurable_const.indicator measurableSet_Iic).comp measurable_snd).mul
          ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd))
    have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator
        (fun s => V p.1 * indIoc Ω a b p.1 s) p.2) = fun p : Ω × ℝ =>
        V p.1 * ((Set.Iic t).indicator (fun _ => (1 : ℝ)) p.2 *
          (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) p.2) := by
      funext p
      simp only [indIoc, Set.indicator_apply]
      split_ifs <;> simp
    rw [heq]
    exact hm.stronglyMeasurable

lemma abs_clip_le_abs {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |clip k x| ≤ |x| := by
  unfold clip
  rcases le_or_gt x (-k) with hx | hx
  · rw [min_eq_right (by linarith : x ≤ k), max_eq_left hx, abs_neg, abs_of_nonneg hk,
      abs_of_nonpos (by linarith : x ≤ 0)]
    linarith
  · rcases le_or_gt x k with hx' | hx'
    · rw [min_eq_right hx', max_eq_right hx.le]
    · rw [min_eq_left hx'.le, max_eq_right (by linarith : -k ≤ k), abs_of_nonneg hk,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
      linarith

lemma sq_nnnorm_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) :
    (‖x‖₊ : ℝ≥0∞) ^ 2 ≤ (‖y‖₊ : ℝ≥0∞) ^ 2 := by
  have : (‖x‖₊ : ℝ≥0∞) ≤ ‖y‖₊ := by
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact h
  gcongr

lemma abs_indIoc_le_one {Ω : Type*} [MeasurableSpace Ω] (a b : ℝ) (ω : Ω) (s : ℝ) :
    |indIoc Ω a b ω s| ≤ 1 := by
  unfold indIoc
  by_cases h : s ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]; norm_num

/-- **The Itô integral of `V 1_{(a, b]}`** for an `𝓕_a`-measurable square-integrable `V`:
`∫_0^t V 1_{(a, b]} dW = V (W_{b ∧ t} - W_{a ∧ t})` almost surely, for `t > 0`. -/
theorem ito_cell (W : BrownianMotion P) (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (h𝓕 : IsBrownianFiltration W 𝓕) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {V : Ω → ℝ}
    (hVa : StronglyMeasurable[𝓕 a] V) (hV2 : MemLp V 2 P)
    (hm : Measurable (Function.uncurry fun ω s => V ω * indIoc Ω a b ω s))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕
      fun ω s => V ω * indIoc Ω a b ω s)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖V ω * indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 < t) :
    stochasticIntegralBrownian W 𝓕 h𝓕 (fun ω s => V ω * indIoc Ω a b ω s) hm hp hq t
      =ᵐ[P] fun ω => V ω * (W.W (min b t) ω - W.W (min a t) ω) := by
  classical
  set I := stochasticIntegralBrownian W 𝓕 h𝓕 (fun ω s => V ω * indIoc Ω a b ω s) hm hp hq t
    with hI
  set Δ : Ω → ℝ := fun ω => W.W (min b t) ω - W.W (min a t) ω with hΔ
  have hVm : Measurable V := hVa.measurable.mono (𝓕.le a) le_rfl
  have hIm : Measurable I :=
    ((stochasticIntegralBrownian_stronglyAdapted W 𝓕 h𝓕 _ hm hp hq t).mono (𝓕.le t)).measurable
  have hΔm : Measurable Δ := (W.measurable_eval _).sub (W.measurable_eval _)
  -- clipped weights
  let Vk : ℕ → Ω → ℝ := fun k ω => clip (k : ℝ) (V ω)
  have hVkb : ∀ k, ∃ M : ℝ, ∀ ω, |Vk k ω| ≤ M := fun k =>
    ⟨k, fun ω => abs_clip_le k.cast_nonneg _⟩
  have hVkm : ∀ k, Measurable (Vk k) := fun k => (continuous_clip _).measurable.comp hVm
  have hVka : ∀ k, StronglyMeasurable[𝓕 a] (Vk k) := fun k =>
    (continuous_clip _).comp_stronglyMeasurable hVa
  have hind_m : Measurable (Function.uncurry (indIoc Ω a b)) := measurable_uncurry_indIoc a b
  have hind_p : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 (indIoc Ω a b) := by
    have h := progressivelyMeasurable_mul_indIoc' (Ω := Ω) 𝓕 (a := a) (b := b)
      (V := fun _ => (1 : ℝ)) stronglyMeasurable_const
    simpa using h
  have hind_q := lintegral_sq_indIoc_lt_top P a b
  have hmk : ∀ k, Measurable (Function.uncurry fun ω s => Vk k ω * indIoc Ω a b ω s) :=
    fun k => ((hVkm k).comp measurable_fst).mul hind_m
  have hpk : ∀ k, LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕
      fun ω s => Vk k ω * indIoc Ω a b ω s := fun k =>
    progressivelyMeasurable_mul_indIoc 𝓕 ha hab (hVkb k) (hVkm k) (hVka k)
  have hqk : ∀ k, ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖Vk k ω * indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
    intro k T hT
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => ?_) (hq T hT)
    refine sq_nnnorm_le_of_abs_le ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_clip_le_abs k.cast_nonneg _) (abs_nonneg _)
  -- the bounded case
  have hcell : ∀ k : ℕ,
      stochasticIntegralBrownian W 𝓕 h𝓕 (fun ω s => Vk k ω * indIoc Ω a b ω s) (hmk k) (hpk k)
        (hqk k) t =ᵐ[P] fun ω => Vk k ω * Δ ω := by
    intro k
    have hm1 : Measurable (Function.uncurry fun (_ : Ω) (_ : ℝ) => (1 : ℝ)) := measurable_const
    have hp1 : LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕
        fun (_ : Ω) (_ : ℝ) => (1 : ℝ) :=
      LevyStochCalc.Probability.progressivelyMeasurable_const 𝓕 1
    have hq1 : ∀ T, 0 < T → ∫⁻ _ω : Ω, ∫⁻ _s in Set.Icc (0 : ℝ) T,
        (‖(1 : ℝ)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
      intro T _; simp
    have e1 : (fun ω s => indIoc Ω a b ω s * (fun (_ : Ω) (_ : ℝ) => (1 : ℝ)) ω s)
        = indIoc Ω a b := by funext ω s; simp
    have e2 : (fun ω s => Vk k ω * indIoc Ω a b ω s * (fun (_ : Ω) (_ : ℝ) => (1 : ℝ)) ω s)
        = fun ω s => Vk k ω * indIoc Ω a b ω s := by funext ω s; simp
    have h := mul_stochasticIntegralBrownian_indIoc W 𝓕 h𝓕 ha hab (hVkb k) (hVkm k) (hVka k)
      (fun _ _ => (1 : ℝ)) hm1 hp1 hq1 (by simp only [mul_one]; exact hind_m)
      (by simp only [mul_one]; exact hind_p) (by simp only [mul_one]; exact hind_q)
      (by simp only [mul_one]; exact hmk k) (by simp only [mul_one]; exact hpk k)
      (by simp only [mul_one]; exact hqk k) ht
    rw [stochasticIntegralBrownian_congr_fun W 𝓕 h𝓕 e1 _ _ _ hind_m hind_p hind_q t,
      stochasticIntegralBrownian_congr_fun W 𝓕 h𝓕 e2 _ _ _ (hmk k) (hpk k) (hqk k) t] at h
    refine h.symm.trans ?_
    filter_upwards [stochasticIntegralBrownian_indIoc W 𝓕 h𝓕 ha hab hind_m hind_p hind_q ht.le]
      with ω hω
    rw [hω]
  -- convergence of the clipped integrals
  have hconv : Tendsto (fun k : ℕ => ∫⁻ ω, (‖Vk k ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2 ∂P) atTop
      (𝓝 0) := by
    have hms : ∀ k, Measurable (Function.uncurry fun ω s =>
        Vk k ω * indIoc Ω a b ω s - V ω * indIoc Ω a b ω s) := fun k => (hmk k).sub hm
    have hps : ∀ k, LevyStochCalc.Probability.ProgressivelyMeasurable 𝓕 fun ω s =>
        Vk k ω * indIoc Ω a b ω s - V ω * indIoc Ω a b ω s := fun k => (hpk k).sub hp
    have hpt : ∀ k ω s, (‖Vk k ω * indIoc Ω a b ω s - V ω * indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2
        ≤ (‖Vk k ω - V ω‖₊ : ℝ≥0∞) ^ 2 := by
      intro k ω s
      refine sq_nnnorm_le_of_abs_le ?_
      rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_indIoc_le_one a b ω s)
    have hpt' : ∀ k ω, (‖Vk k ω - V ω‖₊ : ℝ≥0∞) ^ 2 ≤ (‖V ω‖₊ : ℝ≥0∞) ^ 2 := fun k ω =>
      sq_nnnorm_le_of_abs_le (abs_clip_sub_le k.cast_nonneg _)
    have hV2' : ∫⁻ ω, (‖V ω‖₊ : ℝ≥0∞) ^ 2 ∂P < ∞ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num)
        (by norm_num) hV2.2
      simpa [enorm_eq_nnnorm] using h
    have hqs : ∀ k, ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        (‖Vk k ω * indIoc Ω a b ω s - V ω * indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
      intro k T hT
      refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s =>
        (hpt k ω s).trans (hpt' k ω)) ?_
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top hV2' ENNReal.ofReal_lt_top
    have hbound : ∀ k, ∫⁻ ω, (‖Vk k ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        ≤ ENNReal.ofReal t * ∫⁻ ω, (‖Vk k ω - V ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by
      intro k
      have hsub := stochasticIntegralBrownian_sub W 𝓕 h𝓕 (hmk k) hm (hpk k) hp (hqk k) hq
        (hms k) (hps k) (hqs k) ht
      have hiso := isometry_stochasticIntegralBrownian W 𝓕 h𝓕 _ (hms k) (hps k) (hqs k) ht
      calc ∫⁻ ω, (‖Vk k ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2 ∂P
          = ∫⁻ ω, (‖stochasticIntegralBrownian W 𝓕 h𝓕 _ (hms k) (hps k) (hqs k) t ω‖₊
              : ℝ≥0∞) ^ 2 ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hsub, hcell k] with ω h1 h2
            rw [h1, h2]
        _ = _ := hiso
        _ ≤ ∫⁻ ω, ∫⁻ _s in Set.Icc (0 : ℝ) t, (‖Vk k ω - V ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
            lintegral_mono fun ω => lintegral_mono fun s => hpt k ω s
        _ = _ := by
            simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    have hdct : Tendsto (fun k : ℕ => ∫⁻ ω, (‖Vk k ω - V ω‖₊ : ℝ≥0∞) ^ 2 ∂P) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence
        (μ := P) (F := fun (k : ℕ) ω => (‖Vk k ω - V ω‖₊ : ℝ≥0∞) ^ 2)
        (f := fun _ => 0) (fun ω => (‖V ω‖₊ : ℝ≥0∞) ^ 2)
        (fun k => (((hVkm k).sub hVm).nnnorm.coe_nnreal_ennreal).pow_const 2)
        (fun k => Eventually.of_forall fun ω => hpt' k ω) hV2'.ne
        (Eventually.of_forall fun ω => ?_)
      · simpa using h
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_clip_eq (V ω)] with k hk
        simp [Vk, hk]
    have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal t) hdct (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun k => zero_le) hbound
  -- Fatou
  have hfatou : ∫⁻ ω, (‖V ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2 ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : ∀ ω, Tendsto (fun k : ℕ => (‖Vk k ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2) atTop
        (𝓝 ((‖V ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2)) := by
      intro ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_clip_eq (V ω)] with k hk
      simp [Vk, hk]
    calc ∫⁻ ω, (‖V ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        = ∫⁻ ω, liminf (fun k : ℕ => (‖Vk k ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2) atTop ∂P :=
          lintegral_congr fun ω => ((hlim ω).liminf_eq).symm
      _ ≤ liminf (fun k : ℕ => ∫⁻ ω, (‖Vk k ω * Δ ω - I ω‖₊ : ℝ≥0∞) ^ 2 ∂P) atTop :=
          lintegral_liminf_le fun k =>
            ((((hVkm k).mul hΔm).sub hIm).nnnorm.coe_nnreal_ennreal).pow_const 2
      _ = 0 := hconv.liminf_eq
  have hae := (lintegral_eq_zero_iff
    ((((hVm.mul hΔm).sub hIm).nnnorm.coe_nnreal_ennreal).pow_const 2)).1 hfatou
  filter_upwards [hae] with ω hω
  have : (‖V ω * Δ ω - I ω‖₊ : ℝ≥0∞) = 0 := by
    simpa using hω
  have h2 : V ω * Δ ω - I ω = 0 := by simpa using this
  simp only [hΔ] at h2
  linarith

end MVFBSDE.ItoStep
