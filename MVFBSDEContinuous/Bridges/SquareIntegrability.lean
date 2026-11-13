/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Equation
import MVFBSDE.Stability
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Probability.Distributions.Geometric

/-!
# Pointwise and time-integrated square integrability

The paper's `ℳ²(0, T)` (arXiv v3, lines 806–808) is "adapted square-integrable processes",
without a norm. Two readings are used: square integrability at every time
(`MemL2At P (𝓕 t) (U t)` for `t ∈ [0, T]`, as in (H.1)(3) and `CoeffIntegrability`), and
square integrability of the time integral (`InM2`, `𝔼 ∫_0^T |U_t|² dt < ∞`). This file relates
them.

* `memL2At_of_inM2`: under a modulus of continuity in time of the kind (H.2) provides, the
  time-integrated reading implies the pointwise one; `coeffIntegrability_of_inM2` applies this
  to the coefficients at the origin, so that under (H.2) the coefficient part of (H.1)(3)
  read with the time integral implies it read pointwise.
* `inM2_of_memL2At`: conversely, under the same modulus, the pointwise reading of a jointly
  measurable process implies the time-integrated one.
* `inv_memL2At_not_inM2`: without a modulus, `t ↦ 1/t` (and `0` at `t = 0`) is square
  integrable at every time but not in `ℳ²`.
* `spike_inM2_not_memL2At`: a variable of infinite second moment placed at one time is in
  `ℳ²` but not square integrable at that time.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MVFBSDE

namespace Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E]

/-- A modulus `ρ` continuous at `0` with `ρ 0 = 0` is at most `1` on some `[0, δ]`. -/
lemma exists_pos_modulus_le_one {ρ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone ρ) (h0 : ρ 0 = 0)
    (hc : ContinuousAt ρ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≤ δ → ρ (ENNReal.ofReal x) ≤ 1 := by
  have hc' : ContinuousAt (fun x : ℝ => ρ (ENNReal.ofReal x)) 0 := by
    refine ContinuousAt.comp (f := ENNReal.ofReal) ?_ ENNReal.continuous_ofReal.continuousAt
    simpa using hc
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ρ (ENNReal.ofReal x) < 1 := by
    refine hc'.eventually (gt_mem_nhds ?_)
    simp [h0]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun x hx => ?_⟩
  refine (hmono (ENNReal.ofReal_le_ofReal hx)).trans (hball ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

lemma enorm_sq_le_of_le_add_one {a b : ℝ≥0∞} (h : a ≤ b + 1) : a ^ 2 ≤ 2 * b ^ 2 + 2 := by
  refine (pow_le_pow_left' h 2).trans ?_
  induction b using ENNReal.recTopCoe with
  | top => simp
  | coe x =>
    have hx := add_sq_le (a := x) (b := 1)
    have hx' : ((x + 1) ^ 2 : NNReal) ≤ 2 * x ^ 2 + 2 := by simpa [mul_add] using hx
    exact_mod_cast hx'

/-- For `t ∈ [0, T]` and `δ > 0`, the interval `[max 0 (t - δ), min T (t + δ)]` is a
nondegenerate subinterval of `[0, T]` of points within `δ` of `t`. -/
lemma window_spec {T t δ : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) (hδ : 0 < δ) :
    max 0 (t - δ) < min T (t + δ) ∧ Set.Icc (max 0 (t - δ)) (min T (t + δ)) ⊆ Set.Icc 0 T ∧
      ∀ s ∈ Set.Icc (max 0 (t - δ)) (min T (t + δ)), |t - s| ≤ δ := by
  refine ⟨max_lt (lt_min hT (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith)),
    fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩,
    fun s hs => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [hs.2.trans (min_le_right _ _)]
  · linarith [(le_max_right _ _).trans hs.1]

variable {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ}

/-- **Time-integrated implies pointwise under a modulus in time.** If `U ∈ ℳ²(0, T)` (adapted,
jointly measurable, `𝔼 ∫_0^T |U_t|² dt < ∞`) and, almost surely, `|U_t - U_s| ≤ ρ(|t - s|)`
on `[0, T]` for a monotone `ρ` with `ρ 0 = 0` continuous at `0`, then `U_t ∈ L²(𝓕_t)` for
every `t ∈ [0, T]`. -/
theorem memL2At_of_inM2 [IsFiniteMeasure P] (hT : 0 < T) {U : ℝ → Ω → E}
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone ρ) (h0 : ρ 0 = 0) (hc : ContinuousAt ρ 0)
    (hU : InM2 P 𝓕 T U)
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      ‖U t ω - U s ω‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) :
    ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (U t) := by
  obtain ⟨δ, hδ, hρ⟩ := exists_pos_modulus_le_one hmono h0 hc
  intro t ht
  refine ⟨hU.adapted t ht, memLp_of_meanSq_lt_top
    ((hU.adapted t ht).mono (𝓕.le t)).aestronglyMeasurable ?_⟩
  obtain ⟨hab, hsub, hclose⟩ := window_spec hT ht hδ
  set I := Set.Icc (max 0 (t - δ)) (min T (t + δ))
  set v := volume I
  have hv0 : v ≠ 0 := by
    simp only [v, I, Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact hab
  have hvtop : v ≠ ∞ := by simp [v, I, Real.volume_Icc]
  set F : Ω → ℝ≥0∞ := fun ω => ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2
  -- pointwise: `|U_t|² v ≤ 2 ∫_0^T |U_s|² ds + 2 v`
  have hpt : ∀ᵐ ω ∂P, ‖U t ω‖ₑ ^ 2 * v ≤ 2 * F ω + 2 * v := by
    filter_upwards [hreg] with ω hω
    have hle : ∀ s ∈ I, ‖U t ω‖ₑ ^ 2 ≤ 2 * ‖U s ω‖ₑ ^ 2 + 2 := by
      intro s hs
      refine enorm_sq_le_of_le_add_one ?_
      calc ‖U t ω‖ₑ = ‖(U t ω - U s ω) + U s ω‖ₑ := by rw [sub_add_cancel]
        _ ≤ ‖U t ω - U s ω‖ₑ + ‖U s ω‖ₑ := enorm_add_le _ _
        _ ≤ 1 + ‖U s ω‖ₑ := by
          gcongr
          exact (hω t ht s (hsub hs)).trans (hρ _ (hclose s hs))
        _ = ‖U s ω‖ₑ + 1 := add_comm _ _
    calc ‖U t ω‖ₑ ^ 2 * v = ∫⁻ _ in I, ‖U t ω‖ₑ ^ 2 := (setLIntegral_const I _).symm
      _ ≤ ∫⁻ s in I, (2 * ‖U s ω‖ₑ ^ 2 + 2) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hle))
      _ = 2 * (∫⁻ s in I, ‖U s ω‖ₑ ^ 2) + 2 * v := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
            setLIntegral_const]
      _ ≤ 2 * F ω + 2 * v := by
          gcongr 2 * ?_ + _
          exact lintegral_mono_set hsub
  have hint : meanSq P (U t) * v ≤ 2 * (∫⁻ ω, F ω ∂P) + 2 * v * P Set.univ := by
    calc meanSq P (U t) * v = ∫⁻ ω, ‖U t ω‖ₑ ^ 2 * v ∂P := by
          rw [meanSq, lintegral_mul_const' _ _ hvtop]
      _ ≤ ∫⁻ ω, (2 * F ω + 2 * v) ∂P := lintegral_mono_ae hpt
      _ = 2 * (∫⁻ ω, F ω ∂P) + 2 * v * P Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
            lintegral_const]
  have hfin : 2 * (∫⁻ ω, F ω ∂P) + 2 * v * P Set.univ < ∞ := by
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hU.sq_integrable, ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hvtop.lt_top) (measure_lt_top _ _)
  have h := hint.trans_lt hfin
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.top_mul hv0] at h
  exact lt_irrefl _ h

/-- **Pointwise implies time-integrated under a modulus in time.** If `U` is jointly
measurable on `Ω × [0, T]`, `U_t ∈ L²(𝓕_t)` for every `t ∈ [0, T]` and, almost surely,
`|U_t - U_s| ≤ ρ(|t - s|)` on `[0, T]` for a monotone `ρ` with `ρ 0 = 0` continuous at `0`, then
`U ∈ ℳ²(0, T)`. -/
theorem inM2_of_memL2At [IsFiniteMeasure P] (hT : 0 ≤ T) {U : ℝ → Ω → E}
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone ρ) (h0 : ρ 0 = 0) (hc : ContinuousAt ρ 0)
    (hmeas : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1)
    (hL2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (U t))
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      ‖U t ω - U s ω‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) :
    InM2 P 𝓕 T U := by
  obtain ⟨δ, hδ, hρ⟩ := exists_pos_modulus_le_one hmono h0 hc
  set K := ⌊T / δ⌋₊
  have hpt : ∀ k ∈ Finset.range (K + 1), (k : ℝ) * δ ∈ Set.Icc 0 T := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    have hk' : (k : ℝ) ≤ T / δ :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans
        (Nat.floor_le (div_nonneg hT hδ.le))
    calc (k : ℝ) * δ ≤ T / δ * δ := mul_le_mul_of_nonneg_right hk' hδ.le
      _ = T := div_mul_cancel₀ T hδ.ne'
  set G : Ω → ℝ≥0∞ := fun ω => 2 * ∑ k ∈ Finset.range (K + 1), ‖U (k * δ) ω‖ₑ ^ 2 + 2
  have hbound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ≤ G ω := by
    filter_upwards [hreg] with ω hω s hs
    set k := ⌊s / δ⌋₊
    have hkmem : k ∈ Finset.range (K + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor
        (div_le_div_of_nonneg_right hs.2 hδ.le)))
    have hks : (k : ℝ) * δ ≤ s := by
      calc (k : ℝ) * δ ≤ s / δ * δ :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hs.1 hδ.le)) hδ.le
        _ = s := div_mul_cancel₀ s hδ.ne'
    have hsk : s < (k + 1 : ℝ) * δ := by
      calc s = s / δ * δ := (div_mul_cancel₀ s hδ.ne').symm
        _ < _ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hδ
    have hclose : |s - k * δ| ≤ δ := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h1 : ‖U s ω‖ₑ ^ 2 ≤ 2 * ‖U (k * δ) ω‖ₑ ^ 2 + 2 := by
      refine enorm_sq_le_of_le_add_one ?_
      calc ‖U s ω‖ₑ = ‖(U s ω - U (k * δ) ω) + U (k * δ) ω‖ₑ := by rw [sub_add_cancel]
        _ ≤ ‖U s ω - U (k * δ) ω‖ₑ + ‖U (k * δ) ω‖ₑ := enorm_add_le _ _
        _ ≤ 1 + ‖U (k * δ) ω‖ₑ := by
          gcongr
          exact (hω s hs _ (hpt k hkmem)).trans (hρ _ hclose)
        _ = ‖U (k * δ) ω‖ₑ + 1 := add_comm _ _
    refine h1.trans ?_
    change _ ≤ 2 * ∑ k ∈ Finset.range (K + 1), ‖U (k * δ) ω‖ₑ ^ 2 + 2
    gcongr
    exact Finset.single_le_sum (f := fun k : ℕ => ‖U (k * δ) ω‖ₑ ^ 2)
      (fun _ _ => zero_le) hkmem
  have hGfin : ∫⁻ ω, G ω ∂P < ∞ := by
    have hae : ∀ k ∈ Finset.range (K + 1), AEMeasurable (fun ω => ‖U (k * δ) ω‖ₑ ^ 2) P :=
      fun k hk => ((hL2 _ (hpt k hk)).2.1.enorm.pow_const 2)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
      lintegral_finsetSum' _ hae, lintegral_const]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    refine ENNReal.sum_lt_top.2 fun k hk => ?_
    have h := (hL2 _ (hpt k hk)).2
    have : meanSq P (U (k * δ)) < ∞ := by
      rw [meanSq_eq_eLpNorm_sq]; exact ENNReal.pow_lt_top h.2
    exact this
  refine ⟨fun t ht => (hL2 t ht).1, hmeas, ?_⟩
  calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, G ω * volume (Set.Icc 0 T) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbound] with ω hω
        rw [← setLIntegral_const]
        exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hω))
    _ = (∫⁻ ω, G ω ∂P) * volume (Set.Icc 0 T) := lintegral_mul_const' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top hGfin (by simp)

section Coefficients

variable [IsProbabilityMeasure P] {n m d : ℕ}

/-- **The coefficient part of (H.1)(3), integrated against pointwise, under (H.2).** Under
(H.2), if `t ↦ b(·, t, 0, δ₀)`, `σ(·, t, 0, δ₀)`, `f(·, t, 0, δ₀)` lie in `ℳ²(0, T)` and
`g(·, 0, δ₀) ∈ L²(𝓕_T)`, then the coefficients at the origin are square integrable at every
time (`CoeffIntegrability`). -/
theorem coeffIntegrability_of_inM2 (hT : 0 < T) {gen : Generator Ω n m d}
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hH2 : TimeRegularity P T gen ρ)
    (hb : InM2 P 𝓕 T fun t ω => gen.b ω t 0 (Measure.dirac 0))
    (hσ : InM2 P 𝓕 T fun t ω => gen.σ ω t 0 (Measure.dirac 0))
    (hf : InM2 P 𝓕 T fun t ω => gen.f ω t 0 (Measure.dirac 0))
    (hg : MemL2At P (𝓕 T) fun ω => gen.g ω 0 (Measure.dirac 0)) :
    CoeffIntegrability P 𝓕 T gen := by
  have hδ := dirac_zero_mem_P2 (E := Triple n m d)
  refine ⟨memL2At_of_inM2 hT hH2.monotone hH2.map_zero hH2.continuousAt_zero hb ?_,
    memL2At_of_inM2 hT hH2.monotone hH2.map_zero hH2.continuousAt_zero hσ ?_,
    memL2At_of_inM2 hT hH2.monotone hH2.map_zero hH2.continuousAt_zero hf ?_, hg⟩
  · filter_upwards [hH2.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).1
  · filter_upwards [hH2.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).2.1
  · filter_upwards [hH2.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).2.2

end Coefficients

section Counterexamples

/-- `∫_0^1 |1/s|² ds = ∞`. -/
lemma lintegral_inv_sq_eq_top :
    ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖s⁻¹‖ₑ ^ 2 = ∞ := by
  have hIoc : ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖s⁻¹‖ₑ = ∞ := by
    by_contra h
    have hint : IntegrableOn (fun s : ℝ => s⁻¹) (Set.Ioc 0 1) :=
      ⟨measurable_inv.aestronglyMeasurable, Ne.lt_top h⟩
    have hii : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint
    rw [intervalIntegrable_inv_iff] at hii
    rcases hii with h01 | h01
    · exact zero_ne_one h01
    · exact h01 (Set.left_mem_uIcc)
  refine top_le_iff.1 (hIoc ▸ ?_)
  calc ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖s⁻¹‖ₑ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖s⁻¹‖ₑ ^ 2 := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ ?_))
        intro s hs
        have h1 : 1 ≤ ‖s⁻¹‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hs.1)]
          exact ENNReal.one_le_ofReal.2 (one_le_inv₀ hs.1 |>.2 hs.2)
        calc ‖s⁻¹‖ₑ = ‖s⁻¹‖ₑ * 1 := (mul_one _).symm
          _ ≤ ‖s⁻¹‖ₑ * ‖s⁻¹‖ₑ := by gcongr
          _ = ‖s⁻¹‖ₑ ^ 2 := (sq _).symm
    _ ≤ ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖s⁻¹‖ₑ ^ 2 := lintegral_mono_set Set.Ioc_subset_Icc_self

/-- **Pointwise does not imply time-integrated.** On any probability space and for any
filtration, the deterministic process `t ↦ 1/t` (`0` at `t = 0`) is jointly measurable and
square integrable at every `t ∈ [0, 1]`, and it is not in `ℳ²(0, 1)`:
`𝔼 ∫_0^1 |1/t|² dt = ∞`. -/
theorem inv_memL2At_not_inM2 (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, MemL2At P (𝓕 t) fun _ : Ω => t⁻¹) ∧
      (Measurable fun p : Ω × ℝ => extendByZero 1 (fun t (_ : Ω) => t⁻¹) p.2 p.1) ∧
      ¬ InM2 P 𝓕 1 fun t (_ : Ω) => t⁻¹ := by
  refine ⟨fun t _ => ⟨stronglyMeasurable_const, memLp_const _⟩, ?_, fun h => ?_⟩
  · unfold extendByZero
    simp only [Set.indicator_apply]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
      (measurable_inv.comp measurable_snd) measurable_const
  · have h2 := h.sq_integrable
    simp only [lintegral_const, lintegral_inv_sq_eq_top, measure_univ, mul_one] at h2
    exact lt_irrefl _ h2

/-- The law on `ℕ` with mass `2^{-(n+1)}` at `n`. -/
def halvingMeasure : Measure ℕ := Measure.sum fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

lemma lintegral_halvingMeasure (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂halvingMeasure = ∑' n, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * f n := by
  simp [halvingMeasure, lintegral_sum_measure, lintegral_smul_measure]

instance : IsProbabilityMeasure halvingMeasure := by
  constructor
  have h := lintegral_halvingMeasure fun _ => 1
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- The random variable `n ↦ 2^n` on `(ℕ, halvingMeasure)`, of infinite second moment. -/
lemma meanSq_two_pow : meanSq halvingMeasure (fun n : ℕ => (2 : ℝ) ^ n) = ∞ := by
  rw [meanSq, lintegral_halvingMeasure]
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞) = ∑' _ : ℕ, (2⁻¹ : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      have h2 : ‖(2 : ℝ) ^ n‖ₑ = 2 ^ n := by
        rw [enorm_pow, Real.enorm_eq_ofReal_abs, abs_two, ENNReal.ofReal_ofNat]
      have hc : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
      have h1 : (1 : ℝ≥0∞) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [h2, pow_succ]
      calc (2⁻¹ : ℝ≥0∞) = 1 * 2⁻¹ := (one_mul _).symm
        _ ≤ 2 ^ n * 2⁻¹ := by gcongr
        _ = (2 ^ n * 2⁻¹ ^ n) * (2 ^ n * 2⁻¹) := by rw [hc, one_mul]
        _ = 2⁻¹ ^ n * 2⁻¹ * (2 ^ n) ^ 2 := by ring

/-- The filtration of `ℕ` constant equal to the discrete σ-algebra. -/
def discreteFiltration : Filtration ℝ (inferInstance : MeasurableSpace ℕ) :=
  ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- The process equal to `2^n` at time `0` and to `0` at every other time. -/
def spike (t : ℝ) (n : ℕ) : ℝ := if t = 0 then 2 ^ n else 0

/-- **Time-integrated does not imply pointwise.** On `(ℕ, halvingMeasure)` with the discrete
filtration, the process equal at time `0` to a variable of infinite second moment and `0`
elsewhere is in `ℳ²(0, 1)` (its time integral vanishes), but is not square integrable at
time `0`. -/
theorem spike_inM2_not_memL2At :
    InM2 halvingMeasure discreteFiltration 1 spike ∧ ¬ MemLp (spike 0) 2 halvingMeasure := by
  refine ⟨⟨fun t _ => measurable_from_nat.stronglyMeasurable, ?_, ?_⟩, fun h => ?_⟩
  · unfold extendByZero spike
    simp only [Set.indicator_apply]
    refine Measurable.ite (measurableSet_Icc.preimage measurable_snd) ?_ measurable_const
    exact Measurable.ite ((measurableSet_singleton 0).preimage measurable_snd)
      (measurable_from_nat.comp measurable_fst) measurable_const
  · have hz : ∀ n, ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖spike s n‖ₑ ^ 2 = 0 := by
      intro n
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      have hne : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ≠ 0 :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton 0))
      filter_upwards [hne] with s hs
      simp [spike, hs]
    simp [hz]
  · have h1 := meanSq_two_pow
    rw [meanSq_eq_eLpNorm_sq] at h1
    have h2 : spike 0 = fun n : ℕ => (2 : ℝ) ^ n := by funext n; simp [spike]
    rw [h2] at h
    rw [ENNReal.pow_eq_top_iff] at h1
    exact h.2.ne h1.1

end Counterexamples

end Bridges

end MVFBSDE
