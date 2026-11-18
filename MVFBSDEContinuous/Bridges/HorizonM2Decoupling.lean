/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.HorizonM2Corollaries
import MVFBSDEContinuous.Horizon.Quantities

/-!
# The rate of Remark 4.1 on `[0, T]` for solutions in the paper's class

The rate claim of Remark 4.1 asks `Z_t = 𝒱(t, X_t, ℙ_{X_t})` almost surely at every `t`. For a
solution in the paper's class (`SolvesMVFBSDEOnM2`) the version of `Z` given by
`SolvesMVFBSDEOnM2.exists_modification_solvesMVFBSDEOn_of_isAdapted_w2` agrees with `Z` only
`dt ⊗ dP`-almost everywhere. The version used here is `Z₂_s = 𝒱(s, X₁_s, ℙ_{X_s})`, with `X₁` a
right-continuous modification of `X`: `t ↦ ℙ_{X_t}` is continuous in `𝒲₂` on `[0, T]`, so
`(s, x) ↦ 𝒱(s, x, ℙ_{X_s})` is jointly continuous and `Z₂` is progressively measurable.

* `SolvesMVFBSDEOn.meanSq_X_sub_le`: `𝔼|X_b - X_a|²` is bounded by the integrals of `|σ|²` and
  `|b|²` over `[a, b]`, read in the extension of the space by independent noise.
* `SolvesMVFBSDEOn.tendsto_meanSq_X_sub`, `SolvesMVFBSDEOn.tendsto_wasserstein2_law_X`: under
  (H.1) and (H.2), `X` is continuous in `L²` on `[0, T]` and its law is continuous in `𝒲₂`;
  `SolvesMVFBSDE.tendsto_meanSq_X_sub` and `SolvesMVFBSDE.tendsto_wasserstein2_law_X` are the
  same in a `BrownianSetting`.
* `continuous_field_clampT`: a field `1/2`-Hölder in time and Lipschitz in the state and the law
  is jointly continuous along a `𝒲₂`-continuous family of laws.
* `PaperSpec.rmkR_rate_decoupling_on.of_solvesMVFBSDEOnM2`: the statement
  `rmkR_rate_decoupling_on` with `SolvesMVFBSDEOn` replaced by `SolvesMVFBSDEOnM2`, and
  `Generator.IsAdapted` and `Generator.IsJointlyMeasurableLawσW2` added.
* `PaperSpec.rmkR_rate_decoupling.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2`: the same for
  `rmkR_rate_decoupling` in a `BrownianSetting`, with `SolvesMVFBSDEM2` in place of
  `SolvesMVFBSDE`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

variable {Ω : Type} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n m d : ℕ}
  {T : ℝ} {S : Bridges.BrownianSettingOn P T d} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
  {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- For a solution of (1.1) on `[0, T]` and `0 ≤ a ≤ b ≤ T`,
`𝔼|X_b - X_a|² ≤ 2 d 𝔼 ∫_a^b |σ(s, Θ_s, ℙ_{Θ_s})|² ds + 2 (b - a) 𝔼 ∫_a^b |b(s, Θ_s, ℙ_{Θ_s})|² ds`.
-/
theorem SolvesMVFBSDEOn.meanSq_X_sub_le (hT : 0 < T) (h : SolvesMVFBSDEOn S ξ₀ gen X Y Z)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    meanSq P (fun ω => X b ω - X a ω)
      ≤ 2 * ((d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ s in Set.Icc a b,
          ‖gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P)
        + 2 * (ENNReal.ofReal (b - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a b,
          ‖gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2
            ∂volume ∂P) := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  have he := Bridges.BrownianSettingOn.SolvesMVFBSDEOn.extend S hT B h
  have key := PathReg.meanSq_X_sub_le (S.extend hT.le B) he ha hab hbT
  have hlaw : ∀ s ∈ Set.Icc 0 T, law (P.prod P') (tripleProcess (fun s (p : Ω × Ω') => X s p.1)
      (fun s p => Y s p.1) (fun s p => Z s p.1) s) = law P (tripleProcess X Y Z s) :=
    fun s hs => Bridges.law_comp_fst
      (S.measurable_tripleProcess h.X_mem h.Y_mem h.Z_mem hs).aemeasurable
  have hc : ∀ {F : Type} [NormedAddCommGroup F]
      (c : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      ∫⁻ p : Ω × Ω', ∫⁻ s in Set.Icc a b, ‖c p.1 s (tripleProcess (fun s (p : Ω × Ω') => X s p.1)
        (fun s p => Y s p.1) (fun s p => Z s p.1) s p) (law (P.prod P') (tripleProcess
          (fun s (p : Ω × Ω') => X s p.1) (fun s p => Y s p.1) (fun s p => Z s p.1) s))‖ₑ ^ 2
            ∂volume ∂(P.prod P')
        = ∫⁻ ω, ∫⁻ s in Set.Icc a b,
          ‖c ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P := by
    intro F _ c
    rw [← Bridges.lintegral_comp_fst (P' := P') (fun ω => ∫⁻ s in Set.Icc a b,
      ‖c ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume)]
    refine lintegral_congr fun p => setLIntegral_congr_fun
      (measurableSet_Icc : MeasurableSet (Set.Icc a b)) fun s hs => ?_
    rw [hlaw s ⟨ha.trans hs.1, hs.2.trans hbT⟩]
    rfl
  have h1 := hc gen.σ
  have h2 := hc gen.b
  simp only [Generator.compFst] at key
  rw [h1, h2, meanSq_comp_fst (P' := P') (fun ω => X b ω - X a ω)] at key
  exact key

omit [IsProbabilityMeasure P] in
/-- `ofReal |s - t| → 0` as `s → t` within any set. -/
lemma tendsto_ofReal_abs_sub (A : Set ℝ) (t : ℝ) :
    Tendsto (fun s : ℝ => ENNReal.ofReal |s - t|) (𝓝[A] t) (𝓝 0) := by
  have : Tendsto (fun s : ℝ => |s - t|) (𝓝 t) (𝓝 0) := by
    have h := ((continuous_id.sub (continuous_const (y := t))).abs).tendsto t
    simpa using h
  simpa using (ENNReal.tendsto_ofReal this).mono_left nhdsWithin_le_nhds

omit [IsProbabilityMeasure P] in
/-- For a jointly measurable `f ≥ 0` with `𝔼 ∫_0^T f(ω, r) dr < ∞` and `t ∈ [0, T]`,
`𝔼 ∫_{s ∧ t}^{s ∨ t} f(ω, r) dr → 0` as `s → t` in `[0, T]`. -/
lemma tendsto_lintegral_Icc_min_max [SFinite P] {f : Ω × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∫⁻ ω, ∫⁻ r in Set.Icc 0 T, f (ω, r) ∂volume ∂P < ∞) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun s => ∫⁻ ω, ∫⁻ r in Set.Icc (min s t) (max s t), f (ω, r) ∂volume ∂P)
      (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 T) with hμ
  set G : ℝ → ℝ≥0∞ := fun r => ∫⁻ ω, f (ω, r) ∂P with hG
  have hswap : ∀ I : Set ℝ, ∫⁻ ω, ∫⁻ r in I, f (ω, r) ∂volume ∂P = ∫⁻ r in I, G r :=
    fun I => lintegral_lintegral_swap (f := fun ω r => f (ω, r)) hf.aemeasurable
  have hGi : ∫⁻ r, G r ∂μ ≠ ∞ := by
    rw [hμ, ← hswap]
    exact hfi.ne
  have hsub : ∀ s ∈ Set.Icc 0 T, Set.Icc (min s t) (max s t) ⊆ Set.Icc 0 T := fun s hs =>
    Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have hl : Tendsto (μ ∘ fun s => Set.Icc (min s t) (max s t)) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    have h0 := tendsto_ofReal_abs_sub (Set.Icc 0 T) t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun s => ?_
    calc μ (Set.Icc (min s t) (max s t)) ≤ volume (Set.Icc (min s t) (max s t)) :=
          Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal |s - t| := by rw [Real.volume_Icc, max_sub_min_eq_abs']
  refine (tendsto_setLIntegral_zero hGi hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hswap, hμ, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.2 (hsub s hs)]

/-- Under (H.1) and (H.2), for a solution of (1.1) on `[0, T]` and `t ∈ [0, T]`,
`𝔼|X_s - X_t|² → 0` as `s → t` in `[0, T]`. -/
theorem SolvesMVFBSDEOn.tendsto_meanSq_X_sub (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : SolvesMVFBSDEOn S ξ₀ gen X Y Z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun s => meanSq P (fun ω => X s ω - X t ω)) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
  obtain ⟨hbint, -⟩ := h.solvesMVFBSDEOnM2.lintegral_drift_driver_lt_top hT hH hρ
  set Eσ : Ω × ℝ → Mat n d := fun p => extendByZero T (fun s ω => gen.σ ω s
    (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) p.2 p.1 with hEσ
  have hEσm : Measurable Eσ := h.σ_mem.measurable
  have hEσI : ∀ a b : ℝ, 0 ≤ a → b ≤ T → ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖gen.σ ω s
      (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖Eσ (ω, s)‖ₑ ^ 2 ∂volume ∂P := by
    intro a b ha hb
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hsI : s ∈ Set.Icc 0 T := ⟨ha.trans hs.1, hs.2.trans hb⟩
    simp only [hEσ, extendByZero, Set.indicator_apply, if_pos hsI]
  have hσfin : ∫⁻ ω, ∫⁻ r in Set.Icc 0 T, ‖Eσ (ω, r)‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [← hEσI 0 T le_rfl le_rfl]
    exact h.σ_mem.sq_integrable
  have hA := tendsto_lintegral_Icc_min_max (hEσm.enorm.pow_const 2) hσfin ht
  set Bb := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.b ω s (tripleProcess X Y Z s ω)
    (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P with hBb
  have hbound : ∀ s ∈ Set.Icc 0 T, meanSq P (fun ω => X s ω - X t ω)
      ≤ 2 * ((d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ r in Set.Icc (min s t) (max s t), ‖Eσ (ω, r)‖ₑ ^ 2
          ∂volume ∂P) + 2 * (ENNReal.ofReal |s - t| * Bb) := by
    intro s hs
    have hle := h.meanSq_X_sub_le hT (le_min hs.1 ht.1) (min_le_max) (max_le hs.2 ht.2)
    rw [hEσI _ _ (le_min hs.1 ht.1) (max_le hs.2 ht.2), max_sub_min_eq_abs'] at hle
    have heq : meanSq P (fun ω => X s ω - X t ω)
        = meanSq P (fun ω => X (max s t) ω - X (min s t) ω) := by
      rcases le_total s t with hst | hst
      · rw [max_eq_right hst, min_eq_left hst, meanSq_sub_comm]
      · rw [max_eq_left hst, min_eq_right hst]
    rw [heq]
    refine hle.trans (add_le_add le_rfl ?_)
    gcongr
    exact lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2))
  have hlim : Tendsto (fun s => 2 * ((d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ r in Set.Icc (min s t) (max s t),
      ‖Eσ (ω, r)‖ₑ ^ 2 ∂volume ∂P) + 2 * (ENNReal.ofReal |s - t| * Bb))
      (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    have h0 := tendsto_ofReal_abs_sub (Set.Icc 0 T) t
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hA
      (Or.inr (ENNReal.natCast_ne_top d))) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h0 (Or.inr hbint.ne))
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using hbound s hs

/-- Under (H.1) and (H.2), for a solution of (1.1) on `[0, T]` and `t ∈ [0, T]`,
`𝒲₂(ℙ_{X_s}, ℙ_{X_t}) → 0` as `s → t` in `[0, T]`. -/
theorem SolvesMVFBSDEOn.tendsto_wasserstein2_law_X (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : SolvesMVFBSDEOn S ξ₀ gen X Y Z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun s => (wasserstein2 (law P (X s)) (law P (X t))).toReal) (𝓝[Set.Icc 0 T] t)
      (𝓝 0) := by
  have hX2 := (h.solvesMVFBSDEOnM2.memLp_X_Y hT hH hρ).1
  have hB := h.tendsto_meanSq_X_sub hT hH hρ ht
  have hlim : Tendsto (fun s => Real.sqrt (meanSq P (fun ω => X s ω - X t ω)).toReal)
      (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB)
    simpa [Function.comp_def] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hfin : meanSq P (fun ω => X s ω - X t ω) ≠ ∞ :=
    (meanSq_lt_top_of_memLp ((hX2 s hs).sub (hX2 t ht))).ne
  have hle := wasserstein2_law_sq_le (hX2 s hs).1.aemeasurable (hX2 t ht).1.aemeasurable
  refine Real.le_sqrt_of_sq_le ?_
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono hfin hle

section AllTimes

variable {S' : BrownianSetting P d}

/-- Under (H.1) and (H.2), for a solution of (1.1) in a `BrownianSetting` and `t ∈ [0, T]`,
`𝔼|X_s - X_t|² → 0` as `s → t` in `[0, T]`. -/
theorem SolvesMVFBSDE.tendsto_meanSq_X_sub (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S'.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : SolvesMVFBSDE S' T ξ₀ gen X Y Z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun s => meanSq P (fun ω => X s ω - X t ω)) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
  obtain ⟨hbint, -⟩ := h.solvesMVFBSDEM2.lintegral_drift_driver_lt_top hT hH hρ
  set Eσ : Ω × ℝ → Mat n d := fun p => extendByZero T (fun s ω => gen.σ ω s
    (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) p.2 p.1 with hEσ
  have hEσm : Measurable Eσ := h.σ_mem.measurable
  have hEσI : ∀ a b : ℝ, 0 ≤ a → b ≤ T → ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖gen.σ ω s
      (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖Eσ (ω, s)‖ₑ ^ 2 ∂volume ∂P := by
    intro a b ha hb
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hsI : s ∈ Set.Icc 0 T := ⟨ha.trans hs.1, hs.2.trans hb⟩
    simp only [hEσ, extendByZero, Set.indicator_apply, if_pos hsI]
  have hσfin : ∫⁻ ω, ∫⁻ r in Set.Icc 0 T, ‖Eσ (ω, r)‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [← hEσI 0 T le_rfl le_rfl]
    exact h.σ_mem.sq_integrable
  have hA := tendsto_lintegral_Icc_min_max (hEσm.enorm.pow_const 2) hσfin ht
  set Bb := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.b ω s (tripleProcess X Y Z s ω)
    (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P with hBb
  have hbound : ∀ s ∈ Set.Icc 0 T, meanSq P (fun ω => X s ω - X t ω)
      ≤ 2 * ((d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ r in Set.Icc (min s t) (max s t), ‖Eσ (ω, r)‖ₑ ^ 2
          ∂volume ∂P) + 2 * (ENNReal.ofReal |s - t| * Bb) := by
    intro s hs
    have hle := PathReg.meanSq_X_sub_le S' h (le_min hs.1 ht.1) (min_le_max) (max_le hs.2 ht.2)
    rw [hEσI _ _ (le_min hs.1 ht.1) (max_le hs.2 ht.2), max_sub_min_eq_abs'] at hle
    have heq : meanSq P (fun ω => X s ω - X t ω)
        = meanSq P (fun ω => X (max s t) ω - X (min s t) ω) := by
      rcases le_total s t with hst | hst
      · rw [max_eq_right hst, min_eq_left hst, meanSq_sub_comm]
      · rw [max_eq_left hst, min_eq_right hst]
    rw [heq]
    refine hle.trans (add_le_add le_rfl ?_)
    gcongr
    exact lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2))
  have hlim : Tendsto (fun s => 2 * ((d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ r in Set.Icc (min s t) (max s t),
      ‖Eσ (ω, r)‖ₑ ^ 2 ∂volume ∂P) + 2 * (ENNReal.ofReal |s - t| * Bb))
      (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    have h0 := tendsto_ofReal_abs_sub (Set.Icc 0 T) t
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hA
      (Or.inr (ENNReal.natCast_ne_top d))) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h0 (Or.inr hbint.ne))
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using hbound s hs

/-- Under (H.1) and (H.2), for a solution of (1.1) in a `BrownianSetting` and `t ∈ [0, T]`,
`𝒲₂(ℙ_{X_s}, ℙ_{X_t}) → 0` as `s → t` in `[0, T]`. -/
theorem SolvesMVFBSDE.tendsto_wasserstein2_law_X (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S'.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : SolvesMVFBSDE S' T ξ₀ gen X Y Z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun s => (wasserstein2 (law P (X s)) (law P (X t))).toReal) (𝓝[Set.Icc 0 T] t)
      (𝓝 0) := by
  have hX2 := (h.solvesMVFBSDEM2.memLp_X_Y hT hH hρ).1
  have hB := h.tendsto_meanSq_X_sub hT hH hρ ht
  have hlim : Tendsto (fun s => Real.sqrt (meanSq P (fun ω => X s ω - X t ω)).toReal)
      (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB)
    simpa [Function.comp_def] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hfin : meanSq P (fun ω => X s ω - X t ω) ≠ ∞ :=
    (meanSq_lt_top_of_memLp ((hX2 s hs).sub (hX2 t ht))).ne
  have hle := wasserstein2_law_sq_le (hX2 s hs).1.aemeasurable (hX2 t ht).1.aemeasurable
  refine Real.le_sqrt_of_sq_le ?_
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono hfin hle

end AllTimes

omit [IsProbabilityMeasure P] in
/-- A field `1/2`-Hölder in time and Lipschitz in the state and the law, along a family of laws
`μ_t ∈ 𝒫₂` continuous in `𝒲₂` on `[0, T]`, is jointly continuous:
`(s, x) ↦ F(s̄, x, μ_{s̄})` with `s̄` the projection of `s` on `[0, T]`. -/
lemma continuous_field_clampT {G : Type*} [NormedAddCommGroup G]
    {F : ℝ → Vec n → Measure (Vec n) → G} {K₁ K₂ : ℝ} (hT : 0 ≤ T)
    (hK₁ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
      ‖F t x μ - F s x μ‖ ≤ K₁ * |t - s| ^ (1 / 2 : ℝ))
    (hK₂ : ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
      ‖F t x μ - F t x' μ'‖ ≤ K₂ * (‖x - x'‖ + (wasserstein2 μ μ').toReal))
    {μ : ℝ → Measure (Vec n)} (hμ : ∀ t ∈ Set.Icc 0 T, μ t ∈ P2 (Vec n))
    (hcont : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun s => (wasserstein2 (μ s) (μ t)).toReal) (𝓝[Set.Icc 0 T] t) (𝓝 0)) :
    Continuous fun q : ℝ × Vec n => F (Bridges.clampT hT q.1) q.2 (μ (Bridges.clampT hT q.1)) := by
  set c := Bridges.clampT hT with hcdef
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ r, c r ∈ Set.Icc 0 T := Bridges.clampT_mem hT
  rw [continuous_iff_continuousAt]
  intro q0
  set r0 := c q0.1 with hr0
  have hw : Tendsto (fun q : ℝ × Vec n => (wasserstein2 (μ (c q.1)) (μ r0)).toReal) (𝓝 q0)
      (𝓝 0) :=
    (hcont r0 (hcm _)).comp (tendsto_nhdsWithin_iff.2
      ⟨(hc.comp continuous_fst).tendsto q0, Eventually.of_forall fun q => hcm _⟩)
  have h1 : Tendsto (fun q : ℝ × Vec n => |c q.1 - r0| ^ (1 / 2 : ℝ)) (𝓝 q0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      (((hc.comp continuous_fst).sub (continuous_const (y := r0))).abs)).tendsto q0
    simpa [hr0, Function.comp_def] using this
  have h2 : Tendsto (fun q : ℝ × Vec n => ‖q.2 - q0.2‖) (𝓝 q0) (𝓝 0) := by
    have := ((continuous_snd.sub (continuous_const (y := q0.2))).norm).tendsto q0
    simpa using this
  have hg : Tendsto (fun q : ℝ × Vec n => K₁ * |c q.1 - r0| ^ (1 / 2 : ℝ)
      + K₂ * (‖q.2 - q0.2‖ + (wasserstein2 (μ (c q.1)) (μ r0)).toReal)) (𝓝 q0) (𝓝 0) := by
    simpa using (h1.const_mul K₁).add ((h2.add hw).const_mul K₂)
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hg)
  have hμq := hμ _ (hcm q.1)
  have hμ0 := hμ _ (hcm q0.1)
  calc ‖F (c q.1) q.2 (μ (c q.1)) - F r0 q0.2 (μ r0)‖
      ≤ ‖F (c q.1) q.2 (μ (c q.1)) - F r0 q.2 (μ (c q.1))‖
        + ‖F r0 q.2 (μ (c q.1)) - F r0 q0.2 (μ r0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (hK₁ _ (hcm _) _ (hcm _) _ _ hμq) (hK₂ _ (hcm _) _ _ _ hμq _ hμ0)

end MVFBSDE

namespace MVFBSDE.PaperSpec

open MVFBSDE.ItoStep MVFBSDE.PathReg

/-- Remark 4.1, the rate under decoupling fields, with adapted coefficients
(`Generator.IsAdapted`), on the horizon `[0, T]`, as `rmkR_rate_decoupling_on` states it, holds for
every solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem rmkR_rate_decoupling_on.of_solvesMVFBSDEOnM2 (H : rmkR_rate_decoupling_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
    ∀ (U : ℝ → Vec n → Measure (Vec n) → Vec m) (V : ℝ → Vec n → Measure (Vec n) → Mat m d),
      (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => U t (X t ω) (law P (X t))) →
      (∀ t ∈ Set.Icc 0 T, Z t =ᵐ[P] fun ω => V t (X t ω) (law P (X t))) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
        ‖U t x μ - U s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ) ∧
          ‖V t x μ - V s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ)) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
        ‖U t x μ - U t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal) ∧
          ‖V t x μ - V t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hjoint ρ hρ X Y Z hsol U V hUY
    hVZ hK₁ hK₂
  obtain ⟨K₁, hK₁'⟩ := hK₁
  obtain ⟨K₂, hK₂'⟩ := hK₂
  have hT0 := hT.le
  have hgen : gen.IsMeasurableLawσ S.filtration T := Generator.isMeasurableLawσ_of_isAdapted_w2
    (fun _ hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hjoint hAd hH.lipschitz
  obtain ⟨X', Y', Z', hX'ae, -, -, hs'⟩ :=
    hsol.exists_modification_solvesMVFBSDEOn_of_isAdapted_w2 hT hH hρ hAd hjoint
  obtain ⟨hX2, hY2⟩ := hsol.memLp_X_Y hT hH hρ
  obtain ⟨X₁, hX₁ad, hX₁rc, hX₁ae⟩ := hsol.exists_rightCont_X hT
  obtain ⟨Y₁, hY₁ad, hY₁rc, hY₁ae⟩ := hsol.exists_rightCont_Y hT
  have hX₁p : ProgressiveOn S.filtration T X₁ :=
    progressiveOn_of_rightContinuous hX₁ad fun ω t ht => hX₁rc ω t ht.1
  have hY₁p : ProgressiveOn S.filtration T Y₁ :=
    progressiveOn_of_rightContinuous hY₁ad fun ω t ht => hY₁rc ω t ht.1
  -- the laws of `X` and their continuity in `𝒲₂`
  set μ : ℝ → Measure (Vec n) := fun s => law P (X s) with hμdef
  have hlawX' : ∀ s ∈ Set.Icc 0 T, law P (X' s) = μ s := fun s hs => Measure.map_congr (hX'ae s hs)
  have hlawX₁ : ∀ s ∈ Set.Icc 0 T, law P (X₁ s) = μ s :=
    fun s hs => Measure.map_congr (hX₁ae s hs)
  have hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ P2 (Vec n) := fun s hs => law_mem_P2 (hX2 s hs)
  have hcont : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun s => (wasserstein2 (μ s) (μ t)).toReal) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    intro t ht
    refine (hs'.tendsto_wasserstein2_law_X hT hH hρ ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hlawX' s hs, hlawX' t ht]
  -- the version `Z₂_s = 𝒱(s, X₁_s, ℙ_{X_s})` of `Z`
  set c := Bridges.clampT hT0 with hcdef
  set FV : ℝ × Vec n → Mat m d := fun q => V (c q.1) q.2 (μ (c q.1)) with hFVdef
  have hFV : Continuous FV := continuous_field_clampT hT0
    (fun t ht s hs x ν hν => (hK₁' t ht s hs x ν hν).2)
    (fun t ht x x' ν hν ν' hν' => (hK₂' t ht x x' ν hν ν' hν').2) hμ hcont
  set Z₂ : ℝ → Ω → Mat m d := fun s ω => V s (X₁ s ω) (μ s) with hZ₂def
  have hZ₂F : ∀ s ∈ Set.Icc 0 T, ∀ ω, Z₂ s ω = FV (s, X₁ s ω) := by
    intro s hs ω
    simp only [hZ₂def, hFVdef, hcdef, Bridges.clampT_of_mem hT0 hs]
  have hZ₂m : Measurable fun p : Ω × ℝ => extendByZero T Z₂ p.2 p.1 := by
    have heq : (fun p : Ω × ℝ => extendByZero T Z₂ p.2 p.1) =
        {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T}.indicator
          fun p => FV (p.2, extendByZero T X₁ p.2 p.1) := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc 0 T
      · simp only [extendByZero, Set.indicator_apply, Set.mem_setOf_eq, if_pos hp]
        exact hZ₂F _ hp _
      · simp only [extendByZero, Set.indicator_apply, Set.mem_setOf_eq, if_neg hp]
    rw [heq]
    exact (hFV.measurable.comp (measurable_snd.prodMk (hX₁p.measurable_extendByZero hT0))).indicator
      (measurableSet_Icc.preimage measurable_snd)
  have hZ₂p : ProgressiveOn S.filtration T Z₂ := by
    intro t ht
    have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => Z₂ s p.1) p.2) =
        {p : Ω × ℝ | p.2 ∈ Set.Icc 0 t}.indicator
          fun p => FV (p.2, (Set.Icc 0 t).indicator (fun s => X₁ s p.1) p.2) := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc 0 t
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_pos hp]
        exact hZ₂F _ ⟨hp.1, hp.2.trans ht.2⟩ _
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_neg hp]
    rw [heq]
    letI : MeasurableSpace Ω := S.filtration t
    exact ((hFV.measurable.comp (measurable_snd.prodMk (hX₁p t ht).measurable)).indicator
      (measurableSet_Icc.preimage measurable_snd)).stronglyMeasurable
  have hZ₂ae : ∀ t ∈ Set.Icc 0 T, Z₂ t =ᵐ[P] Z t := by
    intro t ht
    filter_upwards [hX₁ae t ht, hVZ t ht] with ω h1 h2
    simp only [hZ₂def, h1, h2, hμdef]
  have hZ₂Z : AeEqOn P T Z₂ Z := aeEqOn_of_forall_ae_eq hZ₂m hsol.Z_mem.measurable hZ₂ae
  have hZ₂sq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z₂ s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z₂ s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z s ω‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hZ₂Z.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := hsol.Z_mem.sq_integrable
  have hZ₂I : IsItoIntegrand P S.filtration T Z₂ := ⟨hZ₂m, hZ₂p, hZ₂sq⟩
  have hZ₂2 : ∀ s ∈ Set.Icc 0 T, MemLp (Z₂ s) 2 P := by
    intro s hs
    have hX1s : MemLp (X₁ s) 2 P := (hX2 s hs).ae_eq (hX₁ae s hs).symm
    have hm : AEStronglyMeasurable (Z₂ s) P := by
      have : Z₂ s = fun ω => FV (s, X₁ s ω) := funext (hZ₂F s hs)
      rw [this]
      exact (hFV.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hX1s.1
    have hg : MemLp ((fun _ => ‖V s 0 (μ s)‖) + fun ω => |K₂| * ‖X₁ s ω‖) 2 P :=
      (memLp_const ‖V s 0 (μ s)‖).add (hX1s.norm.const_mul |K₂|)
    refine MemLp.of_le hg hm (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]
    haveI := (hμ s hs).1
    have hl := (hK₂' s hs (X₁ s ω) 0 (μ s) (hμ s hs) (μ s) (hμ s hs)).2
    rw [wasserstein2_self, ENNReal.toReal_zero, add_zero, sub_zero] at hl
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖Z₂ s ω‖ ≤ ‖V s 0 (μ s)‖ + ‖V s (X₁ s ω) (μ s) - V s 0 (μ s)‖ := norm_le_insert' _ _
      _ ≤ ‖V s 0 (μ s)‖ + |K₂| * ‖X₁ s ω‖ := by
          gcongr
          exact hl.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  -- `(X₁, Y₁, Z₂)` solves (1.1) on `[0, T]`
  have hXm := hX₁p.measurable_extendByZero hT0
  have hYm := hY₁p.measurable_extendByZero hT0
  have hXe : AeEqOn P T X₁ X := aeEqOn_of_forall_ae_eq hXm hsol.X_mem.measurable hX₁ae
  have hYe : AeEqOn P T Y₁ Y := aeEqOn_of_forall_ae_eq hYm hsol.Y_mem.measurable hY₁ae
  have hP2 : ∀ s ∈ Set.Icc 0 T, law P (tripleProcess X₁ Y₁ Z₂ s) ∈ P2 (Triple n m d) :=
    fun s hs => law_mem_P2 (memLp_tripleMk ((hX2 s hs).ae_eq (hX₁ae s hs).symm)
      ((hY2 s hs).ae_eq (hY₁ae s hs).symm) (hZ₂2 s hs))
  have hlaw := law_tripleProcess_ae_eq hX₁ae hY₁ae hsol.Z_mem.measurable hZ₂m hZ₂Z
  have hb := AeEqOn.coeff₃ gen.b hXe hYe hZ₂Z hlaw
  have hσ := AeEqOn.coeff₃ gen.σ hXe hYe hZ₂Z hlaw
  have hf := AeEqOn.coeff₃ gen.f hXe hYe hZ₂Z hlaw
  have hcongr : ∀ {F : Type} [NormedAddCommGroup F] {U₁ U₂ : ℝ → Ω → F}, AeEqOn P T U₁ U₂ →
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U₁ s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U₂ s ω‖ₑ ^ 2 ∂volume ∂P := fun hU =>
    lintegral_congr_ae (hU.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
      simp only [hs]))
  have hsqX : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X₁ s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [hcongr hXe]; exact hsol.X_mem.sq_integrable
  have hsqY : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y₁ s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [hcongr hYe]; exact hsol.Y_mem.sq_integrable
  have hsqσ : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X₁ Y₁ Z₂ s ω)
      (law P (tripleProcess X₁ Y₁ Z₂ s))‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [hcongr hσ]; exact hsol.σ_mem.sq_integrable
  have hσ' := isItoIntegrand_σ_of_isMeasurableLawσ
    (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hgen hρ hX₁p hY₁p hZ₂p hP2
    hsqσ
  have hXT : X₁ T =ᵐ[P] X T := hX₁ae T ⟨hT0, le_rfl⟩
  have hlawT : law P (X₁ T) = law P (X T) := Measure.map_congr hXT
  have hTI : T ∈ Set.Icc 0 T := ⟨hT0, le_rfl⟩
  have hsol₁ : SolvesMVFBSDEOn S ξ₀ gen X₁ Y₁ Z₂ := by
    refine ⟨⟨hX₁ad, hXm, hsqX⟩, ⟨hY₁ad, hYm, hsqY⟩, hZ₂I, hσ', ?_, ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · filter_upwards [hsol.b_integrable, hb] with ω h1 h2
      exact h1.congr (h2.mono fun s hs => hs.symm)
    · filter_upwards [hsol.f_integrable, hf] with ω h1 h2
      exact h1.congr (h2.mono fun s hs => hs.symm)
    · obtain ⟨J, hJ, hXJ⟩ := hsol.forward t ht
      refine ⟨J, isMatItoIntegralAt_congr ht hσ hJ, ?_⟩
      filter_upwards [hX₁ae t ht, hXJ, hb] with ω h0 h1 h3
      rw [h0, h1, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc le_rfl ht.2) h3)]
    · obtain ⟨JT, Jt, hJT, hJt, hYJ⟩ := hsol.backward t ht
      refine ⟨JT, Jt, isMatItoIntegralAt_congr hTI hZ₂Z hJT,
        isMatItoIntegralAt_congr ht hZ₂Z hJt, ?_⟩
      filter_upwards [hY₁ae t ht, hYJ, hf, hXT] with ω h0 h1 h4 h5
      rw [h0, h1, hlawT, h5, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc ht.1 le_rfl) h4)]
  -- the decoupling fields along `(X₁, Y₁, Z₂)`
  have hUY₁ : ∀ t ∈ Set.Icc 0 T, Y₁ t =ᵐ[P] fun ω => U t (X₁ t ω) (law P (X₁ t)) := by
    intro t ht
    rw [hlawX₁ t ht]
    filter_upwards [hY₁ae t ht, hUY t ht, hX₁ae t ht] with ω h1 h2 h3
    rw [h1, h2, h3]
  have hVZ₂ : ∀ t ∈ Set.Icc 0 T, Z₂ t =ᵐ[P] fun ω => V t (X₁ t ω) (law P (X₁ t)) := by
    intro t ht
    rw [hlawX₁ t ht]
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH ρ hρ X₁ Y₁ Z₂ hsol₁
    U V hUY₁ hVZ₂ ⟨K₁, hK₁'⟩ ⟨K₂, hK₂'⟩
  refine ⟨C, hC, N₀, fun N h1 h2 => ?_⟩
  have := hN N h1 h2
  rwa [pathRegularity_congr_modification _ hT0 hX₁ae hY₁ae, pathRegularity_congr _ hT0 hZ₂Z]
    at this

/-- Remark 4.1, the rate under decoupling fields, as `rmkR_rate_decoupling` states it, with adapted
coefficients (`Generator.IsAdapted`), holds for every solution of (1.1) in the paper's class, for
generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem rmkR_rate_decoupling.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : rmkR_rate_decoupling) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
    ∀ (U : ℝ → Vec n → Measure (Vec n) → Vec m) (V : ℝ → Vec n → Measure (Vec n) → Mat m d),
      (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => U t (X t ω) (law P (X t))) →
      (∀ t ∈ Set.Icc 0 T, Z t =ᵐ[P] fun ω => V t (X t ω) (law P (X t))) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
        ‖U t x μ - U s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ) ∧
          ‖V t x μ - V s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ)) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
        ‖U t x μ - U t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal) ∧
          ‖V t x μ - V t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hjoint ρ hρ X Y Z hsol U V hUY
    hVZ hK₁ hK₂
  obtain ⟨K₁, hK₁'⟩ := hK₁
  obtain ⟨K₂, hK₂'⟩ := hK₂
  have hT0 := hT.le
  have hgen : gen.IsMeasurableLawσ S.filtration T := Generator.isMeasurableLawσ_of_isAdapted_w2
    (fun _ hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hjoint hAd hH.lipschitz
  obtain ⟨X', Y', Z', hX'ae, -, -, hs'⟩ :=
    hsol.exists_modification_solvesMVFBSDE_of_isAdapted_w2 hT hH hρ hAd hjoint
  obtain ⟨hX2, hY2⟩ := hsol.memLp_X_Y hT hH hρ
  obtain ⟨X₁, hX₁ad, hX₁rc, hX₁ae⟩ := hsol.exists_rightCont_X hT0
  obtain ⟨Y₁, hY₁ad, hY₁rc, hY₁ae⟩ := hsol.exists_rightCont_Y hT0
  have hX₁p : ProgressiveOn S.filtration T X₁ :=
    progressiveOn_of_rightContinuous hX₁ad fun ω t ht => hX₁rc ω t ht.1
  have hY₁p : ProgressiveOn S.filtration T Y₁ :=
    progressiveOn_of_rightContinuous hY₁ad fun ω t ht => hY₁rc ω t ht.1
  -- the laws of `X` and their continuity in `𝒲₂`
  set μ : ℝ → Measure (Vec n) := fun s => law P (X s) with hμdef
  have hlawX' : ∀ s ∈ Set.Icc 0 T, law P (X' s) = μ s := fun s hs => Measure.map_congr (hX'ae s hs)
  have hlawX₁ : ∀ s ∈ Set.Icc 0 T, law P (X₁ s) = μ s :=
    fun s hs => Measure.map_congr (hX₁ae s hs)
  have hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ P2 (Vec n) := fun s hs => law_mem_P2 (hX2 s hs)
  have hcont : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun s => (wasserstein2 (μ s) (μ t)).toReal) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    intro t ht
    refine (hs'.tendsto_wasserstein2_law_X hT hH hρ ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hlawX' s hs, hlawX' t ht]
  -- the version `Z₂_s = 𝒱(s, X₁_s, ℙ_{X_s})` of `Z`
  set c := Bridges.clampT hT0 with hcdef
  set FV : ℝ × Vec n → Mat m d := fun q => V (c q.1) q.2 (μ (c q.1)) with hFVdef
  have hFV : Continuous FV := continuous_field_clampT hT0
    (fun t ht s hs x ν hν => (hK₁' t ht s hs x ν hν).2)
    (fun t ht x x' ν hν ν' hν' => (hK₂' t ht x x' ν hν ν' hν').2) hμ hcont
  set Z₂ : ℝ → Ω → Mat m d := fun s ω => V s (X₁ s ω) (μ s) with hZ₂def
  have hZ₂F : ∀ s ∈ Set.Icc 0 T, ∀ ω, Z₂ s ω = FV (s, X₁ s ω) := by
    intro s hs ω
    simp only [hZ₂def, hFVdef, hcdef, Bridges.clampT_of_mem hT0 hs]
  have hZ₂m : Measurable fun p : Ω × ℝ => extendByZero T Z₂ p.2 p.1 := by
    have heq : (fun p : Ω × ℝ => extendByZero T Z₂ p.2 p.1) =
        {p : Ω × ℝ | p.2 ∈ Set.Icc 0 T}.indicator
          fun p => FV (p.2, extendByZero T X₁ p.2 p.1) := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc 0 T
      · simp only [extendByZero, Set.indicator_apply, Set.mem_setOf_eq, if_pos hp]
        exact hZ₂F _ hp _
      · simp only [extendByZero, Set.indicator_apply, Set.mem_setOf_eq, if_neg hp]
    rw [heq]
    exact (hFV.measurable.comp (measurable_snd.prodMk (hX₁p.measurable_extendByZero hT0))).indicator
      (measurableSet_Icc.preimage measurable_snd)
  have hZ₂p : ProgressiveOn S.filtration T Z₂ := by
    intro t ht
    have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => Z₂ s p.1) p.2) =
        {p : Ω × ℝ | p.2 ∈ Set.Icc 0 t}.indicator
          fun p => FV (p.2, (Set.Icc 0 t).indicator (fun s => X₁ s p.1) p.2) := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc 0 t
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_pos hp]
        exact hZ₂F _ ⟨hp.1, hp.2.trans ht.2⟩ _
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_neg hp]
    rw [heq]
    letI : MeasurableSpace Ω := S.filtration t
    exact ((hFV.measurable.comp (measurable_snd.prodMk (hX₁p t ht).measurable)).indicator
      (measurableSet_Icc.preimage measurable_snd)).stronglyMeasurable
  have hZ₂ae : ∀ t ∈ Set.Icc 0 T, Z₂ t =ᵐ[P] Z t := by
    intro t ht
    filter_upwards [hX₁ae t ht, hVZ t ht] with ω h1 h2
    simp only [hZ₂def, h1, h2, hμdef]
  have hZ₂Z : AeEqOn P T Z₂ Z := aeEqOn_of_forall_ae_eq hZ₂m hsol.Z_mem.measurable hZ₂ae
  have hZ₂sq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z₂ s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z₂ s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z s ω‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hZ₂Z.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := hsol.Z_mem.sq_integrable
  have hZ₂I : IsItoIntegrand P S.filtration T Z₂ := ⟨hZ₂m, hZ₂p, hZ₂sq⟩
  have hZ₂2 : ∀ s ∈ Set.Icc 0 T, MemLp (Z₂ s) 2 P := by
    intro s hs
    have hX1s : MemLp (X₁ s) 2 P := (hX2 s hs).ae_eq (hX₁ae s hs).symm
    have hm : AEStronglyMeasurable (Z₂ s) P := by
      have : Z₂ s = fun ω => FV (s, X₁ s ω) := funext (hZ₂F s hs)
      rw [this]
      exact (hFV.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hX1s.1
    have hg : MemLp ((fun _ => ‖V s 0 (μ s)‖) + fun ω => |K₂| * ‖X₁ s ω‖) 2 P :=
      (memLp_const ‖V s 0 (μ s)‖).add (hX1s.norm.const_mul |K₂|)
    refine MemLp.of_le hg hm (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]
    haveI := (hμ s hs).1
    have hl := (hK₂' s hs (X₁ s ω) 0 (μ s) (hμ s hs) (μ s) (hμ s hs)).2
    rw [wasserstein2_self, ENNReal.toReal_zero, add_zero, sub_zero] at hl
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖Z₂ s ω‖ ≤ ‖V s 0 (μ s)‖ + ‖V s (X₁ s ω) (μ s) - V s 0 (μ s)‖ := norm_le_insert' _ _
      _ ≤ ‖V s 0 (μ s)‖ + |K₂| * ‖X₁ s ω‖ := by
          gcongr
          exact hl.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  -- `(X₁, Y₁, Z₂)` solves (1.1)
  have hXm := hX₁p.measurable_extendByZero hT0
  have hYm := hY₁p.measurable_extendByZero hT0
  have hXe : AeEqOn P T X₁ X := aeEqOn_of_forall_ae_eq hXm hsol.X_mem.measurable hX₁ae
  have hYe : AeEqOn P T Y₁ Y := aeEqOn_of_forall_ae_eq hYm hsol.Y_mem.measurable hY₁ae
  have hP2 : ∀ s ∈ Set.Icc 0 T, law P (tripleProcess X₁ Y₁ Z₂ s) ∈ P2 (Triple n m d) :=
    fun s hs => law_mem_P2 (memLp_tripleMk ((hX2 s hs).ae_eq (hX₁ae s hs).symm)
      ((hY2 s hs).ae_eq (hY₁ae s hs).symm) (hZ₂2 s hs))
  have hlaw := law_tripleProcess_ae_eq hX₁ae hY₁ae hsol.Z_mem.measurable hZ₂m hZ₂Z
  have hb := AeEqOn.coeff₃ gen.b hXe hYe hZ₂Z hlaw
  have hσ := AeEqOn.coeff₃ gen.σ hXe hYe hZ₂Z hlaw
  have hf := AeEqOn.coeff₃ gen.f hXe hYe hZ₂Z hlaw
  have hcongr : ∀ {F : Type} [NormedAddCommGroup F] {U₁ U₂ : ℝ → Ω → F}, AeEqOn P T U₁ U₂ →
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U₁ s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U₂ s ω‖ₑ ^ 2 ∂volume ∂P := fun hU =>
    lintegral_congr_ae (hU.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
      simp only [hs]))
  have hsqX : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X₁ s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [hcongr hXe]; exact hsol.X_mem.sq_integrable
  have hsqY : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y₁ s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [hcongr hYe]; exact hsol.Y_mem.sq_integrable
  have hsqσ : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X₁ Y₁ Z₂ s ω)
      (law P (tripleProcess X₁ Y₁ Z₂ s))‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    rw [hcongr hσ]; exact hsol.σ_mem.sq_integrable
  have hσ' := isItoIntegrand_σ_of_isMeasurableLawσ
    (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hgen hρ hX₁p hY₁p hZ₂p hP2
    hsqσ
  have hXT : X₁ T =ᵐ[P] X T := hX₁ae T ⟨hT0, le_rfl⟩
  have hlawT : law P (X₁ T) = law P (X T) := Measure.map_congr hXT
  have hTI : T ∈ Set.Icc 0 T := ⟨hT0, le_rfl⟩
  have hsol₁ : SolvesMVFBSDE S T ξ₀ gen X₁ Y₁ Z₂ := by
    refine ⟨⟨hX₁ad, hXm, hsqX⟩, ⟨hY₁ad, hYm, hsqY⟩, hZ₂I, hσ', ?_, ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · filter_upwards [hsol.b_integrable, hb] with ω h1 h2
      exact h1.congr (h2.mono fun s hs => hs.symm)
    · filter_upwards [hsol.f_integrable, hf] with ω h1 h2
      exact h1.congr (h2.mono fun s hs => hs.symm)
    · filter_upwards [hX₁ae t ht, hsol.forward t ht, S.itoIntegralM2_ae_eq hsol.σ_mem hσ' hσ ht,
        hb] with ω h0 h1 h2 h3
      rw [h0, h1, h2, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc le_rfl ht.2) h3)]
    · filter_upwards [hY₁ae t ht, hsol.backward t ht, S.itoIntegralM2_ae_eq hsol.Z_mem hZ₂I hZ₂Z ht,
        S.itoIntegralM2_ae_eq hsol.Z_mem hZ₂I hZ₂Z hTI, hf, hXT] with ω h0 h1 h2 h3 h4 h5
      rw [h0, h1, h2, h3, hlawT, h5, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc ht.1 le_rfl) h4)]
  -- the decoupling fields along `(X₁, Y₁, Z₂)`
  have hUY₁ : ∀ t ∈ Set.Icc 0 T, Y₁ t =ᵐ[P] fun ω => U t (X₁ t ω) (law P (X₁ t)) := by
    intro t ht
    rw [hlawX₁ t ht]
    filter_upwards [hY₁ae t ht, hUY t ht, hX₁ae t ht] with ω h1 h2 h3
    rw [h1, h2, h3]
  have hVZ₂ : ∀ t ∈ Set.Icc 0 T, Z₂ t =ᵐ[P] fun ω => V t (X₁ t ω) (law P (X₁ t)) := by
    intro t ht
    rw [hlawX₁ t ht]
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH ρ hρ X₁ Y₁ Z₂ hsol₁
    U V hUY₁ hVZ₂ ⟨K₁, hK₁'⟩ ⟨K₂, hK₂'⟩
  refine ⟨C, hC, N₀, fun N h1 h2 => ?_⟩
  have := hN N h1 h2
  rwa [pathRegularity_congr_modification _ hT0 hX₁ae hY₁ae, pathRegularity_congr _ hT0 hZ₂Z]
    at this

end MVFBSDE.PaperSpec
