/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PathRegularity.Increments

/-!
# Moments of a solution of (1.1) and of its coefficients

For processes `X, Y ∈ ℳ²(0, T)` and an Itô integrand `Z`, the triple `Θ = (X, Y, Z)` satisfies
`𝔼 ∫_0^T |Θ_s|² ds < ∞`, so its law is in `𝒫₂` at almost every time; the coefficients along `Θ`
then satisfy `𝔼 ∫_a^b |φ(s, Θ_s, ℙ_{Θ_s})|² ds ≤ 2 (2 r² (b - a) + 2 c 𝔼 ∫_a^b |Θ_s|² ds)
+ (b - a) 𝔼 β`. The lagged averages of the paths of `Z` are adapted and square integrable.

* `lintegral_tripleExt_lt_top`, `ae_law_mem_P2`.
* `lintegral_coeff_sq_le`.
* `stronglyMeasurable_lagAvg`, `memLp_lagAvg`, `measurable_lagDefect`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE.PathReg

open MVFBSDE.ItoStep

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0} {n m d : ℕ}

omit [IsProbabilityMeasure P] in
/-- On `[a, b] ⊆ [0, T]` a process agrees with its extension by zero. -/
lemma lintegral_Icc_extendByZero {E : Type*} [NormedAddCommGroup E] {T : ℝ} (U : ℝ → Ω → E)
    {a b : ℝ} (ha : 0 ≤ a) (hbT : b ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖U s ω‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖extendByZero T U s ω‖ₑ ^ 2 ∂volume ∂P := by
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hs0 : s ∈ Set.Icc 0 T := ⟨ha.trans hs.1, hs.2.trans hbT⟩
  simp [extendByZero, Set.indicator_of_mem hs0]

omit [IsProbabilityMeasure P] in
/-- `𝔼 ∫_0^T |Θ_s|² ds < ∞` for `Θ = (X, Y, Z)`. -/
lemma lintegral_tripleExt_lt_top {T : ℝ} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : IsItoIntegrand P 𝓕 T Z) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  have hpt : ∀ p : Ω × ℝ, ‖tripleExt T X Y Z p‖ₑ ^ 2 = ‖extendByZero T X p.2 p.1‖ₑ ^ 2
      + ‖extendByZero T Y p.2 p.1‖ₑ ^ 2 + ‖extendByZero T Z p.2 p.1‖ₑ ^ 2 := by
    intro p
    simp only [tripleExt, enorm_sq_eq_ofReal, Triple.norm_sq_mk]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hmX := hX.measurable.enorm.pow_const 2
  have hmY := hY.measurable.enorm.pow_const 2
  have hXs : ∀ ω, Measurable fun s => ‖extendByZero T X s ω‖ₑ ^ 2 := fun ω =>
    (hX.measurable.comp measurable_prodMk_left).enorm.pow_const 2
  have hYs : ∀ ω, Measurable fun s => ‖extendByZero T Y s ω‖ₑ ^ 2 := fun ω =>
    (hY.measurable.comp measurable_prodMk_left).enorm.pow_const 2
  have hXo : Measurable fun ω => ∫⁻ s in Set.Icc 0 T, ‖extendByZero T X s ω‖ₑ ^ 2 :=
    hmX.lintegral_prod_right'
  have hYo : Measurable fun ω => ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Y s ω‖ₑ ^ 2 :=
    hmY.lintegral_prod_right'
  simp_rw [hpt]
  have hs : ∀ ω, ∫⁻ s in Set.Icc 0 T, (‖extendByZero T X s ω‖ₑ ^ 2
      + ‖extendByZero T Y s ω‖ₑ ^ 2 + ‖extendByZero T Z s ω‖ₑ ^ 2)
      = (∫⁻ s in Set.Icc 0 T, ‖extendByZero T X s ω‖ₑ ^ 2)
        + (∫⁻ s in Set.Icc 0 T, ‖extendByZero T Y s ω‖ₑ ^ 2)
        + ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Z s ω‖ₑ ^ 2 := fun ω => by
    rw [lintegral_add_left (show Measurable fun s => ‖extendByZero T X s ω‖ₑ ^ 2
      + ‖extendByZero T Y s ω‖ₑ ^ 2 from (hXs ω).add (hYs ω)), lintegral_add_left (hXs ω)]
  simp_rw [hs]
  rw [lintegral_add_left (show Measurable fun ω => (∫⁻ s in Set.Icc 0 T,
      ‖extendByZero T X s ω‖ₑ ^ 2) + ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Y s ω‖ₑ ^ 2
      from hXo.add hYo), lintegral_add_left hXo,
    ← lintegral_Icc_extendByZero X le_rfl le_rfl,
    ← lintegral_Icc_extendByZero Y le_rfl le_rfl, ← lintegral_Icc_extendByZero Z le_rfl le_rfl]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hX.sq_integrable, hY.sq_integrable⟩,
    hZ.sq_integrable⟩

/-- At almost every time of `[0, T]`, the law of `Θ_s = (X_s, Y_s, Z_s)` is in `𝒫₂`. -/
lemma ae_law_mem_P2 {T : ℝ} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : IsItoIntegrand P 𝓕 T Z) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), law P (tripleProcess X Y Z s) ∈ P2 (Triple n m d) := by
  have hΘm := measurable_tripleExt hX.measurable hY.measurable hZ.measurable
  have hmeas : Measurable fun s => ∫⁻ ω, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂P :=
    (hΘm.enorm.pow_const 2).lintegral_prod_left'
  have hint : ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂P < ∞ := by
    rw [← lintegral_lintegral_swap (hΘm.enorm.pow_const 2).aemeasurable]
    exact lintegral_tripleExt_lt_top hX hY hZ
  filter_upwards [ae_lt_top hmeas hint.ne, ae_restrict_mem measurableSet_Icc] with s hs hsT
  have hΘs : tripleProcess X Y Z s = fun ω => tripleExt T X Y Z (ω, s) :=
    funext fun ω => tripleProcess_eq_tripleExt X Y Z hsT ω
  refine law_mem_P2 (memLp_of_meanSq_lt_top ?_ ?_)
  · rw [hΘs]; exact (hΘm.comp measurable_prodMk_right).aestronglyMeasurable
  · rw [hΘs]; exact hs

/-- **The coefficient along the solution, integrated.** Under the bound of `exists_coeff_bound`,
for `0 ≤ a ≤ b ≤ T`,
`𝔼 ∫_a^b |φ(s, Θ_s, ℙ_{Θ_s})|² ≤ 2 (2 r² (b - a) + 2 c 𝔼 ∫_a^b |Θ_s|²) + (b - a) 𝔼 β`. -/
lemma lintegral_coeff_sq_le {F : Type*} [NormedAddCommGroup F]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F} {r c : ℝ≥0∞} {β : Ω → ℝ≥0∞}
    {T : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d, ∀ μ ∈ P2 (Triple n m d),
      ‖φ ω s θ μ‖ₑ ^ 2 ≤ 2 * (2 * r ^ 2 + c *
        (‖θ - 0‖ₑ ^ 2 + wasserstein2 μ (Measure.dirac 0) ^ 2)) + β ω)
    (hβ : Measurable β) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : IsItoIntegrand P 𝓕 T Z) {a b : ℝ} (ha : 0 ≤ a) (hbT : b ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖φ ω s (tripleProcess X Y Z s ω)
        (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P
      ≤ 2 * (2 * r ^ 2 * ENNReal.ofReal (b - a) + 2 * c *
          ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P)
        + ENNReal.ofReal (b - a) * ∫⁻ ω, β ω ∂P := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := fun x hx => ⟨ha.trans hx.1, hx.2.trans hbT⟩
  have hΘm := measurable_tripleExt hX.measurable hY.measurable hZ.measurable
  have h := ae_lintegral_coeff_sq_le hb measurableSet_Icc hsub (tripleProcess X Y Z)
    (tripleExt T X Y Z) hΘm (fun s hs ω => tripleProcess_eq_tripleExt X Y Z (hsub hs) ω)
    (ae_restrict_of_ae_restrict_of_subset hsub (ae_law_mem_P2 hX hY hZ))
  have hM := measurable_coeffMajorant (P := P) (Set.Icc a b) r c hΘm
    (measurable_const (a := (0 : Triple n m d)))
  refine (lintegral_mono_ae h).trans_eq ?_
  rw [lintegral_add_left (hM.const_mul 2), lintegral_const_mul _ hM,
    lintegral_const_mul _ hβ, lintegral_coeffMajorant _ r c hΘm measurable_const, Real.volume_Icc]
  simp only [sub_zero]

/-- The lagged averages of the paths of an Itô integrand are measurable in `ω`. -/
lemma measurable_lagAvg {T : ℝ} {Z : ℝ → Ω → Mat m d}
    (hZm : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1) (N k : ℕ) :
    Measurable fun ω => lagAvg T N (fun s => extendByZero T Z s ω) k := by
  unfold lagAvg
  split_ifs
  · exact measurable_const
  · exact ((hZm.stronglyMeasurable.integral_prod_right'
      (f := fun p : Ω × ℝ => extendByZero T Z p.2 p.1)
      (ν := volume.restrict (cellSet T N (k - 1)))).measurable).const_smul (stepSize T N)⁻¹

/-- `ω ↦ D_N(Z(ω))` is measurable. -/
lemma measurable_lagDefect {T : ℝ} {Z : ℝ → Ω → Mat m d}
    (hZm : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1) (N : ℕ) :
    Measurable fun ω => lagDefect T N (fun s => extendByZero T Z s ω) := by
  unfold lagDefect
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((hZm.sub ((measurable_lagAvg hZm N k).comp measurable_fst)).enorm.pow_const
    2).lintegral_prod_right'

omit [IsProbabilityMeasure P] in
/-- The lagged average on the `j`-th cell is `𝓕_{t_j}`-measurable. -/
lemma stronglyMeasurable_lagAvg {T : ℝ} (hT : 0 < T) {N : ℕ} {Z : ℝ → Ω → Mat m d}
    (hZ : IsItoIntegrand P 𝓕 T Z) (j : Fin N) :
    StronglyMeasurable[𝓕 (gridTime T N j)]
      fun ω => lagAvg T N (fun s => extendByZero T Z s ω) j := by
  unfold lagAvg
  split_ifs with h0
  · exact stronglyMeasurable_const
  · have htj : gridTime T N j ∈ Set.Icc 0 T :=
      ⟨gridTime_nonneg hT.le N j, gridTime_le_T hT (by omega)⟩
    have hint := @StronglyMeasurable.integral_prod_right' Ω ℝ (Mat m d) (𝓕 (gridTime T N j)) _
      (volume.restrict (cellSet T N ((j : ℕ) - 1))) _ _ _ _ (hZ.progressive _ htj)
    have hj1 : (j : ℕ) - 1 + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)
    have heq : (fun ω => ∫ s in cellSet T N ((j : ℕ) - 1), extendByZero T Z s ω)
        = fun ω => ∫ s in cellSet T N ((j : ℕ) - 1),
          (Set.Icc 0 (gridTime T N j)).indicator (fun s => Z s ω) s := by
      funext ω
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have hs' : s ∈ Set.Icc (gridTime T N ((j : ℕ) - 1)) (gridTime T N j) := by
        simpa [cellSet, hj1] using hs
      have hs0 : 0 ≤ s := (gridTime_nonneg hT.le N _).trans hs'.1
      have hsT : s ∈ Set.Icc 0 T := ⟨hs0, hs'.2.trans htj.2⟩
      simp [extendByZero, Set.indicator_of_mem hsT,
        Set.indicator_of_mem (show s ∈ Set.Icc 0 (gridTime T N j) from ⟨hs0, hs'.2⟩)]
    beta_reduce
    have heq2 : (fun ω => (stepSize T N)⁻¹ • ∫ s in cellSet T N ((j : ℕ) - 1),
        extendByZero T Z s ω) = fun ω => (stepSize T N)⁻¹ • ∫ s in cellSet T N ((j : ℕ) - 1),
          (Set.Icc 0 (gridTime T N j)).indicator (fun s => Z s ω) s :=
      funext fun ω => by rw [congrFun heq ω]
    rw [heq2]
    exact hint.const_smul (stepSize T N)⁻¹

omit [IsProbabilityMeasure P] in
/-- The lagged averages of the paths of an Itô integrand are square integrable. -/
lemma memLp_lagAvg {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {Z : ℝ → Ω → Mat m d}
    (hZ : IsItoIntegrand P 𝓕 T Z) (k : ℕ) (hk : k < N) :
    MemLp (fun ω => lagAvg T N (fun s => extendByZero T Z s ω) k) 2 P := by
  refine memLp_of_meanSq_lt_top (measurable_lagAvg hZ.measurable N k).aestronglyMeasurable ?_
  have hτ : 0 < stepSize T N := stepSize_pos' hT hN
  have hpt : ∀ ω, ‖lagAvg T N (fun s => extendByZero T Z s ω) k‖ₑ ^ 2
      ≤ ENNReal.ofReal (stepSize T N)⁻¹ *
        ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Z s ω‖ₑ ^ 2 := by
    intro ω
    by_cases h0 : k = 0
    · simp [lagAvg, h0]
    have hk' : k - 1 < N := by omega
    have hm : AEMeasurable (fun s => ‖extendByZero T Z s ω‖ₑ)
        (volume.restrict (cellSet T N (k - 1))) :=
      (hZ.measurable.comp measurable_prodMk_left).enorm.aemeasurable
    have h := ofReal_mul_enorm_avg_sq_le hT hN (k - 1) hm
    have hone : ENNReal.ofReal (stepSize T N)⁻¹ * ENNReal.ofReal (stepSize T N) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hτ.le), inv_mul_cancel₀ hτ.ne', ENNReal.ofReal_one]
    calc ‖lagAvg T N (fun s => extendByZero T Z s ω) k‖ₑ ^ 2
        = ENNReal.ofReal (stepSize T N)⁻¹ * (ENNReal.ofReal (stepSize T N) *
            ‖lagAvg T N (fun s => extendByZero T Z s ω) k‖ₑ ^ 2) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ ENNReal.ofReal (stepSize T N)⁻¹ *
            ∫⁻ s in cellSet T N (k - 1), ‖extendByZero T Z s ω‖ₑ ^ 2 := by
          gcongr
          simpa [lagAvg, h0] using h
      _ ≤ _ := by
          gcongr
          exact cellSet_subset hT hk'
  calc meanSq P (fun ω => lagAvg T N (fun s => extendByZero T Z s ω) k)
      ≤ ∫⁻ ω, ENNReal.ofReal (stepSize T N)⁻¹ *
          (∫⁻ s in Set.Icc 0 T, ‖extendByZero T Z s ω‖ₑ ^ 2) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (stepSize T N)⁻¹ *
          ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂volume ∂P :=
        lintegral_const_mul _ (hZ.measurable.enorm.pow_const 2).lintegral_prod_right'
    _ < ∞ := by
        rw [← lintegral_Icc_extendByZero Z le_rfl le_rfl]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ.sq_integrable

end MVFBSDE.PathReg
