/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.HorizonM2
import MVFBSDEContinuous.Horizon.SolutionM2Weak

/-!
# The solution class with the diffusion read up to a null set

`PaperSolutionAE` asks the diffusion along the solution to agree `dt ⊗ dP`-almost everywhere on
`[0, T]` with a process in `ℳ²`, where `PaperSolution` asks it to lie in `ℳ²`. This file shows
that the weaker class loses nothing for the statements of Section 4.

* `PaperSolution.paperSolutionAE`: every `PaperSolution` is a `PaperSolutionAE`.
* `PaperSolutionAE.memLp_X_Y`: under (H.1) and (H.2), `X_t, Y_t ∈ L²` at every `t ∈ [0, T]`.
* `PaperSolutionAE.exists_paperSolution`: under (H.1), (H.2), adapted coefficients and the joint
  measurability of the diffusion for the Borel σ-algebra of `𝒲₂`, the process `Z'` equal to `Z`
  at the times `t` with `𝔼|Z_t|² < ∞` and to `0` at the others (a Borel set of times, of full
  measure in `[0, T]`) is equal to `Z` `dt ⊗ dP`-almost everywhere and `(X, Y, Z')` is a
  `PaperSolution`; `Z'_t = Z_t` at every `t ∈ [0, T]` with `Z_t ∈ L²`.
* `invariant_of_aeEqOn`: `ERR_π`, `ERR`, `R_π` and `Z̄_i` are unchanged when `Z` is replaced by a
  process equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`.
* `memLp_of_decoupling`: `Z_t ∈ L²` when `Z_t = 𝒱(t, X_t, ℙ_{X_t})` almost surely with `𝒱`
  Lipschitz on `ℝ^n × 𝒫₂` and `X_t ∈ L²`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}
  {T : ℝ} {S : Bridges.BrownianSettingOn P T d} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
  {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- Every solution in the paper's class `PaperSolution` is a solution in `PaperSolutionAE`. -/
theorem PaperSolution.paperSolutionAE (h : PaperSolution S ξ₀ gen X Y Z) :
    PaperSolutionAE S ξ₀ gen X Y Z :=
  ⟨h.X_mem, h.Y_mem, h.Z_mem, ⟨_, h.σ_mem, Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => rfl⟩, h.b_integrable, h.f_integrable, h.forward, h.backward⟩

/-- For a solution in `PaperSolutionAE`, the forward Itô integral is also the Itô integral of
every process equal to the evaluated diffusion `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
theorem PaperSolutionAE.forward_of_aeEqOn (h : PaperSolutionAE S ξ₀ gen X Y Z)
    {D : ℝ → Ω → Mat n d} (hD : AeEqOn P T D fun s ω =>
      gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) :
    ∀ t ∈ Set.Icc 0 T, ∃ J : Ω → Vec n, IsMatItoIntegralAt P S.filtration T S.W D t J ∧
      X t =ᵐ[P] fun ω => ξ₀ ω
        + (∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω)
            (law P (tripleProcess X Y Z s)))
        + J ω := by
  intro t ht
  obtain ⟨J, hJ, hXJ⟩ := h.forward t ht
  exact ⟨J, isMatItoIntegralAt_congr ht hD hJ, hXJ⟩

open MVFBSDE.ItoStep MVFBSDE.PathReg

section Transfer

variable [IsProbabilityMeasure P]

/-- Under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) on `[0, T]` in `PaperSolutionAE`,
`𝔼 ∫_0^T |b(s, Θ_s, ℙ_{Θ_s})|² ds` and `𝔼 ∫_0^T |f(s, Θ_s, ℙ_{Θ_s})|² ds` are finite. -/
lemma PaperSolutionAE.lintegral_drift_driver_lt_top (hT : 0 < T)
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : PaperSolutionAE S ξ₀ gen X Y Z) :
    (∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P < ∞) ∧
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.f ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  set 𝓕 := S.filtration with h𝓕
  have hL : 0 ≤ L := hH.lipschitz.nonneg
  obtain ⟨Z₁, hZ₁, hZ₁ae'⟩ := h.Z_mem.exists_isItoIntegrand_ae_eq
  have hZ₁ae : AeEqOn P T Z₁ Z := hZ₁ae'
  have hgb : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) := by
    filter_upwards [hρ.ae, hH.lipschitz.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).1, fun t ht => (hl.1 t ht).1⟩
  have hgf : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) := by
    filter_upwards [hρ.ae, hH.lipschitz.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.2, fun t ht => (hl.1 t ht).2.2⟩
  obtain ⟨rb, hrb, βb, hβbm, hβbi, hbb⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgb
    (fun t ht => (hH.integrable.coeff.b t ht).1.mono (𝓕.le t))
    (fun t ht => (hH.integrable.coeff.b t ht).2)
  obtain ⟨rf, hrf, βf, hβfm, hβfi, hbf⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgf
    (fun t ht => (hH.integrable.coeff.f t ht).1.mono (𝓕.le t))
    (fun t ht => (hH.integrable.coeff.f t ht).2)
  have hΘn := (lintegral_tripleExt_lt_top h.X_mem h.Y_mem hZ₁).ne
  have hb1 := lintegral_coeff_sq_le hbb hβbm h.X_mem h.Y_mem hZ₁ le_rfl le_rfl
  have hf1 := lintegral_coeff_sq_le hbf hβfm h.X_mem h.Y_mem hZ₁ le_rfl le_rfl
  have hbe := hZ₁ae.coeff (X := X) (Y := Y) gen.b h.Z_mem.measurable hZ₁.measurable
  have hfe := hZ₁ae.coeff (X := X) (Y := Y) gen.f h.Z_mem.measurable hZ₁.measurable
  have hcongr : ∀ {F : Type _} [NormedAddCommGroup F] {U V : ℝ → Ω → F}, AeEqOn P T U V →
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P := fun hUV =>
    lintegral_congr_ae (hUV.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
      simp only [hs]))
  have hrb' := hrb.ne
  have hrf' := hrf.ne
  have hβbi' := hβbi.ne
  have hβfi' := hβfi.ne
  refine ⟨?_, ?_⟩
  · rw [hcongr hbe]
    refine hb1.trans_lt (lt_top_iff_ne_top.2 ?_)
    finiteness
  · rw [hcongr hfe]
    refine hf1.trans_lt (lt_top_iff_ne_top.2 ?_)
    finiteness

/-- Under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) on `[0, T]` in `PaperSolutionAE`,
`X_t` and `Y_t` are square integrable at every `t ∈ [0, T]`. -/
lemma PaperSolutionAE.memLp_X_Y (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : PaperSolutionAE S ξ₀ gen X Y Z) :
    (∀ t ∈ Set.Icc 0 T, MemLp (X t) 2 P) ∧ ∀ t ∈ Set.Icc 0 T, MemLp (Y t) 2 P := by
  set 𝓕 := S.filtration with h𝓕
  obtain ⟨hbint, hfint⟩ := h.lintegral_drift_driver_lt_top hT hH hρ
  obtain ⟨D, hD, hDae⟩ := h.σ_mem
  have hξ : MemLp ξ₀ 2 P := hH.integrable.init.2
  have hξm : AEStronglyMeasurable ξ₀ P := hξ.1
  have hX2 : ∀ t ∈ Set.Icc 0 T, MemLp (X t) 2 P := by
    intro t ht
    obtain ⟨J, hJ, hXJ⟩ := h.forward t ht
    set B : Ω → Vec n := fun ω => ∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s)) with hBdef
    have hI2 := S.memLp_of_isMatItoIntegralAt hT hD ht (isMatItoIntegralAt_congr ht hDae hJ)
    have hBae : B =ᵐ[P] fun ω => X t ω - ξ₀ ω - J ω := by
      filter_upwards [hXJ] with ω hω
      rw [hω]
      simp only [hBdef]
      abel
    have hBm : AEStronglyMeasurable B P :=
      ((((h.X_mem.adapted t ht).mono (𝓕.le t)).aestronglyMeasurable.sub hξm).sub
        hI2.1).congr hBae.symm
    have hBsq : meanSq P B < ∞ := by
      refine (meanSq_setIntegral_le (a := 0) (b := t) h.b_integrable le_rfl ht.2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
        (Set.Icc_subset_Icc le_rfl ht.2)) hbint
    have hB2 : MemLp B 2 P := memLp_of_meanSq_lt_top hBm hBsq
    refine ((hξ.add hB2).add hI2).ae_eq ?_
    filter_upwards [hXJ] with ω hω
    rw [hω]
    rfl
  refine ⟨hX2, fun t ht => ?_⟩
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  obtain ⟨JT, Jt, hJT, hJt, hYJ⟩ := h.backward t ht
  have hXT := hX2 T hTI
  have hν : law P (X T) ∈ P2 (Vec n) := law_mem_P2 hXT
  set w : ℝ := (wasserstein2 (law P (X T)) (Measure.dirac 0)).toReal with hw
  set gT : Ω → Vec m := fun ω => gen.g ω (X T ω) (law P (X T)) with hgTdef
  have hgTm : AEStronglyMeasurable gT P := by
    have h1 := hH.measurable.g _ hν
    exact (h1.comp (measurable_id.prodMk
      ((h.X_mem.adapted T hTI).mono (𝓕.le T)).measurable)).aestronglyMeasurable
  have hg0 : MemLp (fun ω => gen.g ω 0 (Measure.dirac 0)) 2 P := hH.integrable.coeff.g.2
  have hgT2 : MemLp gT 2 P := by
    refine (hg0.norm.add ((hXT.norm.add (memLp_const w)).const_mul L)).of_le hgTm ?_
    filter_upwards [hH.lipschitz.ae] with ω hω
    have hlip := hω.2 (X T ω) 0 (law P (X T)) hν (Measure.dirac 0) dirac_zero_mem_P2
    have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
    have hL : 0 ≤ L := hH.lipschitz.nonneg
    have hpos : 0 ≤ ‖gen.g ω 0 (Measure.dirac 0)‖ + L * (‖X T ω‖ + w) := by positivity
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hpos]
    calc ‖gT ω‖ = ‖(gT ω - gen.g ω 0 (Measure.dirac 0)) + gen.g ω 0 (Measure.dirac 0)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖gT ω - gen.g ω 0 (Measure.dirac 0)‖ + ‖gen.g ω 0 (Measure.dirac 0)‖ :=
          norm_add_le _ _
      _ ≤ L * (‖X T ω - 0‖ + w) + ‖gen.g ω 0 (Measure.dirac 0)‖ := by gcongr
      _ = ‖gen.g ω 0 (Measure.dirac 0)‖ + L * (‖X T ω‖ + w) := by rw [sub_zero]; ring
  set F : Ω → Vec m := fun ω => ∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω)
    (law P (tripleProcess X Y Z s)) with hFdef
  have hIT := S.memLp_of_isMatItoIntegralAt hT h.Z_mem hTI hJT
  have hIt := S.memLp_of_isMatItoIntegralAt hT h.Z_mem ht hJt
  have hFae : F =ᵐ[P] fun ω => Y t ω - gT ω + (JT ω - Jt ω) := by
    filter_upwards [hYJ] with ω hω
    rw [hω]
    simp only [hFdef, hgTdef]
    abel
  have hFm : AEStronglyMeasurable F P :=
    ((((h.Y_mem.adapted t ht).mono (𝓕.le t)).aestronglyMeasurable.sub hgTm).add
      (hIT.1.sub hIt.1)).congr hFae.symm
  have hFsq : meanSq P F < ∞ := by
    refine (meanSq_setIntegral_le (a := t) (b := T) h.f_integrable ht.1 le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc ht.1 le_rfl)) hfint
  have hF2 : MemLp F 2 P := memLp_of_meanSq_lt_top hFm hFsq
  refine ((hgT2.add hF2).sub (hIT.sub hIt)).ae_eq ?_
  filter_upwards [hYJ] with ω hω
  rw [hω]
  rfl

/-- A solution `(X, Y, Z)` of (1.1) on `[0, T]` in `PaperSolutionAE`, under (H.1), (H.2),
`Generator.IsAdapted` and `Generator.IsJointlyMeasurableLawσW2`, gives a solution `(X, Y, Z')`
in `PaperSolution` with the same `X` and `Y`, where `Z'` is `Z` at the times `t ∈ [0, T]` with
`𝔼|Z_t|² < ∞` and `0` at the others: `Z' = Z` `dt ⊗ dP`-almost everywhere on `[0, T]`, and
`Z'_t = Z_t` at every `t ∈ [0, T]` with `Z_t ∈ L²`. -/
theorem PaperSolutionAE.exists_paperSolution (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (hAd : gen.IsAdapted S.filtration T)
    (hjoint : gen.IsJointlyMeasurableLawσW2 T) (h : PaperSolutionAE S ξ₀ gen X Y Z) :
    ∃ Z' : ℝ → Ω → Mat m d, AeEqOn P T Z' Z ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (Z t) 2 P → Z' t = Z t) ∧
      PaperSolution S ξ₀ gen X Y Z' := by
  have hT0 := hT.le
  have hgen : gen.IsMeasurableLawσ S.filtration T :=
    Generator.isMeasurableLawσ_of_isAdapted_w2
      (fun _ hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hjoint hAd hH.lipschitz
  obtain ⟨hX2, hY2⟩ := h.memLp_X_Y hT hH hρ
  obtain ⟨D, hD, hDae⟩ := h.σ_mem
  -- `Z` set to zero at the times where it is not square integrable
  set Gs : Set ℝ := {s | ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P < ∞} with hGsdef
  have hmeasG : Measurable fun s => ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P :=
    (h.Z_mem.measurable.enorm.pow_const 2).lintegral_prod_left'
  have hGs : MeasurableSet Gs := measurableSet_lt hmeasG measurable_const
  have hGae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), s ∈ Gs := by
    have hint := lintegral_meanSq_lt_top' (P := P) h.Z_mem.measurable h.Z_mem.sq_integrable
    have heq : ∀ s ∈ Set.Icc 0 T, meanSq P (Z s) = ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P := by
      intro s hs; simp [meanSq, extendByZero, Set.indicator_of_mem hs]
    have hint' : ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P < ∞ := by
      rwa [← setLIntegral_congr_fun measurableSet_Icc heq]
    filter_upwards [ae_lt_top hmeasG hint'.ne] with s hs using hs
  set Z' : ℝ → Ω → Mat m d := fun s ω => Gs.indicator (fun s => Z s ω) s with hZ'def
  have hZ'mem : InM2 P S.filtration T Z' := by
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · by_cases h2 : t ∈ Gs
      · have heq : Z' t = Z t := by funext ω; simp [hZ'def, Set.indicator_of_mem h2]
        rw [heq]
        exact h.Z_mem.adapted t ht
      · have heq : Z' t = fun _ => 0 := by funext ω; simp [hZ'def, Set.indicator_of_notMem h2]
        rw [heq]
        exact stronglyMeasurable_const
    · have heq : (fun p : Ω × ℝ => extendByZero T Z' p.2 p.1) =
          (Prod.snd ⁻¹' Gs).indicator fun p : Ω × ℝ => extendByZero T Z p.2 p.1 := by
        funext p
        by_cases h1 : p.2 ∈ Set.Icc 0 T <;> by_cases h2 : p.2 ∈ Gs <;>
          simp [extendByZero, hZ'def, h1, h2]
      rw [heq]
      exact h.Z_mem.measurable.indicator (measurable_snd hGs)
    · refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => ?_)
        h.Z_mem.sq_integrable
      by_cases h2 : s ∈ Gs
      · simp [hZ'def, h2]
      · simp [hZ'def, h2]
  have hZae : AeEqOn P T Z' Z := by
    refine Eventually.of_forall fun ω => ?_
    filter_upwards [hGae] with s h2
    simp only [hZ'def, Set.indicator_of_mem h2]
  have hZ'2 : ∀ s ∈ Set.Icc 0 T, MemLp (Z' s) 2 P := by
    intro s hs
    by_cases h2 : s ∈ Gs
    · have heq : Z' s = fun ω => extendByZero T Z s ω := by
        funext ω; simp [hZ'def, extendByZero, Set.indicator_of_mem h2, Set.indicator_of_mem hs]
      rw [heq]
      exact memLp_of_meanSq_lt_top
        (h.Z_mem.measurable.comp measurable_prodMk_right).aestronglyMeasurable h2
    · have heq : Z' s = fun _ => 0 := by
        funext ω; simp [hZ'def, Set.indicator_of_notMem h2]
      rw [heq]
      exact memLp_const 0
  have hfix : ∀ t ∈ Set.Icc 0 T, MemLp (Z t) 2 P → Z' t = Z t := by
    intro t ht hZt
    have h2 : t ∈ Gs := by
      have h3 := meanSq_lt_top_of_memLp hZt
      simp only [hGsdef, Set.mem_setOf_eq, extendByZero, Set.indicator_of_mem ht]
      exact h3
    funext ω
    simp [hZ'def, Set.indicator_of_mem h2]
  have hP2 : ∀ s ∈ Set.Icc 0 T, law P (tripleProcess X Y Z' s) ∈ P2 (Triple n m d) :=
    fun s hs => law_mem_P2 (memLp_tripleMk (hX2 s hs) (hY2 s hs) (hZ'2 s hs))
  have hb := AeEqOn.coeff (X := X) (Y := Y) gen.b h.Z_mem.measurable hZ'mem.measurable hZae
  have hσ := AeEqOn.coeff (X := X) (Y := Y) gen.σ h.Z_mem.measurable hZ'mem.measurable hZae
  have hf := AeEqOn.coeff (X := X) (Y := Y) gen.f h.Z_mem.measurable hZ'mem.measurable hZae
  -- the diffusion along `(X, Y, Z')` lies in `ℳ²`
  have hσmem : InM2 P S.filtration T fun s ω =>
      gen.σ ω s (tripleProcess X Y Z' s ω) (law P (tripleProcess X Y Z' s)) := by
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · have hΘ : Measurable[S.filtration t] (tripleProcess X Y Z' t) :=
        Triple.continuous_mk.measurable.comp ((h.X_mem.adapted t ht).measurable.prodMk
          ((h.Y_mem.adapted t ht).measurable.prodMk (hZ'mem.adapted t ht).measurable))
      have h1 := hgen.adapted t ht
      set ν₀ : P2Law n m d := ⟨law P (tripleProcess X Y Z' t), hP2 t ht⟩ with hν₀
      letI : MeasurableSpace Ω := S.filtration t
      have hq : Measurable fun ω => ((ω, tripleProcess X Y Z' t ω), ν₀) :=
        (measurable_id.prodMk hΘ).prodMk measurable_const
      exact (h1.comp hq).stronglyMeasurable
    · set Θe : Ω × ℝ → Triple n m d := fun p => Triple.mk (extendByZero T X p.2 p.1)
        (extendByZero T Y p.2 p.1) (extendByZero T Z' p.2 p.1) with hΘedef
      have hΘe : Measurable Θe := Triple.continuous_mk.measurable.comp
        (h.X_mem.measurable.prodMk (h.Y_mem.measurable.prodMk hZ'mem.measurable))
      set ν : ℝ → Measure (Triple n m d) := fun s => law P fun ω => Θe (ω, s) with hνdef
      have hν : Measurable ν := measurable_law_section hΘe
      have hΘs : ∀ s ∈ Set.Icc 0 T, (fun ω => Θe (ω, s)) = tripleProcess X Y Z' s := by
        intro s hs
        funext ω
        simp only [hΘedef, extendByZero, Set.indicator_of_mem hs, tripleProcess]
      have hνP2 : ∀ s, ν s ∈ P2 (Triple n m d) := by
        intro s
        by_cases hs : s ∈ Set.Icc 0 T
        · simp only [hνdef]
          rw [hΘs s hs]
          exact hP2 s hs
        · have h0 : (fun ω => Θe (ω, s)) = fun _ => Triple.mk 0 0 0 := by
            funext ω
            simp only [hΘedef, extendByZero, Set.indicator_of_notMem hs]
          simp only [hνdef]
          rw [h0]
          exact law_mem_P2 (memLp_const _)
      set νP : ℝ → P2Law n m d := fun s => ⟨ν s, hνP2 s⟩ with hνPdef
      have hνP : Measurable νP := hν.subtype_mk
      have hq : Measurable fun p : Ω × ℝ => (p, (Θe p, νP p.2)) :=
        measurable_id.prodMk (hΘe.prodMk (hνP.comp measurable_snd))
      have heq : (fun p : Ω × ℝ => extendByZero T (fun s ω =>
          gen.σ ω s (tripleProcess X Y Z' s ω) (law P (tripleProcess X Y Z' s))) p.2 p.1) =
          (fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
            (Set.Icc 0 T).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2.1) q.1.2) ∘
            fun p : Ω × ℝ => (p, (Θe p, νP p.2)) := by
        funext p
        by_cases hp : p.2 ∈ Set.Icc 0 T
        · simp only [extendByZero, Function.comp, Set.indicator_of_mem hp, hνPdef, hνdef]
          rw [hΘs p.2 hp, ← congrFun (hΘs p.2 hp) p.1]
        · simp only [extendByZero, Function.comp, Set.indicator_of_notMem hp]
      rw [heq]
      exact hgen.joint.comp hq
    · have hcongr : ∀ {F : Type _} [NormedAddCommGroup F] {U V : ℝ → Ω → F}, AeEqOn P T U V →
          ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V s ω‖ₑ ^ 2 ∂volume ∂P
            = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P := fun hUV =>
        lintegral_congr_ae (hUV.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
          simp only [hs]))
      have hDae' : AeEqOn P T D fun s ω =>
          gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)) := hDae
      rw [← hcongr hσ, hcongr hDae']
      exact hD.sq_integrable
  have hTI : T ∈ Set.Icc 0 T := ⟨hT0, le_rfl⟩
  refine ⟨Z', hZae, hfix, ⟨h.X_mem, h.Y_mem, hZ'mem, hσmem, ?_, ?_, fun t ht => ?_,
    fun t ht => ?_⟩⟩
  · filter_upwards [h.b_integrable, hb] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [h.f_integrable, hf] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · obtain ⟨J, hJ, hXJ⟩ := h.forward t ht
    refine ⟨J, isMatItoIntegralAt_congr ht hσ hJ, ?_⟩
    filter_upwards [hXJ, hb] with ω h1 h3
    rw [h1, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc le_rfl ht.2) h3)]
  · obtain ⟨JT, Jt, hJT, hJt, hYJ⟩ := h.backward t ht
    refine ⟨JT, Jt, isMatItoIntegralAt_congr hTI hZae hJT, isMatItoIntegralAt_congr ht hZae hJt,
      ?_⟩
    filter_upwards [hYJ, hf] with ω h1 h4
    rw [h1, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc ht.1 le_rfl) h4)]

end Transfer

/-- `ERR_π`, `ERR`, `R_π` and the conditional averages `Z̄_i` are unchanged when `Z` is replaced by
a process `Z'` equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
theorem invariant_of_aeEqOn (𝓕 : MeasureTheory.Filtration ℝ m0) (hT : 0 ≤ T)
    {Z' : ℝ → Ω → Mat m d} (hZ : AeEqOn P T Z' Z) :
    (∀ (N : ℕ) (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
      (Zh : Fin N → Ω → Mat m d),
      errGrid P 𝓕 T N X Y Z' Xh Yh Zh = errGrid P 𝓕 T N X Y Z Xh Yh Zh) ∧
    (∀ (N : ℕ) (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
      (Zh : Fin N → Ω → Mat m d),
      errCont P T N X Y Z' Xh Yh Zh = errCont P T N X Y Z Xh Yh Zh) ∧
    (∀ N : ℕ, pathRegularity P 𝓕 T N X Y Z' = pathRegularity P 𝓕 T N X Y Z) ∧
    (∀ (N : ℕ) (i : Fin N), zBar P 𝓕 T N Z' i =ᵐ[P] zBar P 𝓕 T N Z i) :=
  ⟨fun _ Xh Yh Zh => errGrid_congr 𝓕 hT hZ Xh Yh Zh, fun _ Xh Yh Zh => errCont_congr hT hZ Xh Yh Zh,
    fun _ => pathRegularity_congr 𝓕 hT hZ, fun _ i => zBar_congr_ae 𝓕 hT hZ i⟩

/-- If `Z_t = 𝒱(X_t, ℙ_{X_t})` almost surely, with `𝒱` Lipschitz on `ℝ^n × 𝒫₂` for `𝒲₂`,
`X_t ∈ L²` and `Z_t` almost everywhere strongly measurable, then `Z_t ∈ L²`. -/
theorem memLp_of_decoupling [IsProbabilityMeasure P] {U : Ω → Vec n} (hU : MemLp U 2 P)
    {W : Ω → Mat m d} (hW : AEStronglyMeasurable W P)
    {V : Vec n → Measure (Vec n) → Mat m d} {K : ℝ}
    (hV : ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
      ‖V x μ - V x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal))
    (hWV : W =ᵐ[P] fun ω => V (U ω) (law P U)) : MemLp W 2 P := by
  have hν : law P U ∈ P2 (Vec n) := law_mem_P2 hU
  set w : ℝ := (wasserstein2 (law P U) (Measure.dirac 0)).toReal with hw
  set c : ℝ := ‖V 0 (Measure.dirac 0)‖ with hc
  refine ((memLp_const c).add ((hU.norm.add (memLp_const w)).const_mul K)).of_le hW ?_
  filter_upwards [hWV] with ω hω
  have hlip := hV (U ω) 0 (law P U) hν (Measure.dirac 0) dirac_zero_mem_P2
  rw [hω]
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.add_apply]
  calc ‖V (U ω) (law P U)‖
      = ‖(V (U ω) (law P U) - V 0 (Measure.dirac 0)) + V 0 (Measure.dirac 0)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖V (U ω) (law P U) - V 0 (Measure.dirac 0)‖ + ‖V 0 (Measure.dirac 0)‖ := norm_add_le _ _
    _ ≤ K * (‖U ω - 0‖ + w) + c := by gcongr
    _ = c + K * (‖U ω‖ + w) := by rw [sub_zero]; ring

end MVFBSDE
