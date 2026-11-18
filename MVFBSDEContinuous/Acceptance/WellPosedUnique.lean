/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.WellPosed
import MVFBSDEContinuous.Acceptance.Section4PaperAE
import MVFBSDEContinuous.Estimates.Triangle

/-!
# Uniqueness for the MV-FBSDE (1.1) under (H.1) and (H.2)

`fbsde_unique_timeRegular`: two solutions `(X, Y, Z)`, `(X', Y', Z')` of (1.1) in
`PaperSolutionAE` agree. For every large `N` the scheme (2.1) on `π_N`, driven by the grid values
of `W`, has a solution `u` (Theorem 2.5 with adapted coefficients). Proposition 4.1 and the
inequality `ERR ≤ 2 R_π + 2 ERR_π` bound `ERR(u)` against each solution by
`2 R_π + 2 C (ρ(τ_N)² + R_π)`, which tends to `0` (Remark 4.1 and (H.2)). The quasi-triangle
inequality through `u` then bounds `𝔼|X_t - X'_t|² + 𝔼|Y_t - Y'_t|²` at every `t ∈ [0, T]` and
`𝔼 ∫_0^T |Z_t - Z'_t|² dt` by a multiple of the two errors, so these vanish.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}

/-- For a jointly measurable `F`, any `F'` and an almost everywhere strongly measurable `c`,
`𝔼 ∫_I |F - F'|² ≤ 2 𝔼 ∫_I |F - c|² + 2 𝔼 ∫_I |F' - c|²`. -/
lemma lintegral_sub_sq_le_of_measurable [SFinite P] {F F' : Ω × ℝ → Mat m d}
    (hF : Measurable F) {c : Ω → Mat m d}
    (hc : AEStronglyMeasurable c P) (I : Set ℝ) :
    ∫⁻ ω, ∫⁻ t in I, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume ∂P
      ≤ 2 * ∫⁻ ω, ∫⁻ t in I, ‖F (ω, t) - c ω‖ₑ ^ 2 ∂volume ∂P
        + 2 * ∫⁻ ω, ∫⁻ t in I, ‖F' (ω, t) - c ω‖ₑ ^ 2 ∂volume ∂P := by
  have hpt : ∀ ω t, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2
      ≤ 2 * ‖F (ω, t) - c ω‖ₑ ^ 2 + 2 * ‖F' (ω, t) - c ω‖ₑ ^ 2 := by
    intro ω t
    have h := enorm_add_sq_le (F (ω, t) - c ω) (c ω - F' (ω, t))
    rwa [sub_add_sub_cancel, enorm_sub_rev (c ω)] at h
  have hinner : ∀ ω, ∫⁻ t in I, (2 * ‖F (ω, t) - c ω‖ₑ ^ 2 + 2 * ‖F' (ω, t) - c ω‖ₑ ^ 2) ∂volume
      = 2 * ∫⁻ t in I, ‖F (ω, t) - c ω‖ₑ ^ 2 ∂volume
        + 2 * ∫⁻ t in I, ‖F' (ω, t) - c ω‖ₑ ^ 2 ∂volume := by
    intro ω
    have hm : Measurable fun t => 2 * ‖F (ω, t) - c ω‖ₑ ^ 2 :=
      ((((hF.comp measurable_prodMk_left).sub_const (c ω)).enorm).pow_const 2).const_mul 2
    rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num)]
  have hae : AEMeasurable (fun ω => 2 * ∫⁻ t in I, ‖F (ω, t) - c ω‖ₑ ^ 2 ∂volume) P := by
    have hg : AEMeasurable (fun p : Ω × ℝ => ‖F p - c p.1‖ₑ ^ 2)
        (P.prod (volume.restrict I)) :=
      ((hF.aestronglyMeasurable.sub hc.comp_fst).enorm).pow_const 2
    exact hg.lintegral_prod_right'.const_mul 2
  calc ∫⁻ ω, ∫⁻ t in I, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ t in I, (2 * ‖F (ω, t) - c ω‖ₑ ^ 2 + 2 * ‖F' (ω, t) - c ω‖ₑ ^ 2) ∂volume ∂P :=
        lintegral_mono fun ω => lintegral_mono fun t => hpt ω t
    _ = ∫⁻ ω, (2 * ∫⁻ t in I, ‖F (ω, t) - c ω‖ₑ ^ 2 ∂volume
          + 2 * ∫⁻ t in I, ‖F' (ω, t) - c ω‖ₑ ^ 2 ∂volume) ∂P := lintegral_congr hinner
    _ = _ := by
      rw [lintegral_add_left' hae, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]

/-- `ω ↦ ∫_I |F(ω, t)|² dt` is measurable for a jointly measurable `F`. -/
lemma measurable_lintegral_sq {F : Ω × ℝ → Mat m d} (hF : Measurable F) (I : Set ℝ) :
    Measurable fun ω => ∫⁻ t in I, ‖F (ω, t)‖ₑ ^ 2 ∂volume :=
  (hF.enorm.pow_const 2).lintegral_prod_right'

/-- A constant multiple of a sequence tending to `0` in `[0, ∞]` tends to `0`. -/
lemma tendsto_const_mul_zero {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun N => c * u N) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul hu (Or.inr hc)

/-- Under (H.2), `ρ(τ_N)² → 0` as `N → ∞`. -/
lemma tendsto_modulus_sq {T : ℝ} {ρ : ℝ≥0∞ → ℝ≥0∞} (h0 : ρ 0 = 0) (hc : ContinuousAt ρ 0) :
    Tendsto (fun N : ℕ => ρ (ENNReal.ofReal (stepSize T N)) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (stepSize T N)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat T)
    simpa [stepSize] using this
  have h2 : Tendsto (fun N : ℕ => ρ (ENNReal.ofReal (stepSize T N))) atTop (𝓝 0) := by
    have h := hc.tendsto.comp h1
    rw [h0] at h
    exact h
  simpa using ENNReal.Tendsto.pow (n := 2) h2

/-- **Uniqueness for (1.1) under (H.1), (H.2) and adaptedness.** Two solutions of (1.1) in
`PaperSolutionAE` from the same initial value agree: `X` and `Y` almost surely at every
`t ∈ [0, T]`, and `Z` `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
theorem fbsde_unique_timeRegular : PaperSpec.fbsde_unique_timeRegular := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X X' Y Y' Z Z' hs hs'
  obtain ⟨C, -, N₁, h41⟩ := time_error_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁
    β₂ L hH hAd hσ ρ hρ X Y Z hs
  obtain ⟨C', -, N₂, h41'⟩ := time_error_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁
    β₂ L hH hAd hσ ρ hρ X' Y' Z' hs'
  obtain ⟨N₃, -, hwp⟩ := wp_bwd_imp_adapted n m d hn hm hd T hT Ω _ P inferInstance S.filtration
    ξ₀ gen G α β₁ β₂ L hH hAd
  have hR := rmkR_vanishing_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ
    X Y Z hs
  have hR' := rmkR_vanishing_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ
    X' Y' Z' hs'
  have hρ2 := tendsto_modulus_sq (T := T) hρ.map_zero hρ.continuousAt_zero
  -- the bound of `ERR` against each solution, and its limit
  set E : ℕ → ℝ≥0∞ := fun N => 2 * pathRegularity P S.filtration T N X Y Z
    + 2 * (ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
      + pathRegularity P S.filtration T N X Y Z)) with hE_def
  set E' : ℕ → ℝ≥0∞ := fun N => 2 * pathRegularity P S.filtration T N X' Y' Z'
    + 2 * (ENNReal.ofReal C' * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
      + pathRegularity P S.filtration T N X' Y' Z')) with hE'_def
  set B : ℕ → ℝ≥0∞ := fun N => 2 * E N + 2 * E' N with hB_def
  have hlimE : ∀ (c : ℝ) (R : ℕ → ℝ≥0∞), Tendsto R atTop (𝓝 0) →
      Tendsto (fun N => 2 * R N + 2 * (ENNReal.ofReal c * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
        + R N))) atTop (𝓝 0) := by
    intro c R hR0
    have h1 := tendsto_const_mul_zero (c := 2) (by norm_num) hR0
    have h2 := tendsto_const_mul_zero (c := 2) (by norm_num)
      (tendsto_const_mul_zero (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
        (by simpa using hρ2.add hR0))
    simpa using h1.add h2
  have hB : Tendsto B atTop (𝓝 0) := by
    have h1 := tendsto_const_mul_zero (c := 2) (by norm_num) (hlimE C _ hR)
    have h2 := tendsto_const_mul_zero (c := 2) (by norm_num) (hlimE C' _ hR')
    simpa using h1.add h2
  -- for every large `N`, a solution of the scheme close to both solutions
  have hkey : ∀ᶠ N in atTop, ∃ u : Tuple Ω n m d N,
      IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u ∧
      errCont P T N X Y Z u.X u.Y u.Z ≤ E N ∧ errCont P T N X' Y' Z' u.X u.Y u.Z ≤ E' N ∧
      1 ≤ N := by
    filter_upwards [eventually_ge_atTop (max 1 (max N₁ (max N₂ N₃)))] with N hN
    have hN0 : 1 ≤ N := le_of_max_le_left hN
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN2 : N₂ ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN3 : N₃ ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    obtain ⟨u, hu⟩ := (hwp N hN0 hN3 (S.gridW N) (S.isDrivingMartingale_gridW hT hN0)).1
    have hmem := Bridges.gridTime_mem hT.le hN0
    have hbound : ∀ (X₁ : ℝ → Ω → Vec n) (Y₁ : ℝ → Ω → Vec m) (Z₁ : ℝ → Ω → Mat m d) (c : ℝ),
        PaperSolutionAE S ξ₀ gen X₁ Y₁ Z₁ →
        errGrid P S.filtration T N X₁ Y₁ Z₁ u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal c * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X₁ Y₁ Z₁) →
        errCont P T N X₁ Y₁ Z₁ u.X u.Y u.Z
          ≤ 2 * pathRegularity P S.filtration T N X₁ Y₁ Z₁
            + 2 * (ENNReal.ofReal c * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
              + pathRegularity P S.filtration T N X₁ Y₁ Z₁)) := by
      intro X₁ Y₁ Z₁ c hs₁ hb
      refine (errCont_le_two_mul P S.filtration T N X₁ Y₁ Z₁ u.X u.Y u.Z (fun i => ?_)
        (fun i => ?_) (fun i => ?_)).trans ?_
      · exact (((hs₁.X_mem.adapted _ (hmem i)).mono (S.filtration.le _)).aestronglyMeasurable).sub
          (hu.1.aesm_X i)
      · exact (((hs₁.Y_mem.adapted _ (hmem i)).mono (S.filtration.le _)).aestronglyMeasurable).sub
          (hu.1.aesm_Y i)
      · refine AEStronglyMeasurable.sub ?_ (hu.1.aesm_Z i)
        have hc := (stronglyMeasurable_condExp (μ := P) (m := S.filtration (gridTime T N i))
          (f := fun ω' => ∫ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), Z₁ s ω')).mono
          (S.filtration.le _)
        exact hc.aestronglyMeasurable.const_smul (stepSize T N)⁻¹
      · gcongr
        exact le_self_add.trans hb
    exact ⟨u, hu, hbound X Y Z C hs (h41 N hN0 hN1 u hu),
      hbound X' Y' Z' C' hs' (h41' N hN0 hN2 u hu), hN0⟩
  -- `X` and `Y` at a fixed time
  have hXY : ∀ t ∈ Set.Icc 0 T,
      meanSq P (fun ω => X t ω - X' t ω) = 0 ∧ meanSq P (fun ω => Y t ω - Y' t ω) = 0 := by
    intro t ht
    have hle : ∀ᶠ N in atTop, meanSq P (fun ω => X t ω - X' t ω)
        + meanSq P (fun ω => Y t ω - Y' t ω) ≤ B N := by
      filter_upwards [hkey] with N ⟨u, hu, hE, hE', hN⟩
      obtain ⟨j, hj⟩ := ItoStep.exists_cell hT hN ht
      have hcell : ∀ (X₁ : ℝ → Ω → Vec n) (Y₁ : ℝ → Ω → Vec m) (Z₁ : ℝ → Ω → Mat m d),
          meanSq P (fun ω => X₁ t ω - u.X j.castSucc ω)
            + meanSq P (fun ω => Y₁ t ω - u.Y j.castSucc ω)
            ≤ errCont P T N X₁ Y₁ Z₁ u.X u.Y u.Z := fun X₁ Y₁ Z₁ =>
        le_add_right (le_iSup_of_le j (le_iSup₂_of_le t hj le_rfl))
      have h1 := (hcell X Y Z).trans hE
      have h2 := (hcell X' Y' Z').trans hE'
      have hXm : AEStronglyMeasurable (fun ω => X t ω - u.X j.castSucc ω) P :=
        (((hs.X_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable).sub
          (hu.1.aesm_X _)
      have hYm : AEStronglyMeasurable (fun ω => Y t ω - u.Y j.castSucc ω) P :=
        (((hs.Y_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable).sub
          (hu.1.aesm_Y _)
      have hX := meanSq_sub_le_two (R := X' t) hXm
      have hY := meanSq_sub_le_two (R := Y' t) hYm
      rw [ItoStep.meanSq_sub_comm' (u.X _)] at hX
      rw [ItoStep.meanSq_sub_comm' (u.Y _)] at hY
      calc meanSq P (fun ω => X t ω - X' t ω) + meanSq P (fun ω => Y t ω - Y' t ω)
          ≤ (2 * meanSq P (fun ω => X t ω - u.X j.castSucc ω)
              + 2 * meanSq P (fun ω => X' t ω - u.X j.castSucc ω))
            + (2 * meanSq P (fun ω => Y t ω - u.Y j.castSucc ω)
              + 2 * meanSq P (fun ω => Y' t ω - u.Y j.castSucc ω)) := add_le_add hX hY
        _ = 2 * (meanSq P (fun ω => X t ω - u.X j.castSucc ω)
              + meanSq P (fun ω => Y t ω - u.Y j.castSucc ω))
            + 2 * (meanSq P (fun ω => X' t ω - u.X j.castSucc ω)
              + meanSq P (fun ω => Y' t ω - u.Y j.castSucc ω)) := by ring
        _ ≤ 2 * E N + 2 * E' N := by gcongr
    have h0 := le_antisymm (ge_of_tendsto hB hle) zero_le
    exact ⟨le_antisymm ((le_self_add).trans h0.le) zero_le,
      le_antisymm ((le_add_self).trans h0.le) zero_le⟩
  -- `Z` on `[0, T]`
  set F : Ω × ℝ → Mat m d := fun p => extendByZero T Z p.2 p.1 with hF_def
  set F' : Ω × ℝ → Mat m d := fun p => extendByZero T Z' p.2 p.1 with hF'_def
  have hFm : Measurable F := hs.Z_mem.measurable
  have hFm' : Measurable F' := hs'.Z_mem.measurable
  have hFeq : ∀ (V : ℝ → Ω → Mat m d) ω t, t ∈ Set.Icc 0 T →
      extendByZero T V t ω = V t ω := fun V ω t ht => by
    simp [extendByZero, Set.indicator_of_mem ht]
  have hFt : ∀ ω, Measurable fun t => ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 := fun ω =>
    (((hFm.sub hFm').comp measurable_prodMk_left).enorm).pow_const 2
  have hFω : ∀ I : Set ℝ,
      Measurable fun ω => ∫⁻ t in I, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume :=
    fun I => measurable_lintegral_sq (hFm.sub hFm') I
  have hZle : ∀ᶠ N in atTop,
      ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume ∂P ≤ B N := by
    filter_upwards [hkey] with N ⟨u, hu, hE, hE', hN⟩
    have hcellZ : ∀ (X₁ : ℝ → Ω → Vec n) (Y₁ : ℝ → Ω → Vec m) (Z₁ : ℝ → Ω → Mat m d),
        ∑ j : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
          ‖Z₁ t ω - u.Z j ω‖ₑ ^ 2 ∂volume ∂P ≤ errCont P T N X₁ Y₁ Z₁ u.X u.Y u.Z :=
      fun _ _ _ => le_add_self
    have hcongr : ∀ (V : ℝ → Ω → Mat m d) (j : Fin N) (c : Ω → Mat m d),
        ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
          ‖extendByZero T V t ω - c ω‖ₑ ^ 2 ∂volume ∂P
          = ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
            ‖V t ω - c ω‖ₑ ^ 2 ∂volume ∂P := by
      intro V j c
      refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [hFeq V ω t (ItoStep.cell_subset hT j ht)]
    calc ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, ∑ j : Fin N, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
            ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_mono fun ω => (ItoStep.lintegral_Icc_le_sum_Ioc hT hN _).trans
            (Finset.sum_le_sum fun j _ => lintegral_mono_set Set.Ioc_subset_Icc_self)
      _ = ∑ j : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
            ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_finsetSum _ fun j _ => hFω _
      _ ≤ ∑ j : Fin N, (2 * ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
              ‖F (ω, t) - u.Z j ω‖ₑ ^ 2 ∂volume ∂P
            + 2 * ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
              ‖F' (ω, t) - u.Z j ω‖ₑ ^ 2 ∂volume ∂P) :=
          Finset.sum_le_sum fun j _ => lintegral_sub_sq_le_of_measurable hFm (hu.1.aesm_Z j) _
      _ = 2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
              ‖Z t ω - u.Z j ω‖ₑ ^ 2 ∂volume ∂P
            + 2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
              ‖Z' t ω - u.Z j ω‖ₑ ^ 2 ∂volume ∂P := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hcongr Z j, ← hcongr Z' j]
      _ ≤ 2 * E N + 2 * E' N := by
          gcongr
          · exact (hcellZ X Y Z).trans hE
          · exact (hcellZ X' Y' Z').trans hE'
  have hZ0 : ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume ∂P = 0 :=
    le_antisymm (ge_of_tendsto hB hZle) zero_le
  rw [lintegral_eq_zero_iff (hFω _)] at hZ0
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have hm : AEStronglyMeasurable (fun ω => X t ω - X' t ω) P :=
      (((hs.X_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable).sub
      (((hs'.X_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable)
    filter_upwards [(meanSq_eq_zero_iff hm).1 (hXY t ht).1] with ω hω
    exact sub_eq_zero.1 hω
  · have hm : AEStronglyMeasurable (fun ω => Y t ω - Y' t ω) P :=
      (((hs.Y_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable).sub
      (((hs'.Y_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable)
    filter_upwards [(meanSq_eq_zero_iff hm).1 (hXY t ht).2] with ω hω
    exact sub_eq_zero.1 hω
  · filter_upwards [hZ0] with ω hω
    have hω' : ∫⁻ t in Set.Icc 0 T, ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 ∂volume = 0 := hω
    rw [lintegral_eq_zero_iff (hFt ω)] at hω'
    filter_upwards [hω', ae_restrict_mem measurableSet_Icc] with t ht htm
    have h0 : ‖F (ω, t) - F' (ω, t)‖ₑ ^ 2 = 0 := ht
    have h1 : F (ω, t) = F' (ω, t) := by
      rw [← sub_eq_zero, ← enorm_eq_zero]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h0
    rw [← hFeq Z ω t htm, ← hFeq Z' ω t htm]
    exact h1

/-- The hypotheses of `fbsde_unique_timeRegular` hold together, with one solution taken twice, at
the instance of `time_error_adapted_paperAE_hypotheses`. -/
theorem fbsde_unique_timeRegular_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ := by
  obtain ⟨Ω, _, P, _, S, -, h1, ha, hσ, h2, h3, -⟩ := time_error_adapted_paperAE_hypotheses
  exact ⟨Ω, _, P, _, S, h1, ha, hσ, h2, h3⟩

end Acceptance

end MVFBSDE
