/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Horizon.Setting
import MVFBSDEContinuous.Horizon.Pullback
import MVFBSDEContinuous.Filtration.Blumenthal

/-!
# From a finite-horizon setting to its extension, and back

For a finite-horizon setting `S` on `Ω` and a Brownian motion `B` on `Ω'`, `S.extend hT B` is a
`BrownianSetting` on `Ω × Ω'` (`MVFBSDE.Bridges.BrownianSettingOn.extend`). This file shows that
on `[0, T]` the extension changes nothing that Section 4 measures.

* `extend_filtration_eq`: for `t ∈ [0, T]` the filtration of the extension at `t` is the
  augmentation of the pullback of `𝓕₀ ⊔ σ(W_s : s ≤ t)`; so the pullback of `S.filtration t`
  lies in it (`comap_filtration_le_extend`).
* `condExp_extend`: for `t ∈ [0, T]` the conditional expectation of a random variable of the
  first factor given the filtration of the extension at `t` is the conditional expectation given
  `S.filtration t`, read on the first factor.
* `extend_gridW`: the grid values of the extension are those of `S`, read on the first factor.
* `isDrivingMartingale_gridW`: the grid values of `S` form a driving martingale of (2.1) for
  `S.filtration`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

namespace Bridges

lemma gridTime_mem {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    gridTime T N i ∈ Set.Icc 0 T :=
  gridTime_mem_Icc hT hN (Nat.lt_succ_iff.1 i.2)

namespace BrownianSettingOn

set_option linter.unusedSectionVars false

variable {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {T : ℝ} {d : ℕ} (S : BrownianSettingOn P T d) (hT : 0 ≤ T) (B : MultidimBrownianMotion P' d)

local notation "PP" => @Measure.prod Ω Ω' m0 m0' P P'
local notation "mΠ" => @Prod.instMeasurableSpace Ω Ω' m0 m0'

lemma extend_W_apply (k : Fin d) {s : ℝ} (hs : s ≤ T) :
    ((S.extend hT B).motion.W k).W s = fun p => S.W k (clampT hT s) p.1 := by
  funext p
  change extProc hT (S.W k) (B.W k).W s p = _
  simp [extProc, max_eq_right (by linarith : s - T ≤ 0)]

lemma iSup_comap_clampT {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin d) :
    (⨆ j ≤ t, MeasurableSpace.comap (S.W k (clampT hT j)) (inferInstance : MeasurableSpace ℝ))
      = ⨆ s ∈ Set.Icc 0 (min t T), MeasurableSpace.comap (S.W k s) inferInstance := by
  rw [min_eq_left ht.2]
  refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun s hs => ?_)
  · refine le_iSup₂_of_le (f := fun s (_ : s ∈ Set.Icc 0 t) =>
      MeasurableSpace.comap (S.W k s) inferInstance) (clampT hT j)
      ⟨(clampT_mem hT j).1, ?_⟩ le_rfl
    calc clampT hT j ≤ clampT hT t := clampT_mono hT hj
      _ = t := clampT_of_mem hT ht
  · refine le_iSup₂_of_le (f := fun j (_ : j ≤ t) =>
      MeasurableSpace.comap (S.W k (clampT hT j)) inferInstance) s hs.2 ?_
    rw [clampT_of_mem hT ⟨hs.1, hs.2.trans ht.2⟩]

/-- On `[0, T]` the raw filtration of the extension is the pullback of the raw filtration of
`S`. -/
theorem extend_rawFiltration {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (S.extend hT B).rawFiltration t = MeasurableSpace.comap Prod.fst (S.rawFiltration t) := by
  change (S.extend hT B).initial ⊔ (S.extend hT B).motion.naturalFiltration t = _
  rw [MultidimBrownianMotion.naturalFiltration_apply]
  change MeasurableSpace.comap Prod.fst S.initial ⊔ _ = _
  rw [show S.rawFiltration t = S.initial ⊔ S.pathSigma t from rfl, MeasurableSpace.comap_sup]
  congr 1
  rw [BrownianSettingOn.pathSigma, MeasurableSpace.comap_iSup]
  refine iSup_congr fun k => ?_
  rw [← S.iSup_comap_clampT hT ht k, MeasurableSpace.comap_iSup]
  change (⨆ j ≤ t, MeasurableSpace.comap (((S.extend hT B).motion.W k).W j) inferInstance) = _
  refine iSup_congr fun j => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun hj => ?_
  rw [S.extend_W_apply hT B k (hj.trans ht.2), MeasurableSpace.comap_comp]
  rfl

/-- On `[0, T]` the filtration of the extension is the augmentation of the pullback of the raw
filtration of `S`. -/
theorem extend_filtration_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (S.extend hT B).filtration t =
      aug (MeasurableSpace.comap Prod.fst (S.rawFiltration t)) mΠ PP := by
  rw [BrownianSetting.filtration_apply_eq_aug, S.extend_rawFiltration hT B ht]

lemma comap_filtration_le_extend {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MeasurableSpace.comap Prod.fst (S.filtration t) ≤ (S.extend hT B).filtration t := by
  rw [S.extend_filtration_eq hT B ht]
  exact comap_fst_aug_le

lemma stronglyMeasurable_extend {E : Type*} [TopologicalSpace E] {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {f : Ω → E} (hf : StronglyMeasurable[S.filtration t] f) :
    StronglyMeasurable[(S.extend hT B).filtration t] fun p : Ω × Ω' => f p.1 :=
  (hf.comp_measurable (comap_measurable Prod.fst)).mono (S.comap_filtration_le_extend hT B ht)

lemma memL2At_extend {E : Type*} [NormedAddCommGroup E] {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {f : Ω → E} (hf : MemL2At P (S.filtration t) f) :
    MemL2At PP ((S.extend hT B).filtration t) fun p : Ω × Ω' => f p.1 :=
  ⟨S.stronglyMeasurable_extend hT B ht hf.1, hf.2.comp_fst P'⟩

/-- **Conditional expectations agree on `[0, T]`.** For `t ∈ [0, T]` and `f` almost everywhere
strongly measurable on `Ω`, the conditional expectation of `f` read on the first factor given the
filtration of the extension at `t` is `𝔼[f | S.filtration t]` read on the first factor. -/
theorem condExp_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    PP[fun p => f p.1 | (S.extend hT B).filtration t]
      =ᵐ[PP] fun p => P[f | S.filtration t] p.1 := by
  rw [S.extend_filtration_eq hT B ht]
  exact condExp_comp_fst (S.rawFiltration.le t) hf

lemma measurable_Wv (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Measurable (S.Wv t) :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_lambda _ fun k => (S.isBrownian k).measurable t ht)

lemma stronglyMeasurable_Wv {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hsT : s ≤ T) :
    StronglyMeasurable[S.filtration t] (S.Wv s) := by
  have h : Measurable[S.filtration t] fun ω (k : Fin d) => S.W k s ω :=
    @measurable_pi_lambda _ _ _ (S.filtration t) _ _ fun k =>
      S.measurable_W_filtration k hs hst hsT
  exact ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp h).stronglyMeasurable

lemma extend_Wv {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (S.extend hT B).W t = fun p => S.Wv t p.1 := by
  funext p
  ext k
  simp only [BrownianSetting.W_apply, BrownianSettingOn.Wv]
  rw [S.extend_W hT B k ht]


/-- The grid values of the extension are those of `S`, read on the first factor. -/
theorem extend_gridW {N : ℕ} (hN : 1 ≤ N) :
    (S.extend hT B).gridW T N = fun i p => S.gridW N i p.1 := by
  funext i
  exact S.extend_Wv hT B (gridTime_mem hT hN i)

include hT B in
lemma memLp_Wv_of_extend {t : ℝ} (ht : t ∈ Set.Icc 0 T) : MemLp (S.Wv t) 2 P := by
  have h := (S.extend hT B).memLp_W t
  rw [S.extend_Wv hT B ht] at h
  exact (memLp_comp_fst_iff (S.measurable_Wv t ht).aestronglyMeasurable).1 h

/-- Pulling back along the first factor reflects an identity of conditional expectations given
`S.filtration t`, `t ∈ [0, T]`. -/
lemma condExp_eq_of_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : t ∈ Set.Icc 0 T) {f g : Ω → E}
    (hf : AEStronglyMeasurable f P)
    (h : PP[fun p => f p.1 | (S.extend hT B).filtration t] =ᵐ[PP] fun p => g p.1) :
    P[f | S.filtration t] =ᵐ[P] g :=
  (ae_eq_comp_fst_iff (P' := P')).1 ((S.condExp_extend hT B ht hf).symm.trans h)

end BrownianSettingOn

/-- **The grid values of a finite-horizon setting form a driving martingale.** For `T > 0` and
`N ≥ 1`, `S.gridW N` is a driving martingale of (2.1) for `S.filtration`. -/
theorem BrownianSettingOn.isDrivingMartingale_gridW {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {d : ℕ} (S : BrownianSettingOn P T d)
    (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    IsDrivingMartingale P S.filtration T N (S.gridW N) := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  have hE := (S.extend hT.le B).isDrivingMartingale_gridW hT N
  rw [S.extend_gridW hT.le B hN] at hE
  have hmem := gridTime_mem hT.le (N := N) hN
  have hsm : ∀ i : Fin (N + 1), StronglyMeasurable[S.filtration (gridTime T N i)] (S.gridW N i) :=
    fun i => S.stronglyMeasurable_Wv (hmem i).1 le_rfl (hmem i).2
  have hL2 : ∀ i : Fin (N + 1), MemLp (S.gridW N i) 2 P :=
    fun i => S.memLp_Wv_of_extend hT.le B (hmem i)
  have hmem' : ∀ i : Fin N, gridTime T N (i : ℕ) ∈ Set.Icc 0 T :=
    fun i => gridTime_mem_Icc hT.le hN i.2.le
  have hae : ∀ i : Fin (N + 1), AEStronglyMeasurable (S.gridW N i) P :=
    fun i => (S.measurable_Wv _ (hmem i)).aestronglyMeasurable
  refine ⟨fun i => ⟨hsm i, hL2 i⟩, ⟨hsm, fun i => (hL2 i).integrable one_le_two, fun i => ?_⟩,
    fun i => ?_⟩
  · exact S.condExp_eq_of_extend hT.le B (hmem' i) (f := S.gridW N i.succ)
      (g := S.gridW N i.castSucc) (hae _) (hE.martingale.condExp_succ i)
  · refine S.condExp_eq_of_extend hT.le B (hmem' i)
      (f := fun ω => Mat.outer (increment (S.gridW N) i ω) (increment (S.gridW N) i ω))
      (g := fun _ => stepSize T N • Mat.identity d) ?_ (hE.condCov i)
    exact (continuous_outer_self d).comp_aestronglyMeasurable ((hae _).sub (hae _))

end Bridges

end MVFBSDE
