/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.Coefficient
import MVFBSDEContinuous.Error
import MVFBSDE.Stability
import MVFBSDE.Moments

/-!
# Moments of a process with finite path regularity

For a process `U ∈ ℳ²(0, T)` whose increments over the cells of the grid have bounded second
moments (as when `R_π < ∞`), every `U_s`, `s ∈ [0, T]`, is square integrable; the conditional
time averages `Z̄_i` of an Itô integrand are in `L²(𝓕_{t_i})`; and the integrated distance of the
triple `Θ = (X, Y, Z)` from its grid values `(X_{t_j}, Y_{t_j}, Z̄_j)` on a cell is bounded by the
two parts of `R_π`.

* `lintegral_meanSq_lt_top`: `∫_0^T 𝔼|U_s|² ds < ∞`.
* `InM2.memLp_of_cells`: square integrability at every time.
* `memL2At_zBar`: `Z̄_i ∈ L²(𝓕_{t_i})`.
* `lintegral_triple_cell_le`: the bound on a cell.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0}
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [IsProbabilityMeasure P] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma meanSq_sub_comm' (U V : Ω → E) :
    meanSq P (fun ω => U ω - V ω) = meanSq P (fun ω => V ω - U ω) := by
  unfold meanSq
  simp_rw [← enorm_neg (U _ - V _), neg_sub]

lemma gridTime_le_T {T : ℝ} (hT : 0 < T) {N : ℕ} {k : ℕ} (hk : k ≤ N) : gridTime T N k ≤ T := by
  have := gridTime_mono hT.le N hk
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [gridTime, stepSize, hT.le]
  · rwa [show gridTime T N N = T from by
      simp only [gridTime, stepSize]; field_simp] at this

lemma cell_subset {T : ℝ} (hT : 0 < T) {N : ℕ} (j : Fin N) :
    Set.Icc (gridTime T N j) (gridTime T N (j + 1)) ⊆ Set.Icc 0 T :=
  Set.Icc_subset_Icc (gridTime_nonneg hT.le N j) (gridTime_le_T hT (by omega))

lemma volume_cell (T : ℝ) (N : ℕ) (j : ℕ) :
    volume (Set.Icc (gridTime T N j) (gridTime T N (j + 1))) = ENNReal.ofReal (stepSize T N) := by
  rw [Real.volume_Icc, gridTime_succ_sub']

/-- Every time of `[0, T]` lies in a closed cell of the grid. -/
lemma exists_cell {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ∃ j : Fin N, s ∈ Set.Icc (gridTime T N j) (gridTime T N (j + 1)) := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · refine ⟨⟨0, hN⟩, ?_, ?_⟩
    · simp [gridTime, ← h]
    · rw [← h]; exact gridTime_nonneg hT.le N _
  · obtain ⟨j, hj⟩ := mem_cell_of_mem_Ioc hT hN ⟨h, hs.2⟩
    exact ⟨j, Set.Ioc_subset_Icc_self hj⟩

omit [SecondCountableTopology E] in
/-- `∫_0^T 𝔼|U_s|² ds < ∞` for a jointly measurable `U` with `𝔼 ∫_0^T |U_s|² ds < ∞`. -/
lemma lintegral_meanSq_lt_top' {T : ℝ} {U : ℝ → Ω → E}
    (hUm : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1)
    (hUq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P < ∞) :
    ∫⁻ s in Set.Icc 0 T, meanSq P (U s) < ∞ := by
  have hm : Measurable fun p : Ω × ℝ => ‖extendByZero T U p.2 p.1‖ₑ ^ 2 :=
    hUm.enorm.pow_const 2
  calc ∫⁻ s in Set.Icc 0 T, meanSq P (U s)
      = ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖extendByZero T U s ω‖ₑ ^ 2 ∂P ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp [meanSq, extendByZero, Set.indicator_of_mem hs]
    _ = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖extendByZero T U s ω‖ₑ ^ 2 ∂volume ∂P :=
        (lintegral_lintegral_swap hm.aemeasurable).symm
    _ = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P := by
        refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp [extendByZero, Set.indicator_of_mem hs]
    _ < ∞ := hUq

omit [SecondCountableTopology E] in
lemma lintegral_meanSq_lt_top {T : ℝ} {U : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) :
    ∫⁻ s in Set.Icc 0 T, meanSq P (U s) < ∞ :=
  lintegral_meanSq_lt_top' hU.measurable hU.sq_integrable

omit [SecondCountableTopology E] in
/-- **Square integrability at every time.** A process `U ∈ ℳ²(0, T)` whose increments
`U_t - U_{t_i}`, `t ∈ [t_i, t_{i+1}]`, have second moments at most `B < ∞` is square integrable at
every time of `[0, T]`. -/
lemma InM2.memLp_of_cells {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {U : ℝ → Ω → E}
    (hU : InM2 P 𝓕 T U) {B : ℝ≥0∞} (hB : B < ∞)
    (hcell : ∀ i : Fin N, ∀ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
      meanSq P (fun ω => U t ω - U (gridTime T N i) ω) ≤ B) :
    ∀ s ∈ Set.Icc 0 T, MemLp (U s) 2 P := by
  have hasm : ∀ s ∈ Set.Icc 0 T, AEStronglyMeasurable (U s) P := fun s hs =>
    ((hU.adapted s hs).mono (𝓕.le s)).aestronglyMeasurable
  have htot := lintegral_meanSq_lt_top hU
  have hgrid : ∀ i : Fin N, meanSq P (U (gridTime T N i)) < ∞ := by
    intro i
    obtain ⟨s, hs, hsfin⟩ : ∃ s ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
        meanSq P (U s) < ∞ := by
      by_contra hcon
      push Not at hcon
      have hinf : ∫⁻ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), meanSq P (U s) = ∞ := by
        rw [setLIntegral_congr_fun measurableSet_Icc fun s hs => top_le_iff.1 (hcon s hs),
          lintegral_const, Measure.restrict_apply_univ, volume_cell T N, ENNReal.top_mul]
        exact (ENNReal.ofReal_pos.2 (stepSize_pos' hT hN)).ne'
      have := (lintegral_mono_set (μ := volume) (f := fun s => meanSq P (U s))
        (cell_subset hT i)).trans_lt htot
      rw [hinf] at this
      exact lt_irrefl _ this
    have hti : gridTime T N i ∈ Set.Icc 0 T :=
      ⟨gridTime_nonneg hT.le N i, gridTime_le_T hT (by omega)⟩
    have h1 := meanSq_add_le (P := P) (U := fun ω => U (gridTime T N i) ω - U s ω)
      (V := U s) ((hasm _ hti).sub (hasm s (cell_subset hT i hs)))
    simp only [sub_add_cancel] at h1
    refine h1.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) hsfin⟩)
    rw [meanSq_sub_comm']
    exact (hcell i s hs).trans_lt hB
  intro s hs
  obtain ⟨i, hi⟩ := exists_cell hT hN hs
  have hti : gridTime T N i ∈ Set.Icc 0 T :=
    ⟨gridTime_nonneg hT.le N i, gridTime_le_T hT (by omega)⟩
  refine memLp_of_meanSq_lt_top (hasm s hs) ?_
  have h1 := meanSq_add_le (P := P) (U := fun ω => U s ω - U (gridTime T N i) ω)
    (V := U (gridTime T N i)) ((hasm s hs).sub (hasm _ hti))
  simp only [sub_add_cancel] at h1
  exact h1.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp)
    ((hcell i s hi).trans_lt hB), ENNReal.mul_lt_top (by simp) (hgrid i)⟩)

variable {n m d : ℕ}

omit [IsProbabilityMeasure P] in
/-- **The conditional time averages are in `L²`.** For an Itô integrand `Z` on `[0, T]`,
`Z̄_j = τ_N⁻¹ 𝔼_j[∫_{t_j}^{t_{j+1}} Z_s ds] ∈ L²(𝓕_{t_j})`. -/
lemma memL2At_zBar {T : ℝ} (hT : 0 < T) {N : ℕ} {Z : ℝ → Ω → Mat m d}
    (hZ : IsItoIntegrand P 𝓕 T Z) (j : Fin N) :
    MemL2At P (𝓕 (gridTime T N j)) (zBar P 𝓕 T N Z j) := by
  set I := Set.Icc (gridTime T N j) (gridTime T N (j + 1)) with hI
  set A : Ω → Mat m d := fun ω' => ∫ s in I, Z s ω' with hA
  have hIT : I ⊆ Set.Icc 0 T := cell_subset hT j
  have hAe : A = fun ω' => ∫ s in I, extendByZero T Z s ω' := by
    funext ω'
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp [extendByZero, Set.indicator_of_mem (hIT hs)]
  have hAm : StronglyMeasurable A := by
    rw [hAe]
    exact (hZ.measurable.stronglyMeasurable).integral_prod_right'
      (f := fun p : Ω × ℝ => extendByZero T Z p.2 p.1)
  have hZm : ∀ ω, Measurable fun s => ‖extendByZero T Z s ω‖ₑ :=
    fun ω => (hZ.measurable.comp measurable_prodMk_left).enorm
  have hA2 : MemLp A 2 P := by
    refine memLp_of_meanSq_lt_top hAm.aestronglyMeasurable ?_
    have hpt : ∀ ω, ‖A ω‖ₑ ^ 2
        ≤ ENNReal.ofReal (stepSize T N) * ∫⁻ s in I, ‖extendByZero T Z s ω‖ₑ ^ 2 := by
      intro ω
      rw [hAe]
      refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
      have := sq_setLIntegral_le (volume.restrict I) (g := fun s => ‖extendByZero T Z s ω‖ₑ)
        (hZm ω).aemeasurable
      rwa [Measure.restrict_apply_univ, volume_cell] at this
    calc meanSq P A ≤ ∫⁻ ω, ENNReal.ofReal (stepSize T N) *
          ∫⁻ s in I, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂volume ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (stepSize T N) * ∫⁻ ω, ∫⁻ s in I, ‖extendByZero T Z s ω‖ₑ ^ 2
            ∂volume ∂P := by
          rw [lintegral_const_mul _ (hZ.measurable.enorm.pow_const 2).lintegral_prod_right']
      _ ≤ ENNReal.ofReal (stepSize T N) * ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z s ω‖ₑ ^ 2
            ∂volume ∂P := by
          refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
          refine (lintegral_mono_set hIT).trans_eq ?_
          refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
          simp [extendByZero, Set.indicator_of_mem hs]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ.sq_integrable
  have hzb : zBar P 𝓕 T N Z j = (stepSize T N)⁻¹ • P[A | 𝓕 (gridTime T N j)] := rfl
  rw [hzb]
  exact ⟨stronglyMeasurable_condExp.const_smul _, (hA2.condExp (m := 𝓕 _) one_le_two).const_smul _⟩

/-- The triple `(X_s, Y_s, Z_s)` of the extensions by zero, a jointly measurable function of
`(ω, s)`. -/
def tripleExt (T : ℝ) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (p : Ω × ℝ) : Triple n m d :=
  Triple.mk (extendByZero T X p.2 p.1) (extendByZero T Y p.2 p.1) (extendByZero T Z p.2 p.1)

lemma measurable_tripleExt {T : ℝ} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hX : Measurable fun p : Ω × ℝ => extendByZero T X p.2 p.1)
    (hY : Measurable fun p : Ω × ℝ => extendByZero T Y p.2 p.1)
    (hZ : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1) :
    Measurable (tripleExt T X Y Z) :=
  Triple.continuous_mk.measurable.comp (hX.prodMk (hY.prodMk hZ))

lemma tripleProcess_eq_tripleExt {T : ℝ} (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) {s : ℝ} (hs : s ∈ Set.Icc 0 T) (ω : Ω) :
    tripleProcess X Y Z s ω = tripleExt T X Y Z (ω, s) := by
  simp [tripleProcess, tripleExt, extendByZero, Set.indicator_of_mem hs]

/-- **The triple on a cell.** On the cell `[t_j, t_{j+1}]`,
`𝔼 ∫ |Θ_s - (X_{t_j}, Y_{t_j}, Z̄_j)|² ds ≤ τ_N R_sup + 𝔼 ∫ |Z_s - Z̄_j|² ds`, with `R_sup` the
supremum part of `R_π`. -/
lemma lintegral_triple_cell_le {T : ℝ} (hT : 0 < T) {N : ℕ} {X : ℝ → Ω → Vec n}
    {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : IsItoIntegrand P 𝓕 T Z) (j : Fin N) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖tripleExt T X Y Z (ω, s) - Triple.mk (X (gridTime T N j) ω) (Y (gridTime T N j) ω)
          (zBar P 𝓕 T N Z j ω)‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (stepSize T N) * (⨆ i : Fin N,
          ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
            meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
              + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω))
        + ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
            ‖Z t ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 ∂volume ∂P := by
  set I := Set.Icc (gridTime T N j) (gridTime T N (j + 1)) with hI
  have hIT : I ⊆ Set.Icc 0 T := cell_subset hT j
  have htj : gridTime T N j ∈ Set.Icc 0 T :=
    ⟨gridTime_nonneg hT.le N j, gridTime_le_T hT (by omega)⟩
  have hx0 : Measurable (X (gridTime T N j)) :=
    ((hX.adapted _ htj).mono (𝓕.le _)).measurable
  have hy0 : Measurable (Y (gridTime T N j)) :=
    ((hY.adapted _ htj).mono (𝓕.le _)).measurable
  have hz0 : Measurable (zBar P 𝓕 T N Z j) :=
    ((memL2At_zBar hT hZ j).1.mono (𝓕.le _)).measurable
  have hFX : Measurable fun p : Ω × ℝ =>
      ‖extendByZero T X p.2 p.1 - X (gridTime T N j) p.1‖ₑ ^ 2 +
        ‖extendByZero T Y p.2 p.1 - Y (gridTime T N j) p.1‖ₑ ^ 2 :=
    ((hX.measurable.sub (hx0.comp measurable_fst)).enorm.pow_const 2).add
      ((hY.measurable.sub (hy0.comp measurable_fst)).enorm.pow_const 2)
  have hFZ : Measurable fun p : Ω × ℝ =>
      ‖extendByZero T Z p.2 p.1 - zBar P 𝓕 T N Z j p.1‖ₑ ^ 2 :=
    (hZ.measurable.sub (hz0.comp measurable_fst)).enorm.pow_const 2
  have hpt : ∀ ω s, ‖tripleExt T X Y Z (ω, s) - Triple.mk (X (gridTime T N j) ω)
      (Y (gridTime T N j) ω) (zBar P 𝓕 T N Z j ω)‖ₑ ^ 2
      = (‖extendByZero T X s ω - X (gridTime T N j) ω‖ₑ ^ 2 +
        ‖extendByZero T Y s ω - Y (gridTime T N j) ω‖ₑ ^ 2)
        + ‖extendByZero T Z s ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 := by
    intro ω s
    simp only [tripleExt, Triple.mk_sub, enorm_sq_eq_ofReal, Triple.norm_sq_mk]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [lintegral_congr fun ω => lintegral_congr fun s => hpt ω s]
  have hsplit : ∀ ω, ∫⁻ s in I, ((‖extendByZero T X s ω - X (gridTime T N j) ω‖ₑ ^ 2 +
        ‖extendByZero T Y s ω - Y (gridTime T N j) ω‖ₑ ^ 2)
        + ‖extendByZero T Z s ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2)
      = (∫⁻ s in I, (‖extendByZero T X s ω - X (gridTime T N j) ω‖ₑ ^ 2 +
        ‖extendByZero T Y s ω - Y (gridTime T N j) ω‖ₑ ^ 2))
        + ∫⁻ s in I, ‖extendByZero T Z s ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 := fun ω => by
    have hm : Measurable fun s => ‖extendByZero T X s ω - X (gridTime T N j) ω‖ₑ ^ 2 +
        ‖extendByZero T Y s ω - Y (gridTime T N j) ω‖ₑ ^ 2 := by
      have hXs : Measurable fun s => extendByZero T X s ω :=
        hX.measurable.comp (measurable_prodMk_left (x := ω))
      have hYs : Measurable fun s => extendByZero T Y s ω :=
        hY.measurable.comp (measurable_prodMk_left (x := ω))
      exact ((hXs.sub_const _).enorm.pow_const 2).add ((hYs.sub_const _).enorm.pow_const 2)
    exact lintegral_add_left hm _
  set R := ⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
    meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
      + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω) with hR
  have hRle : ∀ s ∈ I, meanSq P (fun ω => X s ω - X (gridTime T N j) ω)
      + meanSq P (fun ω => Y s ω - Y (gridTime T N j) ω) ≤ R := by
    intro s hs
    refine le_trans ?_ (le_iSup _ j)
    refine le_trans ?_ (le_iSup _ s)
    exact le_iSup_of_le hs le_rfl
  have h1 : ∫⁻ ω, ∫⁻ s in I, (‖extendByZero T X s ω - X (gridTime T N j) ω‖ₑ ^ 2 +
      ‖extendByZero T Y s ω - Y (gridTime T N j) ω‖ₑ ^ 2) ∂volume ∂P
      ≤ ENNReal.ofReal (stepSize T N) * R := by
    rw [lintegral_lintegral_swap hFX.aemeasurable]
    calc ∫⁻ s in I, ∫⁻ ω, (‖extendByZero T X s ω - X (gridTime T N j) ω‖ₑ ^ 2 +
          ‖extendByZero T Y s ω - Y (gridTime T N j) ω‖ₑ ^ 2) ∂P ∂volume
        ≤ ∫⁻ _s in I, R := by
          refine setLIntegral_mono_ae aemeasurable_const (Eventually.of_forall fun s hs => ?_)
          have hsT := hIT hs
          simp only [extendByZero, Set.indicator_of_mem hsT]
          have hXs : Measurable fun ω => ‖X s ω - X (gridTime T N j) ω‖ₑ ^ 2 :=
            ((((hX.adapted s hsT).mono (𝓕.le s)).measurable.sub hx0).enorm).pow_const 2
          rw [lintegral_add_left hXs]
          exact hRle s hs
      _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, hI, volume_cell, mul_comm]
  have h2 : ∫⁻ ω, ∫⁻ s in I, ‖extendByZero T Z s ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ t in I, ‖Z t ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 ∂volume ∂P := by
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp [extendByZero, Set.indicator_of_mem (hIT hs)]
  rw [lintegral_congr hsplit, lintegral_add_left (f := fun ω =>
    ∫⁻ s in I, (‖extendByZero T X s ω - X (gridTime T N j) ω‖ₑ ^ 2 +
        ‖extendByZero T Y s ω - Y (gridTime T N j) ω‖ₑ ^ 2)) hFX.lintegral_prod_right', h2]
  exact add_le_add_left h1 _

/-- At almost every time of `[0, T]` the triple `Θ_s = (X_s, Y_s, Z_s)` is square integrable,
when `X_s` and `Y_s` are at every time. -/
lemma ae_memLp_tripleProcess {T : ℝ} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hX2 : ∀ s ∈ Set.Icc 0 T, MemLp (X s) 2 P)
    (hY2 : ∀ s ∈ Set.Icc 0 T, MemLp (Y s) 2 P) (hZ : IsItoIntegrand P 𝓕 T Z) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), MemLp (tripleProcess X Y Z s) 2 P := by
  have hint := lintegral_meanSq_lt_top' (P := P) hZ.measurable hZ.sq_integrable
  have hmeas : Measurable fun s => ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P :=
    (hZ.measurable.enorm.pow_const 2).lintegral_prod_left'
  have heq : ∀ s ∈ Set.Icc 0 T, meanSq P (Z s) = ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P := by
    intro s hs; simp [meanSq, extendByZero, Set.indicator_of_mem hs]
  have hint' : ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P < ∞ := by
    rwa [← setLIntegral_congr_fun measurableSet_Icc heq]
  filter_upwards [ae_lt_top hmeas hint'.ne, ae_restrict_mem measurableSet_Icc] with s hs hsT
  refine memLp_tripleMk (hX2 s hsT) (hY2 s hsT) (memLp_of_meanSq_lt_top ?_ ?_)
  · have : Z s = fun ω => extendByZero T Z s ω := by
      funext ω; simp [extendByZero, Set.indicator_of_mem hsT]
    rw [this]
    exact (hZ.measurable.comp measurable_prodMk_right).aestronglyMeasurable
  · rw [heq s hsT]; exact hs

end MVFBSDE.ItoStep
