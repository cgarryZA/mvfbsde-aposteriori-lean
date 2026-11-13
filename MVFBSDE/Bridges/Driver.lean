/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Bridges.GridMartingale

/-!
# The driving martingale on the grid and on `[0, T]`

The paper's driver of (2.1) is a martingale `W ∈ ℳ²(0, T; ℝ^d)` on `[0, T]` whose grid
increments satisfy `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d` (arXiv v3, lines 865–873); the Lean driver
`IsDrivingMartingale` keeps its grid values only. This file relates the two.

* `IsContinuousDriver.isDrivingMartingale`: the grid values of a driver on `[0, T]` are a
  driver on the grid.
* `isMartingaleOn_of_ae_eq_condExp`: an adapted process equal at every time to the conditional
  expectation of one integrable variable is a martingale on `[0, T]`.
* `doobExtension 𝓕 P T N w`: the Doob interpolation of a grid process, `w_k` at the grid time
  `t_k` and `𝔼[w_N | 𝓕_t]` at every other time. For a grid driver `w`, it is a martingale on
  `[0, T]` with every value in `L²(𝓕_t)`, its grid values are `w` exactly, and so it has the
  conditional covariance of `w` (`IsDrivingMartingale.doobExtension_*`). Measurability in
  `(ω, t)` jointly is not claimed here; on the Brownian setting a measurable version is built in
  `MVFBSDEContinuous/Examples/SignDriver.lean`.
* `IsContinuousDriver.lintegral_lt_top`: a driver on `[0, T]` is square integrable in the
  time-integrated sense `𝔼 ∫_0^T |W_t|² dt < ∞` as well.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

namespace Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ m0}
  {T : ℝ} {N d : ℕ}

/-- The grid values of a driving martingale on `[0, T]` are a driving martingale on the grid. -/
theorem IsContinuousDriver.isDrivingMartingale (hT : 0 ≤ T) (hN : 1 ≤ N)
    {W : ℝ → Ω → Vec d} (h : IsContinuousDriver P 𝓕 T N W) :
    IsDrivingMartingale P 𝓕 T N (gridValues T N W) :=
  ⟨fun i => h.adaptedL2 _ (gridTime_mem_Icc hT hN (Nat.lt_succ_iff.1 i.isLt)),
    h.martingale.isGridMartingale hT hN, h.condCov⟩

section Doob

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An adapted process equal at every time of `[0, T]` to the conditional expectation of one
integrable variable is a martingale on `[0, T]`. -/
theorem isMartingaleOn_of_ae_eq_condExp [IsFiniteMeasure P] {V : ℝ → Ω → E} {ξ : Ω → E}
    (hadapt : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (V t))
    (hV : ∀ t ∈ Set.Icc 0 T, V t =ᵐ[P] P[ξ | 𝓕 t]) : IsMartingaleOn P 𝓕 T V := by
  refine ⟨hadapt, fun t ht => (integrable_condExp).congr (hV t ht).symm, ?_⟩
  intro s t hs hst htT
  have hsI : s ∈ Set.Icc 0 T := ⟨hs, hst.trans htT⟩
  have htI : t ∈ Set.Icc 0 T := ⟨hs.trans hst, htT⟩
  exact (condExp_congr_ae (hV t htI)).trans
    ((condExp_condExp_of_le (𝓕.mono hst) (𝓕.le t)).trans (hV s hsI).symm)

open Classical in
/-- The Doob interpolation of a grid process `w`: `w_k` at the grid time `t_k`, `k ≤ N`, and
`𝔼[w_N | 𝓕_t]` at every other time. -/
def doobExtension (𝓕 : Filtration ℝ m0) (P : Measure Ω) (T : ℝ) (N : ℕ)
    (w : Fin (N + 1) → Ω → E) : ℝ → Ω → E :=
  fun t => if gridTime T N (cellIndex T N t) = t then w (cellIndex T N t)
    else P[w (Fin.last N) | 𝓕 t]

omit [CompleteSpace E] in
/-- The Doob interpolation has the grid values `w`. -/
theorem gridValues_doobExtension (hT : 0 < T) (hN : 1 ≤ N) (w : Fin (N + 1) → Ω → E) :
    gridValues T N (doobExtension 𝓕 P T N w) = w := by
  funext k
  have hk : cellIndex T N (gridTime T N k) = k :=
    Fin.ext (cellIndex_gridTime hT hN (Nat.lt_succ_iff.1 k.isLt))
  simp only [gridValues, doobExtension, hk, if_pos]

/-- The Doob interpolation of a grid martingale is, at every time, almost surely equal to
`𝔼[w_N | 𝓕_t]`. -/
theorem IsGridMartingale.doobExtension_ae_eq [IsFiniteMeasure P] (hT : 0 < T)
    {w : Fin (N + 1) → Ω → E} (hw : IsGridMartingale P 𝓕 T N w) (t : ℝ) :
    doobExtension 𝓕 P T N w t =ᵐ[P] P[w (Fin.last N) | 𝓕 t] := by
  unfold doobExtension
  split_ifs with h
  · have h1 := IsGridMartingale.condExp_of_le hT.le hw (Fin.le_last (cellIndex T N t))
    rw [h] at h1
    exact h1.symm
  · exact Filter.EventuallyEq.rfl

/-- The Doob interpolation of a grid martingale is adapted on `[0, T]`. -/
theorem IsGridMartingale.stronglyMeasurable_doobExtension
    {w : Fin (N + 1) → Ω → E} (hw : IsGridMartingale P 𝓕 T N w) (t : ℝ) :
    StronglyMeasurable[𝓕 t] (doobExtension 𝓕 P T N w t) := by
  unfold doobExtension
  split_ifs with h
  · have h1 := hw.adapted (cellIndex T N t)
    rwa [h] at h1
  · exact stronglyMeasurable_condExp

/-- The Doob interpolation of a grid martingale is a martingale on `[0, T]`. -/
theorem IsGridMartingale.isMartingaleOn_doobExtension [IsFiniteMeasure P] (hT : 0 < T)
    {w : Fin (N + 1) → Ω → E} (hw : IsGridMartingale P 𝓕 T N w) :
    IsMartingaleOn P 𝓕 T (doobExtension 𝓕 P T N w) :=
  isMartingaleOn_of_ae_eq_condExp
    (fun t _ => IsGridMartingale.stronglyMeasurable_doobExtension hw t)
    (fun t _ => IsGridMartingale.doobExtension_ae_eq hT hw t)

/-- The Doob interpolation of a square-integrable grid martingale has every value in
`L²(𝓕_t)`. -/
theorem IsGridMartingale.memL2At_doobExtension [IsFiniteMeasure P] (hT : 0 < T)
    {w : Fin (N + 1) → Ω → E} (hw : IsGridMartingale P 𝓕 T N w)
    (hL2 : MemLp (w (Fin.last N)) 2 P) (t : ℝ) :
    MemL2At P (𝓕 t) (doobExtension 𝓕 P T N w t) :=
  ⟨IsGridMartingale.stronglyMeasurable_doobExtension hw t,
    (hL2.condExp one_le_two).ae_eq (IsGridMartingale.doobExtension_ae_eq hT hw t).symm⟩

end Doob

/-- **A grid driver is the grid restriction of a martingale on `[0, T]`.** The Doob
interpolation of a driving martingale `w` on `π_N` is a martingale for `𝓕` on `[0, T]` with every
value in `L²(𝓕_t)`, its grid values are `w`, and its grid increments have the conditional
covariance `τ_N I_d`. -/
theorem IsDrivingMartingale.doobExtension [IsFiniteMeasure P] (hT : 0 < T) (hN : 1 ≤ N)
    {w : Fin (N + 1) → Ω → Vec d} (hw : IsDrivingMartingale P 𝓕 T N w) :
    (∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (doobExtension 𝓕 P T N w t)) ∧
      IsMartingaleOn P 𝓕 T (doobExtension 𝓕 P T N w) ∧
      gridValues T N (doobExtension 𝓕 P T N w) = w ∧
      ∀ i : Fin N,
        P[fun ω => Mat.outer (increment (gridValues T N (doobExtension 𝓕 P T N w)) i ω)
          (increment (gridValues T N (doobExtension 𝓕 P T N w)) i ω) | 𝓕 (gridTime T N i)]
          =ᵐ[P] fun _ => stepSize T N • Mat.identity d := by
  have hg := gridValues_doobExtension (𝓕 := 𝓕) (P := P) hT hN w
  refine ⟨fun t _ => IsGridMartingale.memL2At_doobExtension hT hw.martingale
      (hw.adaptedL2 _).2 t,
    IsGridMartingale.isMartingaleOn_doobExtension hT hw.martingale, hg, fun i => ?_⟩
  rw [hg]
  exact hw.condCov i

/-- A driving martingale on `[0, T]` is square integrable in the time-integrated sense:
`𝔼 ∫_0^T |W_t|² dt < ∞`. -/
theorem IsContinuousDriver.lintegral_lt_top [IsFiniteMeasure P] (hT : 0 ≤ T)
    {W : ℝ → Ω → Vec d} (h : IsContinuousDriver P 𝓕 T N W) :
    ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖W t ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  have hTI : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  set C : ℝ≥0∞ := meanSq P (W T)
  have hC : C < ∞ := by
    simp only [C]
    rw [meanSq_eq_eLpNorm_sq]
    exact ENNReal.pow_lt_top (h.adaptedL2 T hTI).2.2
  have hbound : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖W t ω‖ₑ ^ 2 ∂P ≤ C := by
    intro t ht
    have hae : W t =ᵐ[P] P[W T | 𝓕 t] :=
      (h.martingale.condExp t T ht.1 ht.2 le_rfl).symm
    have hle := eLpNorm_condExp_le_eLpNorm (μ := P) (m := 𝓕 t) (W T) one_le_two
    change meanSq P (W t) ≤ C
    simp only [C]
    rw [meanSq_congr_ae hae, meanSq_eq_eLpNorm_sq, meanSq_eq_eLpNorm_sq]
    gcongr
  have hmeas : Measurable fun p : Ω × ℝ => ‖W p.2 p.1‖ₑ ^ 2 :=
    h.measurable.enorm.pow_const 2
  rw [lintegral_lintegral_swap (hmeas.aemeasurable)]
  calc ∫⁻ t in Set.Icc 0 T, ∫⁻ ω, ‖W t ω‖ₑ ^ 2 ∂P ∂volume
      ≤ ∫⁻ _ in Set.Icc 0 T, C ∂volume := setLIntegral_mono measurable_const hbound
    _ < ∞ := by
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top

end Bridges

end MVFBSDE
