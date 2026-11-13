/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples.FutureBrownian
import MVFBSDE.Bridges.Driver
import LevyStochCalc.Probability.CondExpModification
import LevyStochCalc.Probability.ProgressiveCadlag

/-!
# A grid driver as a martingale on `[0, T]` in the Brownian setting

On a Brownian setting `S` in dimension one, every driving martingale `w` on `π_N` is the grid
restriction of a driver on `[0, T]` in the sense of (2.1) read literally
(`Bridges.IsContinuousDriver`): `S.continuousDriver T N w` takes the value `w_k` at the grid time
`t_k` and, at every other time, the value at `t` of a right-continuous version of the martingale
`t ↦ 𝔼[w_N | 𝔽_t]` (LevyStochCalc's `condExpModif`). It is measurable jointly in `(ω, t)`, every
value lies in `L²(𝔽_t)`, it is a martingale for `𝔽` on `[0, T]`, and its grid values are `w`
(`isContinuousDriver_continuousDriver`, `gridValues_continuousDriver`).

`S.signDriver N` is this driver for the sign walk `S.signWalk N` of `T = 1`: one driver on
`[0, 1]` for each grid, all fixed before any threshold (`isContinuousDriver_signDriver`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- A version of `t ↦ 𝔼[ξ | 𝔽_t]` with right-continuous paths for `t ≥ 0` (LevyStochCalc's
`condExpModif`), and `0` at negative times. -/
def condExpVersion (ξ : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if t < 0 then 0
  else LevyStochCalc.Probability.condExpModif P S.filtration ξ t.toNNReal ω

lemma measurable_condExpVersion (ξ : Ω → ℝ) (t : ℝ) :
    Measurable[S.filtration t] (S.condExpVersion ξ t) := by
  haveI := S.isRightContinuous_filtration
  unfold condExpVersion
  split_ifs with ht
  · exact measurable_const
  · have h := LevyStochCalc.Probability.adapted_condExpModif (μ := P) (ℱ := S.filtration)
      (ξ := ξ) t.toNNReal
    rwa [LevyStochCalc.Probability.restrictNNReal_apply, Real.coe_toNNReal t (not_lt.1 ht)]
      at h

lemma tendsto_toNNReal_nhdsGT {t : ℝ} (ht : 0 ≤ t) :
    Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t.toNNReal) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg ht).2 hs

lemma tendsto_condExpVersion (ξ : Ω → ℝ) (ω : Ω) (t : ℝ) :
    Tendsto (fun s => S.condExpVersion ξ s ω) (𝓝[>] t) (𝓝 (S.condExpVersion ξ t ω)) := by
  rcases lt_or_ge t 0 with ht | ht
  · have hev : ∀ᶠ s in 𝓝[>] t, S.condExpVersion ξ s ω = S.condExpVersion ξ t ω := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
      simp [condExpVersion, ht, Set.mem_Iio.1 hs]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · have hc := (LevyStochCalc.Probability.continuousWithinAt_condExpModif (μ := P)
      (ℱ := S.filtration) (ξ := ξ) t.toNNReal ω).tendsto.comp (tendsto_toNNReal_nhdsGT ht)
    have hev : ∀ᶠ s in 𝓝[>] t, LevyStochCalc.Probability.condExpModif P S.filtration ξ
        s.toNNReal ω = S.condExpVersion ξ s ω := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : ¬ s < 0 := not_lt.2 (ht.trans (le_of_lt hs))
      simp [condExpVersion, this]
    have hval : S.condExpVersion ξ t ω =
        LevyStochCalc.Probability.condExpModif P S.filtration ξ t.toNNReal ω := by
      simp [condExpVersion, not_lt.2 ht]
    rw [hval]
    exact hc.congr' hev

/-- The version is measurable jointly in `(ω, t)`. -/
lemma measurable_condExpVersion_uncurry (ξ : Ω → ℝ) :
    Measurable fun p : Ω × ℝ => S.condExpVersion ξ p.2 p.1 :=
  (LevyStochCalc.Probability.measurable_uncurry_of_rightContinuous (ℱ := S.filtration)
    (S.measurable_condExpVersion ξ) (S.tendsto_condExpVersion ξ)).comp measurable_swap

lemma condExpVersion_ae_eq {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) {t : ℝ} (ht : 0 ≤ t) :
    S.condExpVersion ξ t =ᵐ[P] P[ξ | S.filtration t] := by
  haveI := S.isRightContinuous_filtration
  have h := LevyStochCalc.Probability.condExpModif_ae_eq (μ := P) (ℱ := S.filtration) hξ
    t.toNNReal
  rw [Real.coe_toNNReal t ht] at h
  refine Filter.EventuallyEq.trans ?_ h
  exact Filter.EventuallyEq.of_eq (funext fun ω => by simp [condExpVersion, not_lt.2 ht])

open Classical in
/-- The driver on `[0, T]` of a grid process `w` in dimension one: `w_k` at the grid time `t_k`
and, at every other time `t`, the right-continuous version of `𝔼[w_N | 𝔽_t]`. -/
def continuousDriver (T : ℝ) (N : ℕ) (w : Fin (N + 1) → Ω → Vec 1) : ℝ → Ω → Vec 1 :=
  fun t ω => if gridTime T N (Bridges.cellIndex T N t) = t then w (Bridges.cellIndex T N t) ω
    else S.condExpVersion (fun ω => w (Fin.last N) ω 0) t ω • EuclideanSpace.single 0 1

/-- The driver has the grid values `w`. -/
theorem gridValues_continuousDriver {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (w : Fin (N + 1) → Ω → Vec 1) :
    Bridges.gridValues T N (S.continuousDriver T N w) = w := by
  funext k
  have hk : Bridges.cellIndex T N (gridTime T N k) = k :=
    Fin.ext (Bridges.cellIndex_gridTime hT hN (Nat.lt_succ_iff.1 k.isLt))
  funext ω
  simp only [Bridges.gridValues, continuousDriver, hk, if_pos]

lemma measurable_cellIndex {T : ℝ} {N : ℕ} : Measurable (Bridges.cellIndex T N) := by
  have h : Measurable fun t : ℝ => min N ⌊t / stepSize T N⌋₊ :=
    (measurable_from_top (f := fun k : ℕ => min N k)).comp
      (Nat.measurable_floor.comp (measurable_id.div_const _))
  refine measurable_to_countable' fun k => ?_
  have : Bridges.cellIndex T N ⁻¹' {k} =
      (fun t : ℝ => min N ⌊t / stepSize T N⌋₊) ⁻¹' {(k : ℕ)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact h (measurableSet_singleton _)

/-- The driver is measurable jointly in `(ω, t)` when every `w_k` is measurable. -/
theorem measurable_continuousDriver {T : ℝ} {N : ℕ} {w : Fin (N + 1) → Ω → Vec 1}
    (hw : ∀ k, Measurable (w k)) :
    Measurable fun p : Ω × ℝ => S.continuousDriver T N w p.2 p.1 := by
  have hc : Measurable fun p : Ω × ℝ => Bridges.cellIndex T N p.2 :=
    measurable_cellIndex.comp measurable_snd
  have hgrid : MeasurableSet {p : Ω × ℝ | gridTime T N (Bridges.cellIndex T N p.2) = p.2} := by
    have hg : Measurable fun p : Ω × ℝ => gridTime T N (Bridges.cellIndex T N p.2) :=
      (measurable_from_top (f := fun k : Fin (N + 1) => gridTime T N k)).comp hc
    exact measurableSet_eq_fun hg measurable_snd
  have hw' : Measurable fun p : Ω × ℝ => w (Bridges.cellIndex T N p.2) p.1 := by
    have h2 : Measurable fun q : Ω × Fin (N + 1) => w q.2 q.1 :=
      measurable_from_prod_countable_left fun k => hw k
    exact h2.comp (measurable_fst.prodMk hc)
  have hv : Measurable fun p : Ω × ℝ =>
      S.condExpVersion (fun ω => w (Fin.last N) ω 0) p.2 p.1 •
        (EuclideanSpace.single 0 1 : Vec 1) :=
    (S.measurable_condExpVersion_uncurry _).smul_const _
  exact Measurable.ite hgrid hw' hv

/-- A vector of `ℝ^1` is its coordinate times the unit vector. -/
lemma vec_one_eq_smul (v : Vec 1) : v = v 0 • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i; simp

/-- At every time `t ≥ 0`, the driver of a square-integrable grid martingale is almost surely
`𝔼[w_N | 𝔽_t]`. -/
theorem continuousDriver_ae_eq {T : ℝ} (hT : 0 < T) {N : ℕ} {w : Fin (N + 1) → Ω → Vec 1}
    (hw : IsGridMartingale P S.filtration T N w) (hL2 : MemLp (w (Fin.last N)) 2 P) {t : ℝ}
    (ht : 0 ≤ t) :
    S.continuousDriver T N w t =ᵐ[P] P[w (Fin.last N) | S.filtration t] := by
  unfold continuousDriver
  split_ifs with h
  · have h1 := Bridges.IsGridMartingale.condExp_of_le hT.le hw
      (Fin.le_last (Bridges.cellIndex T N t))
    rw [h] at h1
    exact h1.symm
  · set ξ : Ω → ℝ := fun ω => w (Fin.last N) ω 0
    let L : ℝ →L[ℝ] Vec 1 :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
    have hξ : MemLp ξ 2 P :=
      (EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).comp_memLp' hL2
    have hwL : w (Fin.last N) = L ∘ ξ := by
      funext ω; simpa [L, ξ] using vec_one_eq_smul (w (Fin.last N) ω)
    have hcomm := L.comp_condExp_comm (m := S.filtration t) (hξ.integrable one_le_two)
    rw [← hwL] at hcomm
    filter_upwards [S.condExpVersion_ae_eq hξ ht, hcomm] with ω h1 h2
    rw [← h2, Function.comp_apply, ← h1]
    simp [L, ξ]

/-- The driver of a grid martingale is adapted. -/
theorem stronglyMeasurable_continuousDriver {T : ℝ} {N : ℕ} {w : Fin (N + 1) → Ω → Vec 1}
    (hw : IsGridMartingale P S.filtration T N w) (t : ℝ) :
    StronglyMeasurable[S.filtration t] (S.continuousDriver T N w t) := by
  unfold continuousDriver
  split_ifs with h
  · have h1 := hw.adapted (Bridges.cellIndex T N t)
    rwa [h] at h1
  · exact ((S.measurable_condExpVersion _ t).smul_const _).stronglyMeasurable

/-- **A grid driver is the grid restriction of a driver on `[0, T]`.** In the Brownian setting
of dimension one, the driver `S.continuousDriver T N w` of a driving martingale `w` on `π_N`
satisfies (2.1) read literally (`Bridges.IsContinuousDriver`). -/
theorem isContinuousDriver_continuousDriver {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {w : Fin (N + 1) → Ω → Vec 1} (hw : IsDrivingMartingale P S.filtration T N w) :
    Bridges.IsContinuousDriver P S.filtration T N (S.continuousDriver T N w) := by
  have hL2 := (hw.adaptedL2 (Fin.last N)).2
  refine ⟨fun t ht => ⟨S.stronglyMeasurable_continuousDriver hw.martingale t,
      (hL2.condExp one_le_two).ae_eq (S.continuousDriver_ae_eq hT hw.martingale hL2 ht.1).symm⟩,
    S.measurable_continuousDriver fun k => ((hw.adaptedL2 k).1.mono
      (S.filtration.le _)).measurable,
    Bridges.isMartingaleOn_of_ae_eq_condExp
      (fun t _ => S.stronglyMeasurable_continuousDriver hw.martingale t)
      (fun t ht => S.continuousDriver_ae_eq hT hw.martingale hL2 ht.1), fun i => ?_⟩
  rw [S.gridValues_continuousDriver hT hN]
  exact hw.condCov i

/-- The sign walk of `π_N` (`T = 1`) as a driver on `[0, 1]`. -/
def signDriver (N : ℕ) : ℝ → Ω → Vec 1 := S.continuousDriver 1 N (S.signWalk N)

theorem gridValues_signDriver {N : ℕ} (hN : 1 ≤ N) :
    Bridges.gridValues 1 N (S.signDriver N) = S.signWalk N :=
  S.gridValues_continuousDriver one_pos hN _

/-- The sign walk of every grid `π_N` is the grid restriction of a driver on `[0, 1]`, and the
family `N ↦ S.signDriver N` is defined before any threshold. -/
theorem isContinuousDriver_signDriver {N : ℕ} (hN : 1 ≤ N) :
    Bridges.IsContinuousDriver P S.filtration 1 N (S.signDriver N) :=
  S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_signWalk hN)

end BrownianSetting

end MVFBSDE
