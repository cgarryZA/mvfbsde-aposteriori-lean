/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Contraction
import MVFBSDE.Bridges.GridMartingale
import MVFBSDE.Acceptance.Section2WellPosedness
import MVFBSDEContinuous.Acceptance.Section2Justified

/-!
# A witness of the hypotheses of Proposition 2.4 on `[0, T]`

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) read with the solution
space of Definition 2.1 on `[0, T]` (`PaperSpec.moc_bwd_imp_original_adapted`) assumes unique
solvability of (2.3) at `λ₀` in that space. Its hypotheses hold together on the coin space with
a filtration constant on the cells of the grid.

* `Bridges.stepFiltration 𝓖 T N`: the filtration equal to `𝓖_{t_k}` on `[t_k, t_{k+1})`. It
  agrees with `𝓖` at the grid times (`stepFiltration_gridTime`) and is constant on the cells
  (`stepFiltration_cell`).
* `Bridges.isContinuousDriver_stepExtension`: the step extension of a driving martingale for `𝓖`
  on the grid `π_N` is a driver on `[0, T]` for the step filtration.
* `Bridges.not_isDrivingMartingale_stepFiltration`: the step filtration on `π_N` carries no
  driving martingale on a finer grid `π_{N'}`, `N' > N`.
* `Bridges.stabilityFromAdapted_stepFiltration`: the estimate of Proposition 2.1 with adapted
  coefficients from a threshold `N₀ ≤ N` for `𝓖` gives it from `N` for the step filtration.
* `moc_bwd_imp_original_adapted_hypotheses`: for every constant `C` with which the estimate of
  Proposition 2.1 holds uniformly for `T = 1`, `G = I_1`, `α = β₁ = β₂ = L = 1`, there is `N`
  such that the coin space with the step filtration of the coin filtration on `π_N`, the linear
  generator, the initial value `coinInit`, the threshold `N₀ = N` and the step extension of the
  coin walk satisfy all hypotheses of `PaperSpec.moc_bwd_imp_original_adapted`, at every
  `λ₀ ∈ [0, 1]`.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

namespace Bridges

section StepFiltration

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The step filtration of `𝓖` on the grid `π_N`: at time `t` it is `𝓖_{t_k}` with
`k = ⌊t / τ_N⌋`, so that it is constant on every cell `[t_k, t_{k+1})`. -/
def stepFiltration (𝓖 : Filtration ℝ m0) (T : ℝ) (N : ℕ) : Filtration ℝ m0 where
  seq t := 𝓖 (gridTime T N ⌊t / stepSize T N⌋₊)
  mono' s t hst := by
    refine 𝓖.mono ?_
    unfold gridTime
    rcases le_or_gt 0 (stepSize T N) with hτ | hτ
    · exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (Nat.floor_le_floor (div_le_div_of_nonneg_right hst hτ))) hτ
    · exact mul_le_mul_of_nonpos_right
        (Nat.cast_le.2 (Nat.floor_le_floor (div_le_div_of_nonpos_of_le hτ.le hst))) hτ.le
  le' _ := 𝓖.le _

variable {𝓖 : Filtration ℝ m0} {T : ℝ} {N : ℕ}

lemma stepFiltration_apply (t : ℝ) :
    stepFiltration 𝓖 T N t = 𝓖 (gridTime T N ⌊t / stepSize T N⌋₊) := rfl

lemma stepFiltration_gridTime (hT : 0 < T) (hN : 1 ≤ N) (k : ℕ) :
    stepFiltration 𝓖 T N (gridTime T N k) = 𝓖 (gridTime T N k) := by
  rw [stepFiltration_apply]
  congr 2
  unfold gridTime
  rw [mul_div_cancel_right₀ _ (stepSize_pos hT hN).ne', Nat.floor_natCast]

lemma stepFiltration_zero (hT : 0 < T) (hN : 1 ≤ N) : stepFiltration 𝓖 T N 0 = 𝓖 0 := by
  have h := stepFiltration_gridTime (𝓖 := 𝓖) hT hN 0
  simpa [gridTime] using h

lemma stepFiltration_self (hT : 0 < T) (hN : 1 ≤ N) : stepFiltration 𝓖 T N T = 𝓖 T := by
  have h := stepFiltration_gridTime (𝓖 := 𝓖) hT hN N
  rwa [gridTime_self hN] at h

lemma stepFiltration_le (hT : 0 < T) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    stepFiltration 𝓖 T N t ≤ 𝓖 t := by
  have hτ := stepSize_pos hT hN
  rw [stepFiltration_apply]
  refine 𝓖.mono ?_
  unfold gridTime
  calc (⌊t / stepSize T N⌋₊ : ℝ) * stepSize T N ≤ t / stepSize T N * stepSize T N :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hτ.le)) hτ.le
    _ = t := div_mul_cancel₀ t hτ.ne'

/-- The step filtration is constant on every cell `[t_i, t_{i+1})`. -/
lemma stepFiltration_cell (hT : 0 < T) (hN : 1 ≤ N) :
    ∀ i : Fin N, ∀ t ∈ Set.Ico (gridTime T N i) (gridTime T N ((i : ℕ) + 1)),
      stepFiltration 𝓖 T N t = stepFiltration 𝓖 T N (gridTime T N i) := by
  intro i t ht
  have h := cellIndex_eq_of_mem hT hN i.isLt ht
  simp only [cellIndex] at h
  have hfl : ⌊t / stepSize T N⌋₊ = i := by have := i.isLt; omega
  rw [stepFiltration_gridTime hT hN, stepFiltration_apply, hfl]

end StepFiltration

section Congr

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 𝓕' : Filtration ℝ m0}
  {T : ℝ} {N n m d : ℕ}

lemma gridAdaptedL2_of_gridEq {E : Type*} [NormedAddCommGroup E]
    (h : ∀ k : ℕ, 𝓕 (gridTime T N k) = 𝓕' (gridTime T N k)) {k : ℕ} {U : Fin k → Ω → E}
    (hU : GridAdaptedL2 P 𝓕 T N U) : GridAdaptedL2 P 𝓕' T N U := fun i => by
  rw [← h]; exact hU i

lemma isGridMartingale_of_gridEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : ∀ k : ℕ, 𝓕 (gridTime T N k) = 𝓕' (gridTime T N k))
    {U : Fin (N + 1) → Ω → E} (hU : IsGridMartingale P 𝓕 T N U) :
    IsGridMartingale P 𝓕' T N U :=
  ⟨fun i => by rw [← h]; exact hU.adapted i, hU.integrable,
    fun i => by rw [← h]; exact hU.condExp_succ i⟩

lemma isDrivingMartingale_of_gridEq (h : ∀ k : ℕ, 𝓕 (gridTime T N k) = 𝓕' (gridTime T N k))
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) :
    IsDrivingMartingale P 𝓕' T N W :=
  ⟨gridAdaptedL2_of_gridEq h hW.adaptedL2, isGridMartingale_of_gridEq h hW.martingale,
    fun i => by rw [← h]; exact hW.condCov i⟩

lemma inSN_of_gridEq (h : ∀ k : ℕ, 𝓕 (gridTime T N k) = 𝓕' (gridTime T N k))
    {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) :
    InSN P 𝓕' T N W u :=
  ⟨gridAdaptedL2_of_gridEq h hu.X, gridAdaptedL2_of_gridEq h hu.Y,
    gridAdaptedL2_of_gridEq h hu.Z, gridAdaptedL2_of_gridEq h hu.M, hu.M_zero,
    isGridMartingale_of_gridEq h hu.martingale, isGridMartingale_of_gridEq h hu.orthogonal⟩

lemma admissible_of_gridEq (h : ∀ k : ℕ, 𝓕 (gridTime T N k) = 𝓕' (gridTime T N k))
    (hT : 𝓕 T = 𝓕' T) {s : Sources Ω n m d N} (hs : s.Admissible P 𝓕 T N) :
    s.Admissible P 𝓕' T N :=
  ⟨gridAdaptedL2_of_gridEq h hs.φ, gridAdaptedL2_of_gridEq h hs.ψ,
    gridAdaptedL2_of_gridEq h hs.γ, by rw [← hT]; exact hs.η⟩

lemma coeffIntegrability_mono (h : ∀ t ∈ Set.Icc 0 T, 𝓕 t ≤ 𝓕' t) (hT : 0 ≤ T)
    {gen : Generator Ω n m d} (hc : CoeffIntegrability P 𝓕 T gen) :
    CoeffIntegrability P 𝓕' T gen :=
  ⟨fun t ht => ⟨(hc.b t ht).1.mono (h t ht), (hc.b t ht).2⟩,
    fun t ht => ⟨(hc.σ t ht).1.mono (h t ht), (hc.σ t ht).2⟩,
    fun t ht => ⟨(hc.f t ht).1.mono (h t ht), (hc.f t ht).2⟩,
    ⟨hc.g.1.mono (h T ⟨hT, le_rfl⟩), hc.g.2⟩⟩

lemma isAdapted_mono (h : ∀ t ∈ Set.Icc 0 T, 𝓕 t ≤ 𝓕' t) (hT : 0 ≤ T)
    {gen : Generator Ω n m d} (ha : gen.IsAdapted 𝓕 T) : gen.IsAdapted 𝓕' T := by
  have hp : ∀ {β : Type} [MeasurableSpace β] {a b : MeasurableSpace Ω}, a ≤ b →
      (a.prod inferInstance : MeasurableSpace (Ω × β)) ≤ b.prod inferInstance :=
    fun hab => sup_le_sup_right (MeasurableSpace.comap_mono hab) _
  exact ⟨fun t ht μ hμ => (ha.b t ht μ hμ).mono (hp (h t ht)) le_rfl,
    fun t ht μ hμ => (ha.σ t ht μ hμ).mono (hp (h t ht)) le_rfl,
    fun t ht μ hμ => (ha.f t ht μ hμ).mono (hp (h t ht)) le_rfl,
    fun ν hν => (ha.g ν hν).mono (hp (h T ⟨hT, le_rfl⟩)) le_rfl⟩

end Congr

section Driver

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ m0}
  {T : ℝ} {N d : ℕ}

lemma measurable_cellIndex' : Measurable (cellIndex T N) := by
  have h : Measurable fun t : ℝ => min N ⌊t / stepSize T N⌋₊ :=
    (measurable_from_top (f := fun k : ℕ => min N k)).comp
      (Nat.measurable_floor.comp (measurable_id.div_const _))
  refine measurable_to_countable' fun k => ?_
  have : cellIndex T N ⁻¹' {k} =
      (fun t : ℝ => min N ⌊t / stepSize T N⌋₊) ⁻¹' {(k : ℕ)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact h (measurableSet_singleton _)

/-- The step extension of a driving martingale for `𝓖` on the grid `π_N` is a driver on
`[0, T]` for the step filtration of `𝓖` on `π_N`. -/
theorem isContinuousDriver_stepExtension [IsFiniteMeasure P] (hT : 0 < T) (hN : 1 ≤ N)
    {w : Fin (N + 1) → Ω → Vec d} (hw : IsDrivingMartingale P 𝓖 T N w) :
    IsContinuousDriver P (stepFiltration 𝓖 T N) T N (stepExtension T N w) := by
  have hw' : IsDrivingMartingale P (stepFiltration 𝓖 T N) T N w :=
    isDrivingMartingale_of_gridEq (fun k => (stepFiltration_gridTime hT hN k).symm) hw
  have hgv := gridValues_stepExtension hT hN w
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · exact ⟨(hw'.adaptedL2 _).1.mono
      ((stepFiltration 𝓖 T N).mono (gridTime_cellIndex_le hT hN ht.1)), (hw'.adaptedL2 _).2⟩
  · have hc : Measurable fun p : Ω × ℝ => cellIndex T N p.2 :=
      measurable_cellIndex'.comp measurable_snd
    have h2 : Measurable fun q : Ω × Fin (N + 1) => w q.2 q.1 :=
      measurable_from_prod_countable_left fun k =>
        ((hw.adaptedL2 k).1.mono (𝓖.le _)).measurable
    exact h2.comp (measurable_fst.prodMk hc)
  · refine isMartingaleOn_of_isGridMartingale hT hN (stepFiltration_cell hT hN)
      (isStepProcess_stepExtension hT hN w) ?_
    rw [hgv]; exact hw'.martingale
  · rw [hgv]; exact hw'.condCov

/-- On the step filtration of `π_N` the grid `π_{N'}`, `N' > N`, carries no driving
martingale: some cell of `π_{N'}` lies inside a cell of `π_N`, where the filtration does not
grow, so the increment there vanishes against its conditional covariance `τ_{N'} I_d`. -/
theorem not_isDrivingMartingale_stepFiltration [IsProbabilityMeasure P] (hT : 0 < T)
    (hN : 1 ≤ N) (hd : 0 < d) {N' : ℕ} (hlt : N < N') (W : Fin (N' + 1) → Ω → Vec d) :
    ¬ IsDrivingMartingale P (stepFiltration 𝓖 T N) T N' W := by
  intro hW
  have hτ := stepSize_pos hT hN
  have hN' : 1 ≤ N' := by omega
  obtain ⟨j, hj, heq⟩ : ∃ j < N', ⌊gridTime T N' (j + 1) / stepSize T N⌋₊ =
      ⌊gridTime T N' j / stepSize T N⌋₊ := by
    by_contra hcon
    push Not at hcon
    have key : ∀ k ≤ N', k ≤ ⌊gridTime T N' k / stepSize T N⌋₊ := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hcon k (by omega)
        have h3 : ⌊gridTime T N' k / stepSize T N⌋₊ ≤
            ⌊gridTime T N' ((k + 1 : ℕ)) / stepSize T N⌋₊ :=
          Nat.floor_le_floor (div_le_div_of_nonneg_right (gridTime_mono hT.le N' (by omega))
            hτ.le)
        omega
    have hfl : ⌊gridTime T N' N' / stepSize T N⌋₊ = N := by
      rw [gridTime_self hN', stepSize, div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne',
        Nat.floor_natCast]
    have := key N' le_rfl
    omega
  set i : Fin N' := ⟨j, hj⟩
  have hF : stepFiltration 𝓖 T N (gridTime T N' (i.succ : ℕ)) =
      stepFiltration 𝓖 T N (gridTime T N' (i.castSucc : ℕ)) := by
    rw [stepFiltration_apply, stepFiltration_apply, Fin.val_succ, Fin.val_castSucc]
    rw [heq]
  have hmeas : StronglyMeasurable[stepFiltration 𝓖 T N (gridTime T N' i)] (W i.succ) := by
    have := hW.martingale.adapted i.succ
    rw [hF] at this
    exact this
  have hce := hW.martingale.condExp_succ i
  rw [condExp_of_stronglyMeasurable ((stepFiltration 𝓖 T N).le _) hmeas
    (hW.martingale.integrable _)] at hce
  have hzero : (fun ω => Mat.outer (increment W i ω) (increment W i ω)) =ᵐ[P] 0 := by
    filter_upwards [hce] with ω hω
    simp [increment_apply, hω]
  have h2 := (condExp_congr_ae hzero).symm.trans (hW.condCov i)
  rw [condExp_zero] at h2
  obtain ⟨ω, hω⟩ := h2.exists
  have h3 := congrArg (fun A : Mat d d => A (⟨0, hd⟩, ⟨0, hd⟩)) hω
  simp [Mat.identity] at h3
  exact (stepSize_pos hT hN').ne' h3.symm

end Driver

section Stability

variable {n m d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω} {P : Measure Ω}
  {𝓖 : Filtration ℝ m0} {T : ℝ} {N : ℕ}

/-- The estimate of Proposition 2.1 with adapted coefficients from a threshold `N₀ ≤ N` for `𝓖`
gives it from `N` for the step filtration of `𝓖` on `π_N`, with the same constant: at `N` the
two filtrations agree at the grid times and the step filtration is the smaller, and from `N + 1`
on the step filtration carries no driving martingale. -/
theorem stabilityFromAdapted_stepFiltration [IsProbabilityMeasure P] (hT : 0 < T)
    (hN : 1 ≤ N) (hd : 0 < d) {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
    {β₁ β₂ : ℝ} {N₀ : ℕ} {C : ℝ}
    (hst : PaperSpec.StabilityFromAdapted P 𝓖 T gen G β₁ β₂ N₀ C) (hNN : N₀ ≤ N) :
    PaperSpec.StabilityFromAdapted P (stepFiltration 𝓖 T N) T gen G β₁ β₂ N C := by
  intro N' hN' hNN' W hW lam hlam u s ξ₀ hu hs hξ hsu u' gen' s' ξ₀' hu' hm hci had' hs' hξ'
    hsu'
  rcases hNN'.eq_or_lt with h | h
  · subst h
    have hg : ∀ k : ℕ, stepFiltration 𝓖 T N (gridTime T N k) = 𝓖 (gridTime T N k) :=
      stepFiltration_gridTime hT hN
    have hle : ∀ t ∈ Set.Icc 0 T, stepFiltration 𝓖 T N t ≤ 𝓖 t :=
      fun t ht => stepFiltration_le hT hN ht.1
    have h0 := stepFiltration_zero (𝓖 := 𝓖) hT hN
    have hTT := stepFiltration_self (𝓖 := 𝓖) hT hN
    exact hst N hN' hNN W (isDrivingMartingale_of_gridEq hg hW) lam hlam u s ξ₀
      (inSN_of_gridEq hg hu) (admissible_of_gridEq hg hTT hs) (by rw [← h0]; exact hξ) hsu u'
      gen' s' ξ₀' (inSN_of_gridEq hg hu') hm (coeffIntegrability_mono hle hT.le hci)
      (isAdapted_mono hle hT.le had') (admissible_of_gridEq hg hTT hs')
      (by rw [← h0]; exact hξ') hsu'
  · exact absurd hW (not_isDrivingMartingale_stepFiltration hT hN hd h W)

end Stability

end Bridges

namespace Acceptance

open Bridges

/-- The hypotheses of `PaperSpec.moc_bwd_imp_original_adapted` hold together for `T = 1`,
`n = m = d = 1`, `G = I_1`, `α = β₁ = β₂ = L = 1` and every constant `C` with which the
estimate of Proposition 2.1 holds uniformly for these constants (such a `C > 0` exists): for
some `N ≥ 1`, on the coin space with the step filtration of the coin filtration on `π_N`, the
linear generator is adapted and satisfies (H.1) with the initial value `coinInit`, the estimate
holds with `C` from the threshold `N`, the step extension of the coin walk is a driver on
`[0, 1]` for `π_N`, and (2.3) at every `λ₀ ∈ [0, 1]` is uniquely solvable for all sources in
the solution space of Definition 2.1 on `[0, 1]`. -/
theorem moc_bwd_imp_original_adapted_hypotheses :
    (∃ C : ℝ, 0 < C ∧ PaperSpec.UniformStabilityAdapted 1 1 1 1 1 1 1 1 C) ∧
    ∀ C : ℝ, PaperSpec.UniformStabilityAdapted 1 1 1 1 1 1 1 1 C →
    ∃ N : ℕ, 1 ≤ N ∧
      IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure (stepFiltration coinFiltration 1 N) 1 coinInit
        (linearGenerator CoinSpace 1) 1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted (stepFiltration coinFiltration 1 N) 1 ∧
      PaperSpec.StabilityFromAdapted coinMeasure (stepFiltration coinFiltration 1 N) 1
        (linearGenerator CoinSpace 1) 1 1 1 N C ∧
      IsContinuousDriver coinMeasure (stepFiltration coinFiltration 1 N) 1 N
        (stepExtension 1 N (coinWalk 1 N)) ∧
      ∀ lam₀ ∈ Set.Icc (0 : ℝ) 1,
        PaperSpec.LiteralUniquelySolvable coinMeasure (stepFiltration coinFiltration 1 N) 1 N 1
          1 1 lam₀ coinInit (linearGenerator CoinSpace 1)
          (stepExtension 1 N (coinWalk 1 N)) := by
  refine ⟨stab_exp_dependence_adapted 1 1 one_pos one_pos 1 one_pos 1 1 1 1 1,
    fun C hU => ?_⟩
  have hH := coin_assumptionH1
  have had : (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 :=
    linearGenerator_isAdapted coinFiltration 1
  obtain ⟨N₀, hN₀, hst⟩ := hU 1 one_pos CoinSpace _ coinMeasure inferInstance coinFiltration
    (linearGenerator CoinSpace 1) hH.measurable hH.monotone hH.lipschitz hH.integrable.coeff had
  obtain ⟨N₁, hN₁, hsol⟩ := coin_uniquelySolvable
  set N := max N₀ N₁ with hNdef
  have hN : 1 ≤ N := hN₀.trans (le_max_left _ _)
  have hg : ∀ k : ℕ, stepFiltration coinFiltration 1 N (gridTime 1 N k) =
      coinFiltration (gridTime 1 N k) := stepFiltration_gridTime one_pos hN
  have hg' : ∀ k : ℕ, coinFiltration (gridTime 1 N k) =
      stepFiltration coinFiltration 1 N (gridTime 1 N k) := fun k => (hg k).symm
  have hTT := stepFiltration_self (𝓖 := coinFiltration) one_pos hN
  have hgv := gridValues_stepExtension one_pos hN (coinWalk 1 N)
  refine ⟨N, hN, inferInstance, linearGenerator_assumptionH1 _ _ _
      (by rw [stepFiltration_zero one_pos hN]; exact memL2At_coinInit),
    linearGenerator_isAdapted _ 1,
    stabilityFromAdapted_stepFiltration one_pos hN one_pos hst (le_max_left _ _),
    isContinuousDriver_stepExtension one_pos hN (isDrivingMartingale_coinWalk one_pos hN),
    fun lam₀ hlam₀ s hs => ?_⟩
  obtain ⟨⟨u, hu, hsu⟩, huniq⟩ :=
    hsol N (le_max_right _ _) lam₀ hlam₀ s (admissible_of_gridEq hg hTT hs)
  obtain ⟨hl, ht⟩ := LiteralInSN.of_inSN one_pos hN (stepFiltration_cell one_pos hN)
    (inSN_of_gridEq hg' hu)
  refine ⟨⟨_, _, _, _, hl, ?_⟩, fun X Y Z M X' Y' Z' M' h hs₁ h' hs₂ => ?_⟩
  · rw [ht, hgv]; exact hsu
  · have h1 := h.inSN zero_le_one hN
    have h2 := h'.inSN zero_le_one hN
    rw [hgv] at h1 h2 hs₁ hs₂
    exact huniq _ _ (inSN_of_gridEq hg h1) hs₁ (inSN_of_gridEq hg h2) hs₂

end Acceptance

end MVFBSDE
