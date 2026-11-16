/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4Dependence
import MVFBSDEContinuous.Horizon.ItoTransfer
import MVFBSDEContinuous.Filtration.Blumenthal

/-!
# Witnesses for the statements of Section 4 on the horizon `[0, T]`

A theorem named `<name>_hypotheses` is a witness: it shows that the hypotheses of
`PaperSpec.<name>` hold together at one instance, so that the proposition is not vacuous. Here
`<name>` is a statement of `MVFBSDEContinuous.PaperSpec.Section4Horizon` or
`MVFBSDEContinuous.PaperSpec.Section4HorizonRemark`, posed in a finite-horizon setting.

* `BrownianSetting.restrict S T`: the restriction of a `BrownianSetting` to `[0, T]`, a
  `BrownianSettingOn` with the same coordinates and the same `𝓕₀`.
* `BrownianSetting.restrict_filtration`: for `t ≤ T` its filtration at `t` is `S.filtration t`
  (the augmented natural filtration is the augmented right-continuous one,
  `BrownianSetting.filtration_apply_eq_aug`).
* `BrownianSetting.isMatItoIntegralAt_itoIntegral`: the Itô integral of the setting at
  `t ∈ [0, T]` is the Itô integral of `IsMatItoIntegralAt` for the restricted filtration, by the
  isometry of the elementary integral against the `L²` integral.
* `SolvesMVFBSDE.restrict`: a solution of (1.1) in `S` is a solution on `[0, T]` in
  `S.restrict T`.

The instances are those of `MVFBSDEContinuous.Acceptance.Section4Witnesses`, with `T = 1`, read in
the restricted setting: the generator `terminalGenerator S 1` with the solution
`(termX S, termY S, termZ)` (`𝔼|Y_t|² = t`) and the discrete solutions `termTuple S 1 N`, and, for
the rate claim of Remark 4.1, the linear generator with the solution `X_t = Y_t = e^{-t} e₁`,
`Z = 0` and its decoupling fields.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

namespace BrownianSetting

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  (S : BrownianSetting P d)

/-- The restriction of a Brownian setting to the horizon `[0, T]`: the coordinates of its motion,
Brownian on `[0, T]` and independent as `[0, T]`-paths, and its initial σ-algebra `𝓕₀`. -/
def restrict (T : ℝ) : Bridges.BrownianSettingOn P T d where
  W k := (S.motion.W k).W
  isBrownian k :=
    { measurable := fun t _ => (S.motion.W k).measurable_eval t
      joint_measurable := (S.motion.W k).joint_measurable.comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
      initial_zero := (S.motion.W k).initial_zero
      increment_gaussian := fun _ _ hs hst _ => Bridges.map_sub_of_le' (S.motion.W k) hs hst.le
      continuous_paths := (S.motion.W k).continuous_paths.mono fun _ h => h.continuousOn
      indep_increment := fun _ _ hs hst _ => Bridges.indep_sub_of_le' (S.motion.W k) hs hst.le }
  indep_components := S.motion.components_independent.comp
    (fun _ (f : ℝ → ℝ) (t : Set.Icc (0 : ℝ) T) => f t)
    fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _
  initial := S.initial
  initial_le := S.initial_le
  indep_initial := indep_of_indep_of_le_right S.indep_initial
    (iSup_mono fun _ => iSup₂_le fun t _ => le_iSup_of_le t le_rfl)

lemma restrict_W (T : ℝ) (k : Fin d) : (S.restrict T).W k = (S.motion.W k).W := rfl

/-- For `t ≤ T`, the filtration of the restriction of `S` to `[0, T]` at `t` is the filtration
of `S` at `t`. -/
theorem restrict_filtration (T : ℝ) {t : ℝ} (ht : t ≤ T) :
    (S.restrict T).filtration t = S.filtration t := by
  rw [S.filtration_apply_eq_aug, Bridges.BrownianSettingOn.filtration_apply]
  have hRle : (S.restrict T).rawFiltration t ≤ m0 := (S.restrict T).rawFiltration.le t
  have hle : (S.restrict T).rawFiltration t ≤ S.rawFiltration t := by
    refine sup_le_sup_left ?_ _
    change (⨆ k, ⨆ s ∈ Set.Icc 0 (min t T),
        MeasurableSpace.comap ((S.motion.W k).W s) inferInstance) ≤ S.motion.naturalFiltration t
    rw [MultidimBrownianMotion.naturalFiltration_apply]
    refine iSup_mono fun k => iSup₂_le fun s hs => ?_
    change MeasurableSpace.comap ((S.motion.W k).W s) inferInstance ≤
      ⨆ j ≤ t, MeasurableSpace.comap ((S.motion.W k).W j) inferInstance
    exact le_iSup₂_of_le (f := fun j (_ : j ≤ t) =>
      MeasurableSpace.comap ((S.motion.W k).W j) inferInstance) s
      (hs.2.trans (min_le_left _ _)) le_rfl
  refine le_antisymm (aug_mono hle) (aug_le_of_le_aug ?_)
  refine sup_le ((le_sup_left : S.initial ≤ S.initial ⊔ (S.restrict T).pathSigma t).trans
    (le_aug hRle)) ?_
  rw [MultidimBrownianMotion.naturalFiltration_apply]
  refine iSup_le fun k => ?_
  change (⨆ j ≤ t, MeasurableSpace.comap ((S.motion.W k).W j) inferInstance) ≤ _
  refine iSup₂_le fun j hj => ?_
  rcases lt_or_ge j 0 with hj0 | hj0
  · exact (comap_le_trivialSigma (y := 0) ((S.motion.W k).measurable_eval j)
      ((S.motion.W k).negative_zero j hj0)).trans (trivialSigma_le_aug (P := P) _)
  · refine le_trans ?_ (le_aug hRle)
    refine le_sup_of_le_right (le_trans ?_ (le_iSup _ k))
    exact le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 (min t T)) =>
      MeasurableSpace.comap ((S.motion.W k).W s) inferInstance) j ⟨hj0, le_min hj (hj.trans ht)⟩

lemma restrict_gridW (T : ℝ) (N : ℕ) : (S.restrict T).gridW N = S.gridW T N := rfl

/-- **The scalar Itô integral of the setting is an Itô integral on `[0, T]`.** For an integrand
`h` of the `L²` integral against `W^j` for `S.filtration` and `t ∈ [0, T]`, the `L²` integral at
`t` is the Itô integral of `IsItoIntegralAt` for the filtration of `S.restrict T`. -/
theorem isItoIntegralAt_stochasticIntegralBrownian (T : ℝ) (j : Fin d) {h : Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry h)) (hp : ProgressivelyMeasurable S.filtration h)
    (hq : ∀ T', 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IsItoIntegralAt P (S.restrict T).filtration T (S.motion.W j).W h t
      (stochasticIntegralBrownian (S.motion.W j) S.filtration (S.isBrownianFiltration j) h hm hp
        hq t) := by
  refine ⟨((stochasticIntegralBrownian_stronglyAdapted (S.motion.W j) S.filtration
      (S.isBrownianFiltration j) _ hm hp hq t).mono (S.filtration.le t)).aestronglyMeasurable,
    fun G hGa hGl => ?_⟩
  have hGa' : ∀ n i, StronglyMeasurable[S.filtration ((G n).partition (Fin.castSucc i))]
      ((G n).ξ i) := by
    intro n i
    have h1 := hGa n i
    rwa [S.restrict_filtration T ((G n).partition_mem _).2] at h1
  rcases ht.1.lt_or_eq with htp | ht0
  · refine hGl.congr fun n => ?_
    exact (isometry_simple_sub_stochasticIntegralBrownian (S.motion.W j) S.filtration
      (S.isBrownianFiltration j) (G n) (hGa' n) h hm hp hq htp).symm
  · subst ht0
    have hI0 := stochasticIntegralBrownian_ae_zero_of_nonpos (S.motion.W j) S.filtration
      (S.isBrownianFiltration j) _ hm hp hq le_rfl
    have hF0 : ∀ n ω, elemIntegral (S.motion.W j).W (G n) 0 ω = 0 := by
      intro n ω
      simp only [elemIntegral]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right ((G n).partition_mem _).1, min_eq_right ((G n).partition_mem _).1]
      simp
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    rw [lintegral_congr_ae (g := fun _ => 0) (hI0.mono fun ω hω => by simp [hF0 n ω, hω])]
    simp

/-- **The Itô integral of the setting is an Itô integral on `[0, T]`.** For an integrand `H` of
the Itô integral on `[0, T]` for `S.filtration` and `t ∈ [0, T]`, `S.itoIntegral hH t` is the
Itô integral of `IsMatItoIntegralAt` for the coordinates and the filtration of `S.restrict T`. -/
theorem isMatItoIntegralAt_itoIntegral (T : ℝ) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P S.filtration T H) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IsMatItoIntegralAt P (S.restrict T).filtration T (S.restrict T).W H t
      (S.itoIntegral hH t) :=
  ⟨fun a j => stochasticIntegralBrownian (S.motion.W j) S.filtration (S.isBrownianFiltration j)
      (fun ω s => extendByZero T H s ω (a, j)) (hH.measurable_entry a j)
      (hH.progressive_entry a j) (hH.lintegral_entry_lt_top a j) t,
    fun _ j => S.isItoIntegralAt_stochasticIntegralBrownian T j _ _ _ ht,
    ae_of_all _ fun _ => rfl⟩

end BrownianSetting

section Congr

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d N : ℕ} {T : ℝ}
  {𝓕 𝓖 : Filtration ℝ m0}

lemma InM2.congr_filtration {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (h : ∀ t ≤ T, 𝓖 t = 𝓕 t) {U : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) : InM2 P 𝓖 T U :=
  ⟨fun t ht => by rw [h t ht.2]; exact hU.adapted t ht, hU.measurable, hU.sq_integrable⟩

lemma IsItoIntegrand.congr_filtration {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (h : ∀ t ≤ T, 𝓖 t = 𝓕 t) {U : ℝ → Ω → E} (hU : IsItoIntegrand P 𝓕 T U) :
    IsItoIntegrand P 𝓖 T U :=
  ⟨hU.measurable, fun t ht => by rw [h t ht.2]; exact hU.progressive t ht, hU.sq_integrable⟩

lemma AssumptionH1.congr_filtration (hT : 0 ≤ T) (h : ∀ t ≤ T, 𝓖 t = 𝓕 t) {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L) : AssumptionH1 P 𝓖 T ξ₀ gen G α β₁ β₂ L where
  measurable := hH.measurable
  monotone := hH.monotone
  lipschitz := hH.lipschitz
  integrable :=
    ⟨by rw [h 0 hT]; exact hH.integrable.init,
      ⟨fun t ht => by rw [h t ht.2]; exact hH.integrable.coeff.b t ht,
        fun t ht => by rw [h t ht.2]; exact hH.integrable.coeff.σ t ht,
        fun t ht => by rw [h t ht.2]; exact hH.integrable.coeff.f t ht,
        by rw [h T le_rfl]; exact hH.integrable.coeff.g⟩⟩

lemma Generator.IsAdapted.congr_filtration (h : ∀ t ≤ T, 𝓖 t = 𝓕 t)
    {gen : Generator Ω n m d} (hg : gen.IsAdapted 𝓕 T) : gen.IsAdapted 𝓖 T where
  b t ht μ hμ := by rw [h t ht.2]; exact hg.b t ht μ hμ
  σ t ht μ hμ := by rw [h t ht.2]; exact hg.σ t ht μ hμ
  f t ht μ hμ := by rw [h t ht.2]; exact hg.f t ht μ hμ
  g ν hν := by rw [h T le_rfl]; exact hg.g ν hν

section Grid

variable (hT : 0 < T) (h : ∀ t ≤ T, 𝓖 t = 𝓕 t)
include hT h

lemma GridAdaptedL2.congr_filtration {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (hk : k ≤ N + 1) {U : Fin k → Ω → E} (hU : GridAdaptedL2 P 𝓕 T N U) :
    GridAdaptedL2 P 𝓖 T N U := fun i => by
  rw [h _ (ItoStep.gridTime_le_T hT (by have := i.isLt; omega))]
  exact hU i

lemma IsGridMartingale.congr_filtration {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Fin (N + 1) → Ω → E} (hU : IsGridMartingale P 𝓕 T N U) :
    IsGridMartingale P 𝓖 T N U where
  adapted i := by
    rw [h _ (ItoStep.gridTime_le_T hT (by have := i.isLt; omega))]
    exact hU.adapted i
  integrable := hU.integrable
  condExp_succ i := by
    rw [h _ (ItoStep.gridTime_le_T hT (by have := i.isLt; omega))]
    exact hU.condExp_succ i

lemma InSN.congr_filtration {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N}
    (hu : InSN P 𝓕 T N W u) : InSN P 𝓖 T N W u where
  X := hu.X.congr_filtration hT h le_rfl
  Y := hu.Y.congr_filtration hT h le_rfl
  Z := hu.Z.congr_filtration hT h (Nat.le_succ N)
  M := hu.M.congr_filtration hT h le_rfl
  M_zero := hu.M_zero
  martingale := hu.martingale.congr_filtration hT h
  orthogonal := IsGridMartingale.congr_filtration hT h hu.orthogonal

end Grid

end Congr

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ}

/-- **A solution of (1.1) is a solution on `[0, T]` in the restricted setting.** If
`(X, Y, Z)` solves (1.1) on `[0, T]` in the Brownian setting `S`, it solves (1.1) on `[0, T]` in
the finite-horizon setting `S.restrict T`, with the same initial value and generator. -/
theorem SolvesMVFBSDE.restrict {S : BrownianSetting P d} {T : ℝ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) :
    SolvesMVFBSDEOn (S.restrict T) ξ₀ gen X Y Z where
  X_mem := hsol.X_mem.congr_filtration fun _ ht => S.restrict_filtration T ht
  Y_mem := hsol.Y_mem.congr_filtration fun _ ht => S.restrict_filtration T ht
  Z_mem := hsol.Z_mem.congr_filtration fun _ ht => S.restrict_filtration T ht
  σ_mem := hsol.σ_mem.congr_filtration fun _ ht => S.restrict_filtration T ht
  b_integrable := hsol.b_integrable
  f_integrable := hsol.f_integrable
  forward t ht := ⟨S.itoIntegral hsol.σ_mem t,
    S.isMatItoIntegralAt_itoIntegral T hsol.σ_mem ht, hsol.forward t ht⟩
  backward t ht := ⟨S.itoIntegral hsol.Z_mem T, S.itoIntegral hsol.Z_mem t,
    S.isMatItoIntegralAt_itoIntegral T hsol.Z_mem ⟨ht.1.trans ht.2, le_rfl⟩,
    S.isMatItoIntegralAt_itoIntegral T hsol.Z_mem ht, hsol.backward t ht⟩

namespace Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- On every Brownian setting `S` in dimension one, read on `[0, 1]` (`S.restrict 1`):
`terminalGenerator S 1` satisfies (H.1), has adapted coefficients and satisfies (H.2) with
`ω̄ = 0`; `(termX S, termY S, termZ)` solves (1.1) on `[0, 1]` with `𝔼|Y_t|² = t`; and for every
`N ≥ 1`, `termTuple S 1 N` solves (2.1) driven by the grid values of the restricted motion and its
triple lies in `𝒮_N^0`. -/
theorem terminal_instance_on (S : BrownianSetting P 1) :
    AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
          ((S.restrict 1).gridW N) (termTuple S 1 N) ∧
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  have h : ∀ t ≤ (1 : ℝ), (S.restrict 1).filtration t = S.filtration t :=
    fun _ ht => S.restrict_filtration 1 ht
  obtain ⟨h1, ha, h2, h3, -, h4, h5⟩ := terminal_instance S
  refine ⟨h1.congr_filtration zero_le_one h, ha.congr_filtration h, h2, h3.restrict, h4,
    fun N hN => ?_⟩
  obtain ⟨⟨hs, hs'⟩, hi, hi0⟩ := h5 N hN
  rw [S.restrict_gridW]
  exact ⟨⟨hs.congr_filtration one_pos h, hs'⟩, hi.congr_filtration one_pos h, hi0⟩

/-- The hypotheses of Proposition 4.1 (Proposition 4.2 of the journal version) with adapted
coefficients on the horizon `[0, T]`, `time_error_adapted_on`, hold together: on a complete space
with a Brownian setting `S` in dimension one, read on `[0, 1]` (`S.restrict 1`), (H.1), adapted
coefficients and (H.2) for `terminalGenerator S 1`, the solution `(termX S, termY S, termZ)` of
(1.1) on `[0, 1]` (`𝔼|Y_t|² = t`), and, for every `N ≥ 1`, the solution `termTuple S 1 N` of
(2.1). -/
theorem time_error_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
          ((S.restrict 1).gridW N) (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, h3, h4, h5⟩ := terminal_instance_on S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, h3, h4, fun N hN => (h5 N hN).1⟩

/-- The hypotheses of the statements of Theorem 4.2 (Theorem 4.3 of the journal version) with
adapted coefficients on the horizon `[0, T]` hold together: on a complete space with a Brownian
setting `S` in dimension one, read on `[0, 1]` (`S.restrict 1`), (H.1), adapted coefficients and
(H.2) for `terminalGenerator S 1`, the solution `(termX S, termY S, termZ)` of (1.1) on `[0, 1]`
(`𝔼|Y_t|² = t`), and, for every `N ≥ 1`, a triple in `𝒮_N^0` (that of the solution
`termTuple S 1 N` of (2.1)). They are the hypotheses of `efficient_T_adapted_on`,
`a_posterior_conts_adapted_on`, `reliable_T_errGrid_adapted_on` and
`a_posterior_conts_errGrid_adapted_on`. -/
theorem efficient_T_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, h3, h4, h5⟩ := terminal_instance_on S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, h3, h4, fun N hN => (h5 N hN).2⟩

/-- The hypotheses of Theorem 4.2 with adapted coefficients, without the bound of `ℰ_π` by `ERR`,
on the horizon `[0, T]`, `a_posterior_conts_adapted_on`, hold together at the instance of
`efficient_T_adapted_on_hypotheses`. -/
theorem a_posterior_conts_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) :=
  efficient_T_adapted_on_hypotheses

/-- The hypotheses of the display (4.reliable_T) of Theorem 4.2, with `ERR_π` and adapted
coefficients, on the horizon `[0, T]`, `reliable_T_errGrid_adapted_on`, hold together at the
instance of `efficient_T_adapted_on_hypotheses`. -/
theorem reliable_T_errGrid_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) :=
  efficient_T_adapted_on_hypotheses

/-- The hypotheses of the last sentence of Theorem 4.2 with adapted coefficients on the horizon
`[0, T]`, `a_posterior_conts_errGrid_adapted_on`, hold together at the instance of
`efficient_T_adapted_on_hypotheses`. -/
theorem a_posterior_conts_errGrid_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) :=
  efficient_T_adapted_on_hypotheses

/-- The hypotheses of Corollary 4.3 (Corollary 4.5 of the journal version) with adapted
coefficients on the horizon `[0, T]`, `deep_bsde_adapted_on`, hold together: on a complete space
with a Brownian setting `S` in dimension one, read on `[0, 1]` (`S.restrict 1`), (H.1), adapted
coefficients and (H.2) for `terminalGenerator S 1`, the trial families `𝒞_N` with the one trial
`y₀ = 0`, `z_i = I` (measurable, of linear growth, nonempty for every `N`), and the solution
`(termX S, termY S, termZ)` of (1.1) on `[0, 1]` (`𝔼|Y_t|² = t`). -/
theorem deep_bsde_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, h3, h4, -⟩ := terminal_instance_on S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, unitTrial_admissible, unitTrial_linearGrowth,
    unitTrial_nonempty, h3, h4⟩

/-- The hypotheses of the Euler claim of Remark 4.3 (Remark 4.6 of the journal version) with
adapted coefficients on the horizon `[0, T]`, `rmk43_euler_adapted_on`, hold together: on a
complete space with a Brownian setting `S` in dimension one, read on `[0, 1]` (`S.restrict 1`),
(H.1), adapted coefficients and (H.2) for `terminalGenerator S 1`, the trial families `𝒞_N` with
the one trial `y₀ = 0`, `z_i = I`, and, for every `N ≥ 1`, the solution `termTuple S 1 N` of
(2.1). -/
theorem rmk43_euler_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
          ((S.restrict 1).gridW N) (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, -, -, h5⟩ := terminal_instance_on S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, unitTrial_admissible, unitTrial_linearGrowth,
    unitTrial_nonempty, fun N hN => (h5 N hN).1⟩

/-- The hypotheses of the loss claim of Remark 4.3 with adapted coefficients on the horizon
`[0, T]`, `rmk43_loss_adapted_on`, are those of Corollary 4.3 with adapted coefficients on
`[0, T]`; they hold together at the instance of `deep_bsde_adapted_on_hypotheses`. -/
theorem rmk43_loss_adapted_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t :=
  deep_bsde_adapted_on_hypotheses

/-- The hypotheses of Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 with
adapted coefficients on the horizon `[0, T]`, `time_error_constant_dependence_adapted_on`, hold
together with `κ = κ₁ = κ₂ = 1` (the spectral norms for `G = I_1`) at the instance of
`time_error_adapted_on_hypotheses`. -/
theorem time_error_constant_dependence_adapted_on_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
            ((S.restrict 1).gridW N) (termTuple S 1 N)) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, time_error_adapted_on_hypotheses⟩

/-- The hypotheses of Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 with adapted
coefficients on the horizon `[0, T]`, `a_posterior_conts_constant_dependence_adapted_on`, hold
together with `κ = κ₁ = κ₂ = 1` (the spectral norms for `G = I_1`) at the instance of
`efficient_T_adapted_on_hypotheses`. -/
theorem a_posterior_conts_constant_dependence_adapted_on_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
            (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z)) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, efficient_T_adapted_on_hypotheses⟩

/-- The hypotheses of Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 with
adapted coefficients on the horizon `[0, T]`, `deep_bsde_constant_dependence_adapted_on`, hold
together with `κ = κ₁ = κ₂ = 1` (the spectral norms for `G = I_1`) at the instance of
`deep_bsde_adapted_on_hypotheses`. -/
theorem deep_bsde_constant_dependence_adapted_on_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
          LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
        (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
        SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, deep_bsde_adapted_on_hypotheses⟩

/-- The hypotheses of the vanishing claim of Remark 4.1 on the horizon `[0, T]`,
`rmkR_vanishing_on`, hold together: on a complete space with a Brownian setting `S` in dimension
one, read on `[0, 1]` (`S.restrict 1`), (H.1) and (H.2) for `terminalGenerator S 1` and the
solution `(termX S, termY S, termZ)` of (1.1) on `[0, 1]` (`𝔼|Y_t|² = t`). -/
theorem rmkR_vanishing_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, -, h2, h3, h4, -⟩ := terminal_instance_on S
  exact ⟨Ω, _, P, _, S, hc, h1, h2, h3, h4⟩

/-- The hypotheses of the rate claim of Remark 4.1 on the horizon `[0, T]`,
`rmkR_rate_decoupling_on`, hold together: on a complete space with a Brownian setting `S` in
dimension one, read on `[0, 1]` (`S.restrict 1`), (H.1) and (H.2) for the linear generator with
`ξ₀ = e₁`, the deterministic solution `X_t = Y_t = e^{-t} e₁`, `Z = 0` of (1.1) on `[0, 1]`, and
its decoupling fields `𝒰(t, x, μ) = x`, `𝒱 = 0`, with the Hölder constant `0` and the Lipschitz
constant `1`. -/
theorem rmkR_rate_decoupling_on_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 decayInit (linearGenerator Ω 1) 1 1 1 1 1 ∧
      TimeRegularity P 1 (linearGenerator Ω 1) (fun _ => 0) ∧
      SolvesMVFBSDEOn (S.restrict 1) decayInit (linearGenerator Ω 1) decay decay
        (fun _ _ => 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, decay t =ᵐ[P] fun ω =>
        (fun (_ : ℝ) (x : Vec 1) (_ : Measure (Vec 1)) => x) t (decay t ω) (law P (decay t))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (fun (_ : Ω) => (0 : Mat 1 1)) =ᵐ[P] fun ω =>
        (fun (_ : ℝ) (_ : Vec 1) (_ : Measure (Vec 1)) => (0 : Mat 1 1)) t (decay t ω)
          (law P (decay t))) ∧
      (∃ K : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : Vec 1,
        ∀ μ ∈ P2 (Vec 1),
        ‖(fun (_ : ℝ) (x : Vec 1) (_ : Measure (Vec 1)) => x) t x μ
            - (fun (_ : ℝ) (x : Vec 1) (_ : Measure (Vec 1)) => x) s x μ‖
          ≤ K * |t - s| ^ (1 / 2 : ℝ) ∧
        ‖(fun (_ : ℝ) (_ : Vec 1) (_ : Measure (Vec 1)) => (0 : Mat 1 1)) t x μ
            - (fun (_ : ℝ) (_ : Vec 1) (_ : Measure (Vec 1)) => (0 : Mat 1 1)) s x μ‖
          ≤ K * |t - s| ^ (1 / 2 : ℝ)) ∧
      (∃ K : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x x' : Vec 1, ∀ μ ∈ P2 (Vec 1),
        ∀ μ' ∈ P2 (Vec 1),
        ‖(fun (_ : ℝ) (x : Vec 1) (_ : Measure (Vec 1)) => x) t x μ
            - (fun (_ : ℝ) (x : Vec 1) (_ : Measure (Vec 1)) => x) t x' μ'‖
          ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal) ∧
        ‖(fun (_ : ℝ) (_ : Vec 1) (_ : Measure (Vec 1)) => (0 : Mat 1 1)) t x μ
            - (fun (_ : ℝ) (_ : Vec 1) (_ : Measure (Vec 1)) => (0 : Mat 1 1)) t x' μ'‖
          ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) := by
  obtain ⟨Ω, _, P, _, S, hc, h1, h2, h3, h4⟩ := rmkR_rate_decoupling_hypotheses
  exact ⟨Ω, _, P, _, S, hc,
    h1.congr_filtration zero_le_one fun _ ht => S.restrict_filtration 1 ht, h2, h3.restrict, h4⟩

end Acceptance

end MVFBSDE
