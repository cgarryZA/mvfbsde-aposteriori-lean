/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.PathRateDetCalculus
import MVFBSDEContinuous.Acceptance.PathRateCited
import MVFBSDEContinuous.Acceptance.Section5Converse
import MVFBSDEContinuous.Bridges.EnergyBridge
import MVFBSDEContinuous.Examples5.LQPole
import MVFBSDEContinuous.Examples5.LQGeneralTest

/-!
# Itô integrals of deterministic integrands in dimension one

For deterministic integrands `t ↦ h(t) I_1` on `[0, 1]`, continuous on `[0, 1]`, in a Brownian
setting of dimension one:

* `pd_integral_itoIntegral_mul`: `𝔼[(∫_0^r h dW)(∫_0^u k dW)] = ∫_0^r h k` for `r ≤ u ≤ 1`;
* `pdVersion`, `inM2_pdVersion`: a right-continuous adapted version `X` of `t ↦ ∫_0^t h dW`, in
  `ℳ²(0, 1)`;
* `pd_itoIntegral_eq`: when `k(v) = (2 - v) h(v)` on `[0, 1]`,
  `∫_0^1 k dW = X_1 + ∫_0^1 X_r dr` almost surely. The proof computes
  `𝔼|∫_0^1 k dW - X_1 - ∫_0^1 X_r dr|²` from the covariances of the Itô integrals and Fubini's
  theorem, and finds `0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The deterministic integrand `t ↦ h(t) I_1`. -/
def pdDet (h : ℝ → ℝ) : ℝ → Ω → Mat 1 1 := fun t _ => h t • Mat.identity 1

omit [MeasurableSpace Ω] in
lemma pdDet_apply (h : ℝ → ℝ) (t : ℝ) (ω : Ω) : pdDet h t ω (0, 0) = h t := by
  simp [pdDet, Mat.identity]

omit [MeasurableSpace Ω] in
lemma extendByZero_pdDet_apply (h : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ω : Ω)
    (j : Fin 1) : extendByZero 1 (pdDet h) s ω (0, j) = h s := by
  rw [Subsingleton.elim j 0]
  simp [extendByZero, Set.indicator_of_mem hs, pdDet, Mat.identity]

variable (S : BrownianSetting P 1)

/-- A deterministic integrand, measurable and continuous on `[0, 1]`, is an Itô integrand on
`[0, 1]`. -/
lemma isItoIntegrand_pdDet {h : ℝ → ℝ} (hm : Measurable h) (hc : ContinuousOn h (Icc 0 1)) :
    IsItoIntegrand P S.filtration 1 (pdDet (Ω := Ω) h) where
  measurable := by
    rw [extendByZero_eq_indicator]
    exact ((hm.comp measurable_snd).smul_const _).indicator (measurableSet_snd_Icc 1)
  progressive t _ := by
    have hm' : Measurable ((Set.Icc 0 t).indicator fun s => h s • Mat.identity 1) :=
      (hm.smul_const _).indicator measurableSet_Icc
    exact (hm'.comp (@measurable_snd _ _ (S.filtration t) _)).stronglyMeasurable
  sq_integrable := by
    simp only [pdDet, lintegral_const, measure_univ, mul_one]
    have h2 : ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖h s ^ 2‖ₑ < ∞ := (hc.pow 2).integrableOn_Icc.2
    simp only [enorm_pow] at h2
    simpa only [rc_enorm_smul_identity] using h2

variable {S}

lemma itoIntegral_pdDet_apply {h : ℝ → ℝ} (hh : IsItoIntegrand P S.filtration 1 (pdDet h))
    (t : ℝ) (ω : Ω) :
    S.itoIntegral hh t ω 0 = stochasticIntegralBrownian (S.motion.W 0) S.filtration
      (S.isBrownianFiltration 0) (fun ω s => extendByZero 1 (pdDet h) s ω (0, 0))
      (hh.measurable_entry 0 0) (hh.progressive_entry 0 0) (hh.lintegral_entry_lt_top 0 0) t ω := by
  rw [S.itoIntegral_apply, Fin.sum_univ_one]

/-- **Covariance of two deterministic Itô integrals.** For `0 ≤ r ≤ u ≤ 1`,
`𝔼[(∫_0^r h dW)(∫_0^u k dW)] = ∫_0^r h k`. -/
theorem pd_integral_itoIntegral_mul {h k : ℝ → ℝ}
    (hh : IsItoIntegrand P S.filtration 1 (pdDet h))
    (hk : IsItoIntegrand P S.filtration 1 (pdDet k)) {r u : ℝ} (hr : 0 ≤ r) (hru : r ≤ u)
    (hu : u ≤ 1) :
    ∫ ω, S.itoIntegral hh r ω 0 * S.itoIntegral hk u ω 0 ∂P = ∫ v in (0 : ℝ)..r, h v * k v := by
  set I : ℝ → Ω → ℝ := fun t ω => S.itoIntegral hh t ω 0 with hI
  set J : ℝ → Ω → ℝ := fun t ω => S.itoIntegral hk t ω 0 with hJ
  have hIm : ∀ t, MemLp (I t) 2 P := fun t => ItoStep.memLp_itoIntegral_apply S hh 0 t
  have hJm : ∀ t, MemLp (J t) 2 P := fun t => ItoStep.memLp_itoIntegral_apply S hk 0 t
  have hsplit : (fun ω => I r ω * J u ω)
      = fun ω => I r ω * J r ω + I r ω * (J u ω - J r ω) := by
    funext ω; ring
  have horth : ∫ ω, I r ω * (J u ω - J r ω) ∂P = 0 := by
    have hzm : AEStronglyMeasurable[S.filtration r] (I r) P := by
      have := stochasticIntegralBrownian_stronglyAdapted (S.motion.W 0) S.filtration
        (S.isBrownianFiltration 0) _ (hh.measurable_entry 0 0) (hh.progressive_entry 0 0)
        (hh.lintegral_entry_lt_top 0 0) r
      have e : I r = fun ω => stochasticIntegralBrownian (S.motion.W 0) S.filtration
          (S.isBrownianFiltration 0) (fun ω s => extendByZero 1 (pdDet h) s ω (0, 0))
          (hh.measurable_entry 0 0) (hh.progressive_entry 0 0) (hh.lintegral_entry_lt_top 0 0)
          r ω := funext fun ω => itoIntegral_pdDet_apply hh r ω
      rw [e]
      exact this.aestronglyMeasurable
    have e : ∀ ω, J u ω - J r ω = stochasticIntegralBrownian (S.motion.W 0) S.filtration
        (S.isBrownianFiltration 0) (fun ω s => extendByZero 1 (pdDet k) s ω (0, 0))
        (hk.measurable_entry 0 0) (hk.progressive_entry 0 0) (hk.lintegral_entry_lt_top 0 0) u ω
      - stochasticIntegralBrownian (S.motion.W 0) S.filtration
        (S.isBrownianFiltration 0) (fun ω s => extendByZero 1 (pdDet k) s ω (0, 0))
        (hk.measurable_entry 0 0) (hk.progressive_entry 0 0) (hk.lintegral_entry_lt_top 0 0) r ω :=
      fun ω => by simp only [hJ, itoIntegral_pdDet_apply]
    simp only [e]
    exact integral_mul_increment_eq_zero (S.motion.W 0) (S.isBrownianFiltration 0) _
      (hk.measurable_entry 0 0) (hk.progressive_entry 0 0) (hk.lintegral_entry_lt_top 0 0)
      (hIm r) hzm hru
  have hsame : ∫ ω, I r ω * J r ω ∂P = ∫ v in (0 : ℝ)..r, h v * k v := by
    rw [hI, hJ, S.integral_itoIntegral_mul hh hk 0 0 hr]
    have hin : ∀ ω : Ω, ∫ s in Icc (0 : ℝ) r, ∑ j : Fin 1, extendByZero 1 (pdDet h) s ω (0, j)
        * extendByZero 1 (pdDet k) s ω (0, j) = ∫ s in Icc (0 : ℝ) r, h s * k s := fun ω =>
      setIntegral_congr_fun measurableSet_Icc fun s hs => by
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hru.trans hu)⟩
        rw [Fin.sum_univ_one, extendByZero_pdDet_apply h hs1, extendByZero_pdDet_apply k hs1]
    simp only [hin, integral_const, probReal_univ, one_smul]
    rw [intervalIntegral.integral_of_le hr, integral_Icc_eq_integral_Ioc]
  have h1 : Integrable (fun ω => I r ω * J r ω) P := (hIm r).integrable_mul (hJm r)
  have h2 : Integrable (fun ω => I r ω * (J u ω - J r ω)) P :=
    (hIm r).integrable_mul ((hJm u).sub (hJm r))
  change ∫ ω, I r ω * J u ω ∂P = _
  rw [hsplit, integral_add h1 h2, horth, add_zero, hsame]

variable (S) in
/-- A right-continuous adapted version on `[0, 1]` of `t ↦ ∫_0^t H dW`. -/
def pdVersion {H : ℝ → Ω → Mat 1 1} (hH : IsItoIntegrand P S.filtration 1 H) : ℝ → Ω → Vec 1 :=
  (S.exists_rightCont_itoIntegral hH).choose

lemma pdVersion_spec {H : ℝ → Ω → Mat 1 1} (hH : IsItoIntegrand P S.filtration 1 H) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, StronglyMeasurable[S.filtration t] (pdVersion S hH t)) ∧
      (∀ ω, ∀ t, 0 ≤ t →
        Tendsto (fun s => pdVersion S hH s ω) (𝓝[>] t) (𝓝 (pdVersion S hH t ω))) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, pdVersion S hH t =ᵐ[P] S.itoIntegral hH t :=
  (S.exists_rightCont_itoIntegral hH).choose_spec

/-- The version lies in `ℳ²(0, 1)`. -/
lemma inM2_pdVersion {H : ℝ → Ω → Mat 1 1} (hH : IsItoIntegrand P S.filtration 1 H) :
    InM2 P S.filtration 1 (pdVersion S hH) := by
  obtain ⟨had, hrc, hae⟩ := pdVersion_spec hH
  have hp : ProgressiveOn S.filtration 1 (pdVersion S hH) :=
    progressiveOn_of_rightContinuous had fun ω t ht => hrc ω t ht.1
  have hm := hp.measurable_extendByZero zero_le_one
  refine ⟨had, hm, ?_⟩
  set K := ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖H s ω‖ₑ ^ 2 ∂volume ∂P with hK
  have hKlt : K < ∞ := hH.sq_integrable
  have hmom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫⁻ ω, ‖pdVersion S hH t ω‖ₑ ^ 2 ∂P ≤ K := by
    intro t ht
    have h1 := PathReg.meanSq_itoIntegral_sub_le S hH le_rfl ht.1 ht.2
    have heq : (fun ω => ‖pdVersion S hH t ω‖ₑ ^ 2) =ᵐ[P] fun ω =>
        ‖S.itoIntegral hH t ω - S.itoIntegral hH 0 ω‖ₑ ^ 2 := by
      filter_upwards [hae t ht, ItoStep.itoIntegral_zero_ae S hH] with ω h1 h2
      rw [h1, h2, Pi.zero_apply, sub_zero]
    rw [lintegral_congr_ae heq]
    refine h1.trans ?_
    simp only [Nat.cast_one, one_mul]
    exact lintegral_mono fun ω => lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht.2)
  have hswap : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖pdVersion S hH s ω‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) 1,
          ‖extendByZero 1 (pdVersion S hH) s ω‖ₑ ^ 2 ∂volume ∂P := by
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [extendByZero, Set.indicator_of_mem hs]
  rw [hswap, lintegral_lintegral_swap ((hm.enorm.pow_const 2).aemeasurable)]
  calc ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ ω, ‖extendByZero 1 (pdVersion S hH) s ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, K := by
        refine setLIntegral_mono measurable_const fun s hs => ?_
        simp only [extendByZero, Set.indicator_of_mem hs]
        exact hmom s hs
    _ < ∞ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top hKlt ENNReal.ofReal_lt_top

/-! ### Fubini's theorem against a square-integrable random variable -/

/-- Almost every path of a process of `ℳ²(0, 1)` is integrable on `[0, 1]`. -/
lemma pd_ae_integrableOn {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {k : ℕ} {X : ℝ → Ω → Vec k}
    (hX : InM2 P 𝓕 1 X) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s => X s ω) (Icc (0 : ℝ) 1) :=
  ((hX.memLp_prod).integrable one_le_two).prod_right_ae

/-- `𝔼[U ∫_0^1 X_r dr] = ∫_0^1 𝔼[U X_r] dr` for `U ∈ L²` and a coordinate of `X ∈ ℳ²(0, 1)`. -/
lemma pd_integral_mul_setIntegral {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {X : ℝ → Ω → Vec 1}
    (hX : InM2 P 𝓕 1 X) {U : Ω → ℝ} (hU : MemLp U 2 P) :
    ∫ ω, U ω * (∫ r in Icc (0 : ℝ) 1, X r ω 0) ∂P
      = ∫ r in Icc (0 : ℝ) 1, (∫ ω, U ω * X r ω 0 ∂P) := by
  have hint : Integrable (fun p : Ω × ℝ => U p.1 * X p.2 p.1 0)
      (P.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (LevyStochCalc.Ito.FiniteHorizon.memLp_comp_fst hU 1).integrable_mul
      (hX.memLp_apply_restrict 0 le_rfl)
  calc ∫ ω, U ω * (∫ r in Icc (0 : ℝ) 1, X r ω 0) ∂P
      = ∫ ω, (∫ r in Icc (0 : ℝ) 1, U ω * X r ω 0) ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω => (integral_const_mul _ _).symm)
    _ = _ := integral_integral_swap hint

omit [IsProbabilityMeasure P] in
/-- The time integral of a coordinate of `X ∈ ℳ²(0, 1)` is square integrable. -/
lemma pd_memLp_setIntegral {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {X : ℝ → Ω → Vec 1}
    [IsFiniteMeasure P] (hX : InM2 P 𝓕 1 X) :
    MemLp (fun ω => ∫ r in Icc (0 : ℝ) 1, X r ω 0) 2 P := by
  set f : ℝ → Ω → ℝ := fun r ω => extendByZero 1 X r ω 0 with hf
  have hfm : StronglyMeasurable fun p : Ω × ℝ => f p.2 p.1 :=
    ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.measurable.comp
      hX.measurable).stronglyMeasurable
  have hf2 : MemLp (fun p : Ω × ℝ => f p.2 p.1) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    refine (hX.memLp_apply_restrict 0 le_rfl).ae_eq ?_
    filter_upwards [ae_snd_mem_Icc (P := P) 1] with p hp
    simp [hf, extendByZero, Set.indicator_of_mem hp]
  refine (LevyStochCalc.Ito.FiniteHorizon.memLp_setIntegral hfm hf2 zero_le_one).ae_eq
    (Eventually.of_forall fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => ?_)
  simp [hf, extendByZero, Set.indicator_of_mem hr]

/-! ### The identity `∫_0^1 k dW = X_1 + ∫_0^1 X_r dr` -/

omit [IsProbabilityMeasure P] in
lemma pd_integral_sub_sub_mul {a b c V : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hc : MemLp c 2 P) (hV : MemLp V 2 P) :
    ∫ ω, (a ω - b ω - c ω) * V ω ∂P
      = ∫ ω, a ω * V ω ∂P - ∫ ω, b ω * V ω ∂P - ∫ ω, c ω * V ω ∂P := by
  have h1 : Integrable (fun ω => a ω * V ω) P := ha.integrable_mul hV
  have h2 : Integrable (fun ω => b ω * V ω) P := hb.integrable_mul hV
  have h3 : Integrable (fun ω => c ω * V ω) P := hc.integrable_mul hV
  have h12 : Integrable (fun ω => a ω * V ω - b ω * V ω) P := h1.sub h2
  simp only [sub_mul]
  rw [integral_sub h12 h3, integral_sub h1 h2]

/-- **A time integral of a deterministic Itô integral.** Let `X` be the version of
`t ↦ ∫_0^t h dW` and `k(v) = (2 - v) h(v)` on `[0, 1]`, with `h` and `k` measurable and
continuous on `[0, 1]`. Then `∫_0^1 k dW = X_1 + ∫_0^1 X_r dr` almost surely. -/
theorem pd_itoIntegral_eq {h k : ℝ → ℝ} (hh : IsItoIntegrand P S.filtration 1 (pdDet h))
    (hk : IsItoIntegrand P S.filtration 1 (pdDet k)) (hhc : ContinuousOn h (Icc 0 1))
    (hkc : ContinuousOn k (Icc 0 1)) (hkh : ∀ v ∈ Icc (0 : ℝ) 1, k v = (2 - v) * h v) :
    S.itoIntegral hk 1 =ᵐ[P] fun ω =>
      pdVersion S hh 1 ω + ∫ r in Icc (0 : ℝ) 1, pdVersion S hh r ω := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set X := pdVersion S hh with hXdef
  have hXm : InM2 P S.filtration 1 X := inM2_pdVersion hh
  have hXae := (pdVersion_spec hh).2.2
  set x : ℝ → Ω → ℝ := fun r ω => X r ω 0 with hx
  set a : Ω → ℝ := fun ω => S.itoIntegral hk 1 ω 0 with ha
  set A : Ω → ℝ := fun ω => ∫ r in Icc (0 : ℝ) 1, x r ω with hA
  have hxI : ∀ r ∈ Icc (0 : ℝ) 1, x r =ᵐ[P] fun ω => S.itoIntegral hh r ω 0 := fun r hr => by
    filter_upwards [hXae r hr] with ω hω
    exact congrArg (fun v : Vec 1 => v 0) hω
  have ham : MemLp a 2 P := ItoStep.memLp_itoIntegral_apply S hk 0 1
  have hxm : ∀ r ∈ Icc (0 : ℝ) 1, MemLp (x r) 2 P := fun r hr =>
    (ItoStep.memLp_itoIntegral_apply S hh 0 r).ae_eq (hxI r hr).symm
  have hAm : MemLp A 2 P := pd_memLp_setIntegral hXm
  -- the covariances
  have cov_xa : ∀ r ∈ Icc (0 : ℝ) 1, ∫ ω, a ω * x r ω ∂P = ∫ v in (0 : ℝ)..r, h v * k v :=
    fun r hr => by
      rw [← pd_integral_itoIntegral_mul hh hk hr.1 hr.2 le_rfl]
      refine integral_congr_ae ?_
      filter_upwards [hxI r hr] with ω hω
      rw [hω, mul_comm]
  have cov_xx : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ ω, x u ω * x r ω ∂P = ∫ v in (0 : ℝ)..(min r u), h v * h v := fun r hr u hu => by
    have e : ∫ ω, x u ω * x r ω ∂P
        = ∫ ω, S.itoIntegral hh u ω 0 * S.itoIntegral hh r ω 0 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hxI r hr, hxI u hu] with ω h1 h2
      rw [h1, h2]
    rw [e]
    rcases le_total r u with hru | hur
    · rw [min_eq_left hru, ← pd_integral_itoIntegral_mul hh hh hr.1 hru hu.2]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    · rw [min_eq_right hur]
      exact pd_integral_itoIntegral_mul hh hh hu.1 hur hr.2
  have cov_aa : ∫ ω, a ω * a ω ∂P = ∫ v in (0 : ℝ)..1, k v * k v :=
    pd_integral_itoIntegral_mul hk hk zero_le_one le_rfl le_rfl
  have hfub : ∀ U : Ω → ℝ, MemLp U 2 P →
      ∫ ω, A ω * U ω ∂P = ∫ r in (0 : ℝ)..1, (∫ ω, U ω * x r ω ∂P) := fun U hU => by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← pd_integral_mul_setIntegral hXm hU]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hcont : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      ∀ u ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun v => f v * g v) volume 0 u :=
    fun hf hg u hu => pd_intervalIntegrable (hf.mul hg) ⟨le_rfl, zero_le_one⟩ hu
  set D : Ω → ℝ := fun ω => a ω - x 1 ω - A ω with hD
  have hDm : MemLp D 2 P := (ham.sub (hxm 1 h01)).sub hAm
  -- `D` is orthogonal to every `x_u`
  have hDx : ∀ u ∈ Icc (0 : ℝ) 1, ∫ ω, D ω * x u ω ∂P = 0 := fun u hu => by
    rw [hD, pd_integral_sub_sub_mul ham (hxm 1 h01) hAm (hxm u hu), cov_xa u hu,
      cov_xx u hu 1 h01, min_eq_left hu.2, hfub _ (hxm u hu)]
    have e : ∫ r in (0 : ℝ)..1, (∫ ω, x u ω * x r ω ∂P)
        = ∫ r in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(min r u), h v * h v := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le zero_le_one] at hr
      rw [cov_xx r hr u hu, min_comm]
    have i1 : IntervalIntegrable (fun v => h v * k v - h v * h v) volume 0 u :=
      (hcont hhc hkc u hu).sub (hcont hhc hhc u hu)
    have i2 : IntervalIntegrable (fun v => (1 - v) * (h v * h v)) volume 0 u :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        ((hhc.mul hhc).mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hu))).intervalIntegrable
    rw [e, pd_integral_primitive_min (q := fun v => h v * h v) (hhc.mul hhc) hu,
      ← intervalIntegral.integral_sub (hcont hhc hkc u hu) (hcont hhc hhc u hu),
      ← intervalIntegral.integral_sub i1 i2]
    refine (intervalIntegral.integral_congr fun v hv => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hu.1] at hv
    simp only [hkh v ⟨hv.1, hv.2.trans hu.2⟩]
    ring
  -- `D` is orthogonal to `a`
  have hDa : ∫ ω, D ω * a ω ∂P = 0 := by
    rw [hD, pd_integral_sub_sub_mul ham (hxm 1 h01) hAm ham, cov_aa, hfub _ ham]
    have e1 : ∫ ω, x 1 ω * a ω ∂P = ∫ v in (0 : ℝ)..1, h v * k v := by
      rw [← cov_xa 1 h01]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    have e2 : ∫ r in (0 : ℝ)..1, (∫ ω, a ω * x r ω ∂P)
        = ∫ r in (0 : ℝ)..1, ∫ v in (0 : ℝ)..r, h v * k v :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le zero_le_one] at hr
        exact cov_xa r hr
    have i1 : IntervalIntegrable (fun v => k v * k v - h v * k v) volume 0 1 :=
      (hcont hkc hkc 1 h01).sub (hcont hhc hkc 1 h01)
    have i2 : IntervalIntegrable (fun v => (1 - v) * (h v * k v)) volume 0 1 :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        ((hhc.mul hkc).mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ h01))).intervalIntegrable
    rw [e1, e2, pd_integral_primitive (q := fun v => h v * k v) (hhc.mul hkc) h01,
      ← intervalIntegral.integral_sub (hcont hkc hkc 1 h01) (hcont hhc hkc 1 h01),
      ← intervalIntegral.integral_sub i1 i2]
    refine (intervalIntegral.integral_congr fun v hv => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hv
    simp only [hkh v hv]
    ring
  -- `D` is orthogonal to `A`
  have hDA : ∫ ω, D ω * A ω ∂P = 0 := by
    rw [show (fun ω => D ω * A ω) = fun ω => A ω * D ω from funext fun ω => mul_comm _ _,
      hfub _ hDm]
    refine (intervalIntegral.integral_congr fun r hr => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hr
    exact hDx r hr
  have hDD : ∫ ω, D ω * D ω ∂P = 0 := by
    have e : (fun ω => D ω * D ω) = fun ω => (a ω - x 1 ω - A ω) * D ω := by
      funext ω; rw [hD, mul_comm]
    rw [e, pd_integral_sub_sub_mul ham (hxm 1 h01) hAm hDm]
    have e1 : ∫ ω, a ω * D ω ∂P = 0 := by
      rw [← hDa]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    have e2 : ∫ ω, x 1 ω * D ω ∂P = 0 := by
      rw [← hDx 1 h01]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    have e3 : ∫ ω, A ω * D ω ∂P = 0 := by
      rw [← hDA]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    rw [e1, e2, e3]
    ring
  have hD0 : D =ᵐ[P] 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (D ω))
      (hDm.integrable_mul hDm)).1 hDD
    filter_upwards [this] with ω hω
    exact mul_self_eq_zero.1 hω
  filter_upwards [hD0, pd_ae_integrableOn hXm] with ω hω hint
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  have hcoord : (∫ r in Icc (0 : ℝ) 1, X r ω) 0 = ∫ r in Icc (0 : ℝ) 1, X r ω 0 := by
    have := (EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).integral_comp_comm hint
    simpa using this.symm
  simp only [hD, Pi.zero_apply] at hω
  rw [PiLp.add_apply, hcoord]
  simp only [ha, hx, hA] at hω
  linarith

end MVFBSDE.Acceptance
