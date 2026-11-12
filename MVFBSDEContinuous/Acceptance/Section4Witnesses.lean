/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples.BrownianTerminal
import MVFBSDEContinuous.Examples.LinearDecay

/-!
# Witnesses for the statements of Section 4

A theorem named `<name>_hypotheses` is a witness: it shows that the hypotheses of
`PaperSpec.<name>` hold together at one instance, so that the proposition is not vacuous.

The instance is on a complete probability space (the completion of a space carrying a Brownian
motion, `completedSetting`, with `𝓕₀` trivial), in dimension `n = m = d = 1`, with `T = 1`:

* the generator `terminalGenerator S 1` (`b = -y`, `σ = I - z`, `f = 0`, `g = W_1`), with (H.1)
  for `G = I_1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1`, adapted coefficients, (H.2) with `ω̄ = 0`,
  and `ξ₀ = 0`;
* the solution `X_t = -∫_0^t W_s ds`, `Y = W`, `Z = I` of (1.1): `Y_t` is a version of `W_t`, with
  `𝔼|Y_t|² = t`, and `Z = I`, so neither is zero;
* for every `N ≥ 1` (so for every threshold `N₀` a statement may choose), the solution
  `termTuple` of (2.1) driven by the values of `W` on `π_N`, its triple in `𝒮_N^0`, and the trial
  family `𝒞_N` holding the one trial `y₀ = 0`, `z_i = I` (measurable, of linear growth).

The rate claim of Remark 4.1 asks decoupling fields, which this solution has not (`Y_t = W_t` is
not a function of `X_t`); its witness is the linear generator with `ξ₀ = e₁` and the deterministic
solution `X_t = Y_t = e^{-t} e₁`, `Z = 0`, with `𝒰(t, x, μ) = x`, `𝒱 = 0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- The values `y₀ = 0` of the trial family of the witnesses. -/
def unitTrialY : ℕ → Set (Vec 1 → Vec 1) := fun _ => {fun _ => 0}

/-- The values `z_i = I` of the trial family of the witnesses. -/
def unitTrialZ : ∀ N : ℕ, Fin N → Set (Vec 1 → Mat 1 1) := fun _ _ => {fun _ => Mat.identity 1}

lemma unitTrial_admissible :
    ∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible := by
  rintro N c ⟨hy, hz⟩
  refine ⟨?_, fun i => ?_⟩
  · rw [show c.y₀ = fun _ => 0 from hy]; exact measurable_const
  · rw [show c.z i = fun _ => Mat.identity 1 from hz i]; exact measurable_const

lemma unitTrial_linearGrowth :
    ∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
      LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i) := by
  rintro N c ⟨hy, hz⟩
  refine ⟨⟨0, fun x => ?_⟩, fun i => ⟨‖Mat.identity 1‖, fun x => ?_⟩⟩
  · rw [show c.y₀ = fun _ => 0 from hy]; simp
  · rw [show c.z i = fun _ => Mat.identity 1 from hz i]
    have := norm_nonneg x
    nlinarith [norm_nonneg (Mat.identity 1)]

lemma unitTrial_nonempty : ∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty :=
  fun _ => ⟨⟨fun _ => 0, fun _ _ => Mat.identity 1⟩, rfl, fun _ => rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- On every Brownian setting in dimension one, with `T = 1`: `terminalGenerator S 1` satisfies
(H.1), has adapted coefficients and satisfies (H.2) with `ω̄ = 0`; `(termX S, termY S, termZ)`
solves (1.1) with `Y_t` a version of `W_t` and `𝔼|Y_t|² = t`; and for every `N ≥ 1`,
`termTuple S 1 N` solves (2.1) and its triple lies in `𝒮_N^0`. -/
theorem terminal_instance (S : BrownianSetting P 1) :
    AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t, termY S t =ᵐ[P] S.W t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (termTuple S 1 N) ∧
        InSN0 P S.filtration 1 N (S.gridW 1 N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) :=
  ⟨terminalGenerator_assumptionH1 S 1, terminalGenerator_isAdapted S 1,
    terminalGenerator_timeRegularity S 1, terminalSolution_solves S 1, termY_ae_eq S,
    fun _ ht => lintegral_termY_sq S ht.1, fun _ hN =>
      ⟨termTuple_isSolution S zero_le_one hN,
        ⟨(termTuple_isSolution S zero_le_one hN).1, fun _ => ae_of_all _ fun _ => rfl⟩⟩⟩

/-- The setting of the witnesses: a complete probability space with a Brownian setting in
dimension one and trivial `𝓕₀`. -/
theorem exists_complete_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : BrownianSetting P 1), P.IsComplete := by
  obtain ⟨Ω₀, _, P₀, _, -, ⟨W⟩⟩ := MultidimBrownianMotion.exists_standardBorel.{0} 1
  exact ⟨NullMeasurableSpace Ω₀ P₀, inferInstance, P₀.completion, inferInstance,
    completedSetting W, Measure.completion.isComplete P₀⟩

/-- The hypotheses of Proposition 4.1 (Proposition 4.2 of the journal version), `time_error`,
hold together: on a complete space with a Brownian setting `S` in dimension one and `T = 1`,
(H.1) and (H.2) for `terminalGenerator S 1`, the solution `(termX S, termY S, termZ)` of (1.1)
(`𝔼|Y_t|² = t`), and, for every `N ≥ 1`, the solution `termTuple S 1 N` of (2.1). -/
theorem time_error_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, -, h2, h3, -, h4, h5⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, h2, h3, h4, fun N hN => (h5 N hN).1⟩

/-- The hypotheses of Proposition 4.1 with adapted coefficients, `time_error_adapted`, hold
together at the instance of `time_error_hypotheses`, whose coefficients are adapted. -/
theorem time_error_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, h3, -, h4, h5⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, h3, h4, fun N hN => (h5 N hN).1⟩

/-- The hypotheses of the statements of Theorem 4.2 (Theorem 4.3 of the journal version) as
printed hold together: on a complete space with a Brownian setting `S` in dimension one and
`T = 1`, (H.1) and (H.2) for `terminalGenerator S 1`, the solution `(termX S, termY S, termZ)`
of (1.1) (`𝔼|Y_t|² = t`), and, for every `N ≥ 1`, a triple in `𝒮_N^0` (that of the solution
`termTuple S 1 N` of (2.1)). They are the hypotheses of `a_posterior_conts`, `efficient_T`,
`reliable_T` and `a_posterior_conts_errGrid`. -/
theorem efficient_T_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P S.filtration 1 N (S.gridW 1 N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, -, h2, h3, -, h4, h5⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, h2, h3, h4, fun N hN => (h5 N hN).2⟩

/-- The hypotheses of the statements of Theorem 4.2 (Theorem 4.3 of the journal version) with
adapted coefficients hold together at the instance of `efficient_T_hypotheses`, whose
coefficients are adapted. They are the hypotheses of `a_posterior_conts_adapted`,
`efficient_T_adapted`, `reliable_T_errGrid_adapted` and `a_posterior_conts_errGrid_adapted`. -/
theorem efficient_T_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P S.filtration 1 N (S.gridW 1 N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, h3, -, h4, h5⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, h3, h4, fun N hN => (h5 N hN).2⟩

/-- The hypotheses of Corollary 4.3 (Corollary 4.5 of the journal version), `deep_bsde`, hold
together: on a complete space with a Brownian setting `S` in dimension one and `T = 1`, (H.1)
and (H.2) for `terminalGenerator S 1`, the trial families `𝒞_N` with the one trial `y₀ = 0`,
`z_i = I` (measurable, of linear growth, nonempty for every `N`), and the solution
`(termX S, termY S, termZ)` of (1.1) (`𝔼|Y_t|² = t`). -/
theorem deep_bsde_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, -, h2, h3, -, h4, -⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, h2, unitTrial_admissible, unitTrial_linearGrowth,
    unitTrial_nonempty, h3, h4⟩

/-- The hypotheses of Corollary 4.3 with adapted coefficients, `deep_bsde_adapted`, hold
together at the instance of `deep_bsde_hypotheses`, whose coefficients are adapted. -/
theorem deep_bsde_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, h3, -, h4, -⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, unitTrial_admissible, unitTrial_linearGrowth,
    unitTrial_nonempty, h3, h4⟩

/-- The hypotheses of the vanishing claim of Remark 4.1, `rmkR_vanishing`, hold together: on a
complete space with a Brownian setting `S` in dimension one and `T = 1`, (H.1) and (H.2) for
`terminalGenerator S 1` and the solution `(termX S, termY S, termZ)` of (1.1) (`𝔼|Y_t|² = t`). -/
theorem rmkR_vanishing_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, -, h2, h3, -, h4, -⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, h2, h3, h4⟩

/-- The hypotheses of the rate claim of Remark 4.1, `rmkR_rate_decoupling`, hold together: on a
complete space with a Brownian setting `S` in dimension one and `T = 1`, (H.1) and (H.2) for
the linear generator with `ξ₀ = e₁`, the deterministic solution `X_t = Y_t = e^{-t} e₁`, `Z = 0`
of (1.1), and its decoupling fields `𝒰(t, x, μ) = x`, `𝒱 = 0`, with the Hölder constant `0` and
the Lipschitz constant `1`. -/
theorem rmkR_rate_decoupling_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 decayInit (linearGenerator Ω 1) 1 1 1 1 1 ∧
      TimeRegularity P 1 (linearGenerator Ω 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 decayInit (linearGenerator Ω 1) decay decay (fun _ _ => 0) ∧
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
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨Ω, _, P, _, S, hc,
    linearGenerator_assumptionH1 P S.filtration 1 (memL2At_const _),
    timeRegularity_of_const 1 _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl), decaySolution_solves S 1, (decay_decoupling (P := P) 1).1,
    (decay_decoupling (P := P) 1).2, ⟨0, fun _ _ _ _ _ _ _ => by simp⟩,
    ⟨1, fun _ _ x x' μ _ μ' _ => ⟨?_, ?_⟩⟩⟩
  · have : 0 ≤ (wasserstein2 μ μ').toReal := ENNReal.toReal_nonneg
    simp only [one_mul]
    linarith
  · have : 0 ≤ (wasserstein2 μ μ').toReal := ENNReal.toReal_nonneg
    simp only [sub_self, norm_zero, one_mul]
    positivity

/-- The hypotheses of the Euler claim of Remark 4.3 (Remark 4.6 of the journal version),
`rmk43_euler`, hold together: on a complete space with a Brownian setting `S` in dimension one
and `T = 1`, (H.1) and (H.2) for `terminalGenerator S 1`, the trial families `𝒞_N` with the one
trial `y₀ = 0`, `z_i = I` (measurable, of linear growth, nonempty for every `N`), and, for every
`N ≥ 1`, the solution `termTuple S 1 N` of (2.1). -/
theorem rmk43_euler_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, -, h2, -, -, -, h5⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, h2, unitTrial_admissible, unitTrial_linearGrowth,
    unitTrial_nonempty, fun N hN => (h5 N hN).1⟩

/-- The hypotheses of the Euler claim of Remark 4.3 with adapted coefficients,
`rmk43_euler_adapted`, hold together at the instance of `rmk43_euler_hypotheses`, whose
coefficients are adapted. -/
theorem rmk43_euler_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, ha, h2, -, -, -, h5⟩ := terminal_instance S
  exact ⟨Ω, _, P, _, S, hc, h1, ha, h2, unitTrial_admissible, unitTrial_linearGrowth,
    unitTrial_nonempty, fun N hN => (h5 N hN).1⟩

/-- The hypotheses of the loss claim of Remark 4.3 (Remark 4.6 of the journal version),
`rmk43_loss`, are those of Corollary 4.3; they hold together at the instance of
`deep_bsde_hypotheses`. -/
theorem rmk43_loss_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t :=
  deep_bsde_hypotheses

/-- The hypotheses of the loss claim of Remark 4.3 with adapted coefficients,
`rmk43_loss_adapted`, are those of Corollary 4.3 with adapted coefficients; they hold together at
the instance of `deep_bsde_adapted_hypotheses`. -/
theorem rmk43_loss_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t :=
  deep_bsde_adapted_hypotheses

end MVFBSDE.Acceptance
