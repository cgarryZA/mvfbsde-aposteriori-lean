/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Acceptance.Section2
import MVFBSDE.Acceptance.Section3
import MVFBSDEContinuous.Acceptance.PrintedRefutationsLiteral
import MVFBSDEContinuous.Acceptance.PrintedRefutationsSingle
import MVFBSDEContinuous.Acceptance.Section4PrintedLoss
import MVFBSDEContinuous.Acceptance.Section4Refutations
import MVFBSDEContinuous.Acceptance.UniquenessSingleSetting
import MVFBSDEContinuous.Acceptance.Section5

/-!
# The settings of the counterexamples of the refutations

A theorem named `<name>_setting` states, for the counterexample of the refutation `<name>`, the
standing assumptions of the paper on the probability space and the filtration: the space is
complete, every `𝔽_t` contains the null sets and `𝔽` is right-continuous; where the
counterexample has a generator, it also states that the coefficients are measurable jointly in
`(ω, t, θ, μ)`, that they satisfy the hypotheses the refutation uses, and whether they are
adapted.

* The refutations read literally (`PrintedRefutationsLiteral`) and with one driver
  (`PrintedRefutationsSingle`) are on the completed Wiener space with its augmented filtration
  (`exists_complete_setting`), with the generators `futureGrowth S`, `futureCoupling S`,
  `futureDrift S`, `levelGen S` and `detGen S` and the drivers they use on `[0, 1]`.
* The refutations of (4.reliable_T) and of Theorem 4.2 use the linear generator, which is
  adapted, on the completion of a space carrying a Brownian motion, with trivial `𝓕₀`.
* The refutations of Section 5 are on the completed Wiener space with the generator of (5.1),
  which is deterministic and so adapted, at the parameters each one uses.
* The refutations of the Bernoulli example of Remark 2.1 and of the claim that the auxiliary
  processes lie in `𝒮_N` are on two coins: every subset is measurable and the only null set is
  `∅`, so the space is complete and every filtration contains the null sets.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open Bridges

/-- The counterexample to Theorem 3.2 read literally,
`error_reliable_discrete_exp_literal_admissible`, lies in the paper's class. The space is complete,
every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `futureGrowth S` are measurable jointly in `(ω, t, θ, μ)`, satisfy
(H.1) and are not adapted; for every `N ≥ 1`, `S.signDriver N` is a driver on `[0, 1]` for `π_N`
whose grid values are the sign walk. -/
theorem error_reliable_discrete_exp_literal_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (S.futureGrowth).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      ¬ S.futureGrowth.IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N) ∧
        gridValues 1 N (S.signDriver N) = S.signWalk N := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    cGrowthGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureGrowth_assumptionH1,
    S.not_futureGrowth_isAdapted,
    fun _ hN => ⟨S.isContinuousDriver_signDriver hN, S.gridValues_signDriver hN⟩⟩

/-- The counterexample to Remark 3.1 (Remark 3.3 of the journal version) read literally,
`constant_dependence_literal_admissible`, lies in the paper's class. The space is complete, every
`𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; the
coefficients of `futureGrowth S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1) and are not
adapted; for every `N ≥ 1`, `S.signDriver N` is a driver on `[0, 1]` for `π_N` whose grid values are
the sign walk. -/
theorem constant_dependence_literal_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (S.futureGrowth).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      ¬ S.futureGrowth.IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N) ∧
        gridValues 1 N (S.signDriver N) = S.signWalk N := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    cGrowthGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureGrowth_assumptionH1,
    S.not_futureGrowth_isAdapted,
    fun _ hN => ⟨S.isContinuousDriver_signDriver hN, S.gridValues_signDriver hN⟩⟩

/-- The counterexample to the equivalence of the estimator and the error read literally,
`estimator_equivalent_to_error_literal_admissible`, lies in the paper's class. The space is
complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `futureGrowth S` are measurable jointly in `(ω, t, θ, μ)`, satisfy
(H.1) and are not adapted; for every `N ≥ 1`, `S.signDriver N` is a driver on `[0, 1]` for `π_N`
whose grid values are the sign walk. -/
theorem estimator_equivalent_to_error_literal_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (S.futureGrowth).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      ¬ S.futureGrowth.IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N) ∧
        gridValues 1 N (S.signDriver N) = S.signWalk N := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    cGrowthGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureGrowth_assumptionH1,
    S.not_futureGrowth_isAdapted,
    fun _ hN => ⟨S.isContinuousDriver_signDriver hN, S.gridValues_signDriver hN⟩⟩

/-- The counterexample to Proposition 2.1 (Proposition 2.4 of the journal version) read literally,
`stab_exp_literal_admissible`, lies in the paper's class. The space is complete, every `𝔽_t`
contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; the
coefficients of `futureGrowth S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1) and are not
adapted; for every `N ≥ 1`, `S.signDriver N` is a driver on `[0, 1]` for `π_N` whose grid values are
the sign walk. -/
theorem stab_exp_literal_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (S.futureGrowth).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      ¬ S.futureGrowth.IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N) ∧
        gridValues 1 N (S.signDriver N) = S.signWalk N := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    cGrowthGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureGrowth_assumptionH1,
    S.not_futureGrowth_isAdapted,
    fun _ hN => ⟨S.isContinuousDriver_signDriver hN, S.gridValues_signDriver hN⟩⟩

/-- The counterexample to Proposition 2.4 of the journal version, with its drift term, read
literally, `stab_exp_journal_literal_admissible`, lies in the paper's class. The space is complete,
every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `futureGrowth S` are measurable jointly in `(ω, t, θ, μ)`, satisfy
(H.1) and are not adapted; for every `N ≥ 1`, `S.signDriver N` is a driver on `[0, 1]` for `π_N`
whose grid values are the sign walk. -/
theorem stab_exp_journal_literal_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureGrowth).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (S.futureGrowth).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      ¬ S.futureGrowth.IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N) ∧
        gridValues 1 N (S.signDriver N) = S.signWalk N := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    cGrowthGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureGrowth_assumptionH1,
    S.not_futureGrowth_isAdapted,
    fun _ hN => ⟨S.isContinuousDriver_signDriver hN, S.gridValues_signDriver hN⟩⟩

/-- The counterexample to Corollary 2.2 (Corollary 2.5 of the journal version) read literally,
`uniqueness_bwd_imp_literal_admissible`, lies in the paper's class. The space is complete, every
`𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; the
coefficients of `futureCoupling S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1) and are
not adapted; for every `N ≥ 1`, `S.signDriver N` is a driver on `[0, 1]` for `π_N` whose grid values
are the sign walk. -/
theorem uniqueness_bwd_imp_literal_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureCoupling).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureCoupling).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureCoupling).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (S.futureCoupling).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 0 S.futureCoupling 1 1 (1 / 2) (1 / 2) 2 ∧
      ¬ S.futureCoupling.IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N) ∧
        gridValues 1 N (S.signDriver N) = S.signWalk N := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    couplingGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureCoupling_assumptionH1,
    S.not_futureCoupling_isAdapted,
    fun _ hN => ⟨S.isContinuousDriver_signDriver hN, S.gridValues_signDriver hN⟩⟩

/-- The counterexample to Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) read
literally, `wp_bwd_imp_literal_admissible`, lies in the paper's class. The space is complete, every
`𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; the
coefficients of `futureDrift S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1) and are not
adapted; for every `N ≥ 1` the Brownian driver on `[0, 1]` built on `π_N` is a driver whose grid
values are the Brownian grid. -/
theorem wp_bwd_imp_literal_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureDrift).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureDrift).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (S.futureDrift).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (S.futureDrift).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 ∧
      ¬ S.futureDrift.IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsContinuousDriver P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N)) ∧
        gridValues 1 N (S.continuousDriver 1 N (S.gridW 1 N)) = S.gridW 1 N := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    S.futureDrift_jointlyMeasurable,
    S.futureDrift_assumptionH1,
    S.not_futureDrift_isAdapted, fun N hN =>
      ⟨S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N),
        S.gridValues_continuousDriver one_pos hN _⟩⟩

/-- The counterexample to Theorem 3.2 read literally with one driver,
`error_reliable_discrete_exp_single_admissible`, lies in the paper's class. The space is complete,
every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `levelGen S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1)
and are not adapted; the Brownian motion is a driver on `[0, 1]` for every grid. -/
theorem error_reliable_discrete_exp_single_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) =>
          (levelGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 ∧
      ¬ (levelGen S).IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, IsContinuousDriver P S.filtration 1 N S.W := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    hiddenGrowth_jointlyMeasurable S.measurable_levelSign_uncurry,
    levelGen_assumptionH1 S,
    not_levelGen_isAdapted S, fun N => S.isContinuousDriver_W one_pos N⟩

/-- The counterexample to Remark 3.1 (Remark 3.3 of the journal version) read literally with one
driver, `constant_dependence_single_admissible`, lies in the paper's class. The space is complete,
every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `levelGen S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1)
and are not adapted; the Brownian motion is a driver on `[0, 1]` for every grid. -/
theorem constant_dependence_single_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) =>
          (levelGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 ∧
      ¬ (levelGen S).IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, IsContinuousDriver P S.filtration 1 N S.W := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    hiddenGrowth_jointlyMeasurable S.measurable_levelSign_uncurry,
    levelGen_assumptionH1 S,
    not_levelGen_isAdapted S, fun N => S.isContinuousDriver_W one_pos N⟩

/-- The counterexample to the equivalence of the estimator and the error read literally with one
driver, `estimator_equivalent_to_error_single_admissible`, lies in the paper's class. The space is
complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `levelGen S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1)
and are not adapted; the Brownian motion is a driver on `[0, 1]` for every grid. -/
theorem estimator_equivalent_to_error_single_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (levelGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) =>
          (levelGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 0 (levelGen S) hgG 0 1 0 3 ∧
      ¬ (levelGen S).IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, IsContinuousDriver P S.filtration 1 N S.W := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    hiddenGrowth_jointlyMeasurable S.measurable_levelSign_uncurry,
    levelGen_assumptionH1 S,
    not_levelGen_isAdapted S, fun N => S.isContinuousDriver_W one_pos N⟩

/-- The counterexample to Proposition 2.1 (Proposition 2.4 of the journal version) read literally
with one driver, `stab_exp_single_admissible`, lies in the paper's class. The space is complete,
every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `detGen S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1)
and are not adapted; the Brownian motion is a driver on `[0, 1]` for every grid. -/
theorem stab_exp_single_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) =>
          (detGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 (fun _ => detX0) (detGen S) hgG 0 1 0 3 ∧
      ¬ (detGen S).IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, IsContinuousDriver P S.filtration 1 N S.W := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    gatedGrowth_jointlyMeasurable S.measurable_levelSign_uncurry measurable_detDrive
      measurable_detThrAt,
    detGen_assumptionH1 S,
    not_detGen_isAdapted S, fun N => S.isContinuousDriver_W one_pos N⟩

/-- The counterexample to Proposition 2.4 of the journal version, with its drift term, read
literally with one driver, `stab_exp_journal_single_admissible`, lies in the paper's class. The
space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed
Brownian filtration; the coefficients of `detGen S` are measurable jointly in `(ω, t, θ, μ)`,
satisfy (H.1) and are not adapted; the Brownian motion is a driver on `[0, 1]` for every grid. -/
theorem stab_exp_journal_single_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) =>
          (detGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 (fun _ => detX0) (detGen S) hgG 0 1 0 3 ∧
      ¬ (detGen S).IsAdapted S.filtration 1 ∧
      ∀ N : ℕ, IsContinuousDriver P S.filtration 1 N S.W := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    gatedGrowth_jointlyMeasurable S.measurable_levelSign_uncurry measurable_detDrive
      measurable_detThrAt,
    detGen_assumptionH1 S,
    not_detGen_isAdapted S, fun N => S.isContinuousDriver_W one_pos N⟩

/-- The counterexample of `rmk43_loss_admissible` lies in the paper's class: the space is complete,
every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the completed Brownian
filtration; the coefficients of `clipGen S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1)
with the initial value `0` and (H.2), and are not adapted, and the zero triple solves (1.1). -/
theorem rmk43_loss_admissible_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (clipGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (clipGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (clipGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (clipGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 0 (clipGen S) 1 1 0 (3 / 4) 2 ∧
      TimeRegularity P 1 (clipGen S) levelModulus ∧
      SolvesMVFBSDE S 1 0 (clipGen S) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
      ¬ (clipGen S).IsAdapted S.filtration 1 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    clipGrowth_jointlyMeasurable S.measurable_levelSign_uncurry, clipGen_assumptionH1 S,
    clipGen_timeRegularity S, clipGen_solves S, not_clipGen_isAdapted S⟩

/-- The coefficients of the linear generator are measurable jointly in `(ω, t, θ, μ)`. -/
lemma linearGenerator_jointlyMeasurable {Ω : Type} [MeasurableSpace Ω] :
    ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (linearGenerator Ω 1).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (linearGenerator Ω 1).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (linearGenerator Ω 1).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (linearGenerator Ω 1).g p.1 p.2.1 p.2.2)) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ⟨(Triple.continuous_y.measurable.comp hθ).neg, (Triple.continuous_z.measurable.comp hθ).neg,
    Triple.continuous_x.measurable.comp hθ, measurable_fst.comp measurable_snd⟩

/-- The counterexample to the display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal
version), `reliable_T`, lies in the paper's class: on the completion of a space carrying a Brownian
motion, with trivial `𝓕₀`, the space is complete, every `𝔽_t` contains the null sets, `𝔽` is
right-continuous and is the completed Brownian filtration; the linear generator is measurable
jointly in `(ω, t, θ, μ)`, adapted and satisfies (H.1) with the initial value `0`; and the bound of
the estimator of the bump tuple by `ERR` fails for every `C` and every `N`. -/
theorem reliable_T_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      P.IsComplete ∧ ∃ S : BrownianSetting P 1, S.initial = ⊥ ∧
        (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
        S.filtration.IsRightContinuous ∧
        S.filtration = S.completedFiltration ∧
        ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
            (linearGenerator Ω 1).g p.1 p.2.1 p.2.2)) ∧
        (linearGenerator Ω 1).IsAdapted S.filtration 1 ∧
        AssumptionH1 P S.filtration 1 0 (linearGenerator Ω 1) 1 1 1 1 1 ∧
        ∀ (C : ℝ) (N : ℕ),
        ¬ estimator P 1 N 0 (linearGenerator Ω 1) (S.gridW 1 N)
            (Tuple.ofTriple (bumpX N) (fun _ _ => 0) (fun _ _ => 0))
          ≤ ENNReal.ofReal C * ((fun _ : ℝ≥0∞ => (0 : ℝ≥0∞)) (ENNReal.ofReal (stepSize 1 N)) ^ 2
            + pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1))
            + errCont P 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1)) (bumpX N) (fun _ _ => 0) (fun _ _ => 0)) := by
  obtain ⟨Ω, _, P, _, hc, S, h0, hrc, hS⟩ := reliable_T_counterexample_complete
  exact ⟨Ω, _, P, _, hc, S, h0, fun t _ hA hA0 => S.measurableSet_filtration_of_null_ref t hA hA0,
    hrc, S.filtration_eq_completedFiltration, linearGenerator_jointlyMeasurable,
    linearGenerator_isAdapted _ 1, linearGenerator_assumptionH1 P S.filtration 1 memL2At_zero, hS⟩

/-- The counterexample to Theorem 4.2 (Theorem 4.3 of the journal version), `a_posterior_conts`,
lies in the paper's class: on the completion of a space carrying a Brownian motion, with trivial
`𝓕₀`, the space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the
completed Brownian filtration; the linear generator is measurable jointly in `(ω, t, θ, μ)`, adapted
and satisfies (H.1) with the initial value `0`; and the bound of the estimator of the bump tuple by
`ERR` fails for every `C` and every `N`. -/
theorem a_posterior_conts_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      P.IsComplete ∧ ∃ S : BrownianSetting P 1, S.initial = ⊥ ∧
        (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
        S.filtration.IsRightContinuous ∧
        S.filtration = S.completedFiltration ∧
        ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
            (linearGenerator Ω 1).g p.1 p.2.1 p.2.2)) ∧
        (linearGenerator Ω 1).IsAdapted S.filtration 1 ∧
        AssumptionH1 P S.filtration 1 0 (linearGenerator Ω 1) 1 1 1 1 1 ∧
        ∀ (C : ℝ) (N : ℕ),
        ¬ estimator P 1 N 0 (linearGenerator Ω 1) (S.gridW 1 N)
            (Tuple.ofTriple (bumpX N) (fun _ _ => 0) (fun _ _ => 0))
          ≤ ENNReal.ofReal C * ((fun _ : ℝ≥0∞ => (0 : ℝ≥0∞)) (ENNReal.ofReal (stepSize 1 N)) ^ 2
            + pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1))
            + errCont P 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1)) (bumpX N) (fun _ _ => 0) (fun _ _ => 0)) := by
  obtain ⟨Ω, _, P, _, hc, S, h0, hrc, hS⟩ := reliable_T_counterexample_complete
  exact ⟨Ω, _, P, _, hc, S, h0, fun t _ hA hA0 => S.measurableSet_filtration_of_null_ref t hA hA0,
    hrc, S.filtration_eq_completedFiltration, linearGenerator_jointlyMeasurable,
    linearGenerator_isAdapted _ 1, linearGenerator_assumptionH1 P S.filtration 1 memL2At_zero, hS⟩

/-- The counterexample to Remark 3.1 for Theorem 4.2, `a_posterior_conts_constant_dependence`, lies
in the paper's class: on the completion of a space carrying a Brownian motion, with trivial `𝓕₀`,
the space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the
completed Brownian filtration; the linear generator is measurable jointly in `(ω, t, θ, μ)`, adapted
and satisfies (H.1) with the initial value `0`; and the bound of the estimator of the bump tuple by
`ERR` fails for every `C` and every `N`. -/
theorem a_posterior_conts_constant_dependence_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      P.IsComplete ∧ ∃ S : BrownianSetting P 1, S.initial = ⊥ ∧
        (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
        S.filtration.IsRightContinuous ∧
        S.filtration = S.completedFiltration ∧
        ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (linearGenerator Ω 1).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
            (linearGenerator Ω 1).g p.1 p.2.1 p.2.2)) ∧
        (linearGenerator Ω 1).IsAdapted S.filtration 1 ∧
        AssumptionH1 P S.filtration 1 0 (linearGenerator Ω 1) 1 1 1 1 1 ∧
        ∀ (C : ℝ) (N : ℕ),
        ¬ estimator P 1 N 0 (linearGenerator Ω 1) (S.gridW 1 N)
            (Tuple.ofTriple (bumpX N) (fun _ _ => 0) (fun _ _ => 0))
          ≤ ENNReal.ofReal C * ((fun _ : ℝ≥0∞ => (0 : ℝ≥0∞)) (ENNReal.ofReal (stepSize 1 N)) ^ 2
            + pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1))
            + errCont P 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1)) (bumpX N) (fun _ _ => 0) (fun _ _ => 0)) := by
  obtain ⟨Ω, _, P, _, hc, S, h0, hrc, hS⟩ := reliable_T_counterexample_complete
  exact ⟨Ω, _, P, _, hc, S, h0, fun t _ hA hA0 => S.measurableSet_filtration_of_null_ref t hA hA0,
    hrc, S.filtration_eq_completedFiltration, linearGenerator_jointlyMeasurable,
    linearGenerator_isAdapted _ 1, linearGenerator_assumptionH1 P S.filtration 1 memL2At_zero, hS⟩

/-- The coefficients of the generator of (5.1) are measurable jointly in `(ω, t, θ, μ)`. -/
lemma lqGenerator_jointlyMeasurable {Ω : Type} [MeasurableSpace Ω] (cα s cx h cg : ℝ) :
    ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω cα s cx h cg).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω cα s cx h cg).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω cα s cx h cg).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω cα s cx h cg).g p.1 p.2.1 p.2.2)) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hμ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact ⟨((Triple.continuous_y.const_smul (1 / cα)).neg.measurable).comp hθ, measurable_const,
    ((Triple.continuous_x.const_smul cx).measurable.comp hθ).add
      ((measurable_integral_y.comp hμ).const_smul (h / cα)),
    (continuous_const_smul cg).measurable.comp (measurable_fst.comp measurable_snd)⟩

/-- The coefficients of the generator of (5.1) do not depend on `ω`, so they are adapted to every
filtration. -/
lemma lqGenerator_isAdapted {Ω : Type} {m0 : MeasurableSpace Ω} (𝓕 : Filtration ℝ m0)
    (T cα s cx h cg : ℝ) : (lqGenerator Ω cα s cx h cg).IsAdapted 𝓕 T where
  b t ht μ hμ := (lqGenerator_isMeasurable (m0 := 𝓕 t) T cα s cx h cg).b t ht μ hμ
  σ t ht μ hμ := (lqGenerator_isMeasurable (m0 := 𝓕 t) T cα s cx h cg).σ t ht μ hμ
  f t ht μ hμ := (lqGenerator_isMeasurable (m0 := 𝓕 t) T cα s cx h cg).f t ht μ hμ
  g ν hν := (lqGenerator_isMeasurable (m0 := 𝓕 T) T cα s cx h cg).g ν hν

/-- The counterexample to Section 5.1's verification of (H.1), `lq_H1`, lies in the paper's class:
the space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the
completed Brownian filtration, and the generator of (5.1) at `c_α = σ = c_x = h̄ = 1`, `c_g = 0` has
coefficients measurable jointly in `(ω, t, θ, μ)` and adapted. -/
theorem lq_H1_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 1 1 1 0).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 1 1 1 0).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 1 1 1 0).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω 1 1 1 1 0).g p.1 p.2.1 p.2.2)) ∧
      (lqGenerator Ω 1 1 1 1 0).IsAdapted S.filtration 1 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    lqGenerator_jointlyMeasurable _ _ _ _ _, lqGenerator_isAdapted _ _ _ _ _ _ _⟩

/-- The counterexample to the mean formula of (5.1), `lq_mean_Y_defined_neg_cg`, lies in the paper's
class: the space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the
completed Brownian filtration, and the generator of (5.1) at `c_α = 1`, `σ = 0.7`, `c_x = 16`, `h̄ =
6`, `c_g = -4` has coefficients measurable jointly in `(ω, t, θ, μ)` and adapted. -/
theorem lq_mean_Y_defined_neg_cg_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 16 6 (-4)).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 16 6 (-4)).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 16 6 (-4)).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω 1 (7 / 10) 16 6 (-4)).g p.1 p.2.1 p.2.2)) ∧
      (lqGenerator Ω 1 (7 / 10) 16 6 (-4)).IsAdapted S.filtration 1 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    lqGenerator_jointlyMeasurable _ _ _ _ _, lqGenerator_isAdapted _ _ _ _ _ _ _⟩

/-- The counterexample to the rate of the true error (5.5), `lq_true_error_bounded_proper`, lies in
the paper's class: the space is complete, every `𝔽_t` contains the null sets, `𝔽` is
right-continuous and is the completed Brownian filtration, and the generator of (5.1) at `c_α = 1`,
`σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2` has coefficients measurable jointly in `(ω, t, θ, μ)` and
adapted. -/
theorem lq_true_error_bounded_proper_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).g p.1 p.2.1 p.2.2)) ∧
      (lqGenerator Ω 1 (7 / 10) 4 3 2).IsAdapted S.filtration 1 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    lqGenerator_jointlyMeasurable _ _ _ _ _, lqGenerator_isAdapted _ _ _ _ _ _ _⟩

/-- The counterexample to the rate of the true error (5.5) for outputs of the hybrid algorithm,
`lq_true_error_output_false`, lies in the paper's class: the space is complete, every `𝔽_t` contains
the null sets, `𝔽` is right-continuous and is the completed Brownian filtration, and the generator
of (5.1) at `c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2` has coefficients measurable jointly
in `(ω, t, θ, μ)` and adapted. -/
theorem lq_true_error_output_false_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω 1 (7 / 10) 4 3 2).g p.1 p.2.1 p.2.2)) ∧
      (lqGenerator Ω 1 (7 / 10) 4 3 2).IsAdapted S.filtration 1 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    lqGenerator_jointlyMeasurable _ _ _ _ _, lqGenerator_isAdapted _ _ _ _ _ _ _⟩

/-- The counterexample to the rate of the true error (5.5) for outputs almost surely in the samples,
`lq_true_error_output_ae_false`, lies in the paper's class: the space is complete, every `𝔽_t`
contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration, and the
generator of (5.1) at `c_α = 1`, `σ = 1/100`, `c_x = 4`, `h̄ = 3`, `c_g = 2` has coefficients
measurable jointly in `(ω, t, θ, μ)` and adapted. -/
theorem lq_true_error_output_ae_false_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).g p.1 p.2.1 p.2.2)) ∧
      (lqGenerator Ω 1 (1 / 100) 4 3 2).IsAdapted S.filtration 1 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    lqGenerator_jointlyMeasurable _ _ _ _ _, lqGenerator_isAdapted _ _ _ _ _ _ _⟩

/-- The setting of `cs_linear_H1_H2` lies in the paper's class: the space is complete, every `𝔽_t`
contains the null sets, and `𝔽` is right-continuous and is the completed Brownian filtration. -/
theorem cs_linear_H1_H2_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration⟩

/-- The counterexample of `rmk21_bernoulli_prp` lies in the paper's class: on two coins every subset
is measurable, so the space is complete; the only null set is `∅`, so every `𝓕_t` contains the null
sets; the filtration is right-continuous; and the walk of the two signs is a driving martingale on
the one-step grid of `[0, 1]`. -/
theorem rmk21_bernoulli_prp_setting :
    twoCoins.IsComplete ∧
      (∀ (t : ℝ) (A : Set TwoCoins), twoCoins A = 0 → MeasurableSet[twoCoinsFiltration t] A) ∧
      twoCoinsFiltration.IsRightContinuous ∧
      IsDrivingMartingale twoCoins twoCoinsFiltration 1 1 twoCoinsWalk :=
  ⟨inferInstance, fun t _ hA => twoCoinsFiltration_null t hA, inferInstance,
    isDrivingMartingale_twoCoinsWalk⟩

/-- The drift `-y + c · x` with `c` the sign of the second coin is not adapted to the filtration
revealing the first coin at time `1`: at `t = 1`, `x = 1`, `y = z = 0`, it is `c`. -/
theorem not_signDriftGenerator_secondSign_isAdapted :
    ¬ (signDriftGenerator secondSign).IsAdapted pairFiltration 1 := by
  intro had
  have hm := (had.b 1 ⟨zero_le_one, le_rfl⟩ (Measure.dirac 0) dirac_zero_mem_P2).comp
    (measurable_prodMk_right (m := pairFiltration 1)
      (y := Triple.mk (EuclideanSpace.single 0 1) 0 0))
  have hc : Measurable[pairFiltration 1] secondSign := by
    have := ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.measurable.comp hm)
    simpa [Function.comp_def, signDriftGenerator] using this
  rw [pairFiltration_apply, if_neg (lt_irrefl 1)] at hc
  obtain ⟨A, -, hA⟩ := hc (measurableSet_singleton (1 : ℝ))
  have htt : ((true, true) : Bool × Bool) ∈ Prod.fst ⁻¹' A := by
    rw [hA]; norm_num [secondSign, coinPairSign]
  have htf : ((true, false) : Bool × Bool) ∈ Prod.fst ⁻¹' A := htt
  rw [hA] at htf
  norm_num [secondSign, coinPairSign] at htf

/-- The counterexample of `auxiliary_inSN` lies in the paper's class: on two coins the space is
complete and every `𝓕_t` contains the null sets (the only one is `∅`), and the filtration revealing
the first coin at time `1` is right-continuous; the coefficients of the drift `-y + c · x`, `c` the
sign of the second coin, are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1) with the initial
value `1`, and are not adapted; the walk of the first coin is a driving martingale on the one-step
grid of `[0, 1]`. -/
theorem auxiliary_inSN_setting :
    pairMeasure.IsComplete ∧
      (∀ (t : ℝ) (A : Set (Bool × Bool)), pairMeasure A = 0 →
        MeasurableSet[pairFiltration t] A) ∧
      pairFiltration.IsRightContinuous ∧
      ((Measurable fun p : (Bool × Bool) × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (signDriftGenerator secondSign).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : (Bool × Bool) × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (signDriftGenerator secondSign).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : (Bool × Bool) × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (signDriftGenerator secondSign).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : (Bool × Bool) × Vec 1 × Measure (Vec 1) =>
          (signDriftGenerator secondSign).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 pairMeasure pairFiltration 1 pairInit (signDriftGenerator secondSign) 1 1
        (1 / 2) (1 / 2) 2 ∧
      ¬ (signDriftGenerator secondSign).IsAdapted pairFiltration 1 ∧
      IsDrivingMartingale pairMeasure pairFiltration 1 1 pairWalk := by
  have hθ : Measurable fun p : (Bool × Bool) × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine ⟨inferInstance, fun t _ hA => pairFiltration_null t hA, inferInstance,
    ⟨(Triple.continuous_y.measurable.comp hθ).neg.add
      ((measurable_secondSign.comp measurable_fst).smul (Triple.continuous_x.measurable.comp hθ)),
    (Triple.continuous_z.measurable.comp hθ).neg, Triple.continuous_x.measurable.comp hθ,
    measurable_fst.comp measurable_snd⟩,
    signDriftGenerator_assumptionH1 measurable_secondSign abs_secondSign pairMeasure
      pairFiltration 1 (memL2At_const _),
    not_signDriftGenerator_secondSign_isAdapted, isDrivingMartingale_pairWalk⟩

end MVFBSDE.Acceptance
