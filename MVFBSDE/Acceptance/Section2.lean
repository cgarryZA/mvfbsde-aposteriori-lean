/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.Examples.Solutions
import MVFBSDE.Examples.OneCoin

/-!
# Proofs of the statements of Section 2

Each theorem has exactly a proposition of `MVFBSDE.PaperSpec` as its type. A theorem named
`<name>_hypotheses` is a witness: it shows that the hypotheses of `PaperSpec.<name>` hold
together at one instance.

The instances are on the coin space (`coinMeasure`, `coinFiltration`) with `T = 1` and
`n = m = d = 1`, with the linear generator (`linearGenerator`, `G = I_1`,
`α = β₁ = β₂ = L = 1`), the initial value `coinInit` (the sign of the coin of index `-1`, not
almost surely zero: `not_coinInit_ae_zero`), and for every `N ≥ 1` the coin walk
`W = coinWalk 1 N` (`W_1` is not almost surely constant: `not_ae_const_coinWalk_one`). Where a
statement asks "for all `N ≥ N₀`", the witness holds for every `N ≥ 1`, so for every threshold
`N₀` the statement may choose. The witnesses of Remark 2.1 use one coin (`fairCoin` on `Bool`,
`T = N = 1`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- The hypotheses of Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version),
`stab_exp`, hold together on the coin space with `T = 1`: the linear generator with `G = I_1` and
`α = β₁ = β₂ = L = 1`; and for every `N ≥ 1` and every `λ₀ ∈ [0, 1]`: the coin walk; the first
system solved by `linSol` (zero sources, initial value `coinInit`); the second by `walkTuple`
`= (W, W, I_1, 0)` (the same generator, the sources `walkSources`, initial value `W_0`). -/
theorem stab_exp_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      MonotonicityH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 1 1 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          (InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
            (0 : Sources CoinSpace 1 1 1 N).Admissible coinMeasure coinFiltration 1 N ∧
            MemL2At coinMeasure (coinFiltration 0) coinInit ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam coinInit (linearGenerator CoinSpace 1) 0
              (coinWalk 1 N) (linSol 1 1 N coinInit)) ∧
          (InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
            (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
            CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
            (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N ∧
            MemL2At coinMeasure (coinFiltration 0) (coinWalk 1 N 0) ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0)
              (linearGenerator CoinSpace 1) (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N)) := by
  have h := coin_assumptionH1
  refine ⟨inferInstance, h.measurable, h.monotone, h.lipschitz, h.integrable.coeff,
    fun N hN => ⟨isDrivingMartingale_coinWalk one_pos hN, fun lam _ => ?_⟩⟩
  exact ⟨⟨(coin_linSol_lambda N lam).1, Sources.zero_admissible _ _ _ _, memL2At_coinInit,
      (coin_linSol_lambda N lam).2⟩,
    ⟨(coin_walkTuple_lambda hN lam).1, h.measurable, h.integrable.coeff,
      walkSources_admissible one_pos hN,
      memL2At_coinWalk_zero one_pos hN, (coin_walkTuple_lambda hN lam).2⟩⟩

/-- The hypotheses of Proposition 2.1 with adapted coefficients, `stab_exp_adapted`, hold
together at the instance of `stab_exp_hypotheses`, the linear generator being adapted. -/
theorem stab_exp_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      MonotonicityH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 1 1 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          (InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
            (0 : Sources CoinSpace 1 1 1 N).Admissible coinMeasure coinFiltration 1 N ∧
            MemL2At coinMeasure (coinFiltration 0) coinInit ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam coinInit (linearGenerator CoinSpace 1) 0
              (coinWalk 1 N) (linSol 1 1 N coinInit)) ∧
          (InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
            (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
            CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
            (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
            (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N ∧
            MemL2At coinMeasure (coinFiltration 0) (coinWalk 1 N 0) ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0)
              (linearGenerator CoinSpace 1) (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N)) := by
  obtain ⟨hP, hm, hmo, hl, hc, h⟩ := stab_exp_hypotheses
  have ha := linearGenerator_isAdapted (Ω := CoinSpace) (k := 1) coinFiltration 1
  refine ⟨hP, hm, hmo, hl, hc, ha, fun N hN => ⟨(h N hN).1, fun lam hlam => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (h N hN).2 lam hlam
  exact ⟨h1, h2, h3, h4, ha, h5, h6, h7⟩

/-- The hypotheses of Proposition 2.1 as the journal prints it, `stab_exp_journal`, are those of
`stab_exp`; they hold together at the instance of `stab_exp_hypotheses`. -/
theorem stab_exp_journal_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      MonotonicityH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 1 1 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          (InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
            (0 : Sources CoinSpace 1 1 1 N).Admissible coinMeasure coinFiltration 1 N ∧
            MemL2At coinMeasure (coinFiltration 0) coinInit ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam coinInit (linearGenerator CoinSpace 1) 0
              (coinWalk 1 N) (linSol 1 1 N coinInit)) ∧
          (InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
            (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
            CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
            (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N ∧
            MemL2At coinMeasure (coinFiltration 0) (coinWalk 1 N 0) ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0)
              (linearGenerator CoinSpace 1) (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N)) :=
  stab_exp_hypotheses

/-- The hypotheses of Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version),
`uniqueness_bwd_imp`, hold together on the coin space with `T = 1`: the linear generator with
`G = I_1`, `α = β₁ = β₂ = L = 1`; and for every `N ≥ 1` and `λ₀ ∈ [0, 1]`, the coin walk, the
sources `walkSources`, the initial value `W_0`, and `u = v = walkTuple`, which solves (2.3) with
these data (two solutions of the same system can only be one, if the corollary holds). -/
theorem uniqueness_bwd_imp_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      MonotonicityH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 1 1 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N ∧
          MemL2At coinMeasure (coinFiltration 0) (coinWalk 1 N 0) ∧
          InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
          SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0) (linearGenerator CoinSpace 1)
            (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N) ∧
          InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
          SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0) (linearGenerator CoinSpace 1)
            (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N) := by
  have h := coin_assumptionH1
  refine ⟨inferInstance, h.measurable, h.monotone, h.lipschitz, h.integrable.coeff,
    fun N hN => ⟨isDrivingMartingale_coinWalk one_pos hN, fun lam _ => ?_⟩⟩
  have hu := coin_walkTuple_lambda hN lam
  exact ⟨walkSources_admissible one_pos hN, memL2At_coinWalk_zero one_pos hN, hu.1, hu.2,
    hu.1, hu.2⟩

/-- The hypotheses of Corollary 2.2 with adapted coefficients, `uniqueness_bwd_imp_adapted`,
hold together at the instance of `uniqueness_bwd_imp_hypotheses`. -/
theorem uniqueness_bwd_imp_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      MonotonicityH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 1 1 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N ∧
          MemL2At coinMeasure (coinFiltration 0) (coinWalk 1 N 0) ∧
          InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
          SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0) (linearGenerator CoinSpace 1)
            (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N) ∧
          InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
          SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0) (linearGenerator CoinSpace 1)
            (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N) := by
  obtain ⟨hP, hm, hmo, hl, hc, h⟩ := uniqueness_bwd_imp_hypotheses
  exact ⟨hP, hm, hmo, hl, hc, linearGenerator_isAdapted coinFiltration 1, h⟩

/-- The hypotheses of Lemma 2.3 of arXiv v3 (Lemma 2.6 of the journal version),
`linear_existence`, hold together on the coin space with `T = 1`: `β₁ = β₂ = 1`, `G = I_1`, the
initial value `coinInit`, and for every `N ≥ 1` the coin walk and the nonzero sources
`walkSources`. The lemma quantifies over every generator after these, with no hypothesis. -/
theorem linear_existence_hypotheses :
    IsProbabilityMeasure coinMeasure ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 ∧
      MemL2At coinMeasure (coinFiltration 0) coinInit ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N :=
  ⟨inferInstance, zero_le_one, zero_le_one, by simp, memL2At_coinInit,
    fun _ hN => ⟨isDrivingMartingale_coinWalk one_pos hN, walkSources_admissible one_pos hN⟩⟩

/-- The hypotheses of Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version),
`wp_bwd_imp`, hold together on the coin space with `T = 1`: the linear generator satisfies
(H.1) with the initial value `coinInit`, `G = I_1`, `α = β₁ = β₂ = L = 1`, and for every
`N ≥ 1` the coin walk is a driving martingale. -/
theorem wp_bwd_imp_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) :=
  ⟨inferInstance, coin_assumptionH1, fun _ hN => isDrivingMartingale_coinWalk one_pos hN⟩

/-- The hypotheses of Theorem 2.5 with adapted coefficients, `wp_bwd_imp_adapted`, hold together
at the instance of `wp_bwd_imp_hypotheses`, the linear generator being adapted. -/
theorem wp_bwd_imp_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N → IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) :=
  ⟨inferInstance, coin_assumptionH1, linearGenerator_isAdapted coinFiltration 1,
    fun _ hN => isDrivingMartingale_coinWalk one_pos hN⟩

/-- The hypotheses of Remark 2.1, `rmk21_prp_M_zero`, hold together on one coin (`T = N = 1`,
`n = m = d = 1`): the walk `W_0 = 0`, `W_1 = ±1` is a driving martingale with the
representation property, the filtration is generated at the grid times by `W`, the trivial
σ-algebra and the null sets, and `oneCoinTuple = (W, W, I_1, 0)` lies in `𝒮_1`. -/
theorem rmk21_prp_M_zero_hypotheses :
    IsProbabilityMeasure fairCoin ∧
      IsDrivingMartingale fairCoin oneCoinFiltration 1 1 oneCoinWalk ∧
      (∀ U : Fin (1 + 1) → Bool → Vec 1, GridAdaptedL2 fairCoin oneCoinFiltration 1 1 U →
        IsGridMartingale fairCoin oneCoinFiltration 1 1 U →
        ∃ Z : Fin 1 → Bool → Mat 1 1, GridAdaptedL2 fairCoin oneCoinFiltration 1 1 Z ∧
          ∀ i : Fin 1, increment U i =ᵐ[fairCoin]
            fun ω => Mat.mulVec (Z i ω) (increment oneCoinWalk i ω)) ∧
      (∃ 𝓖 : MeasurableSpace Bool, 𝓖 ≤ Bool.instMeasurableSpace ∧
        Indep 𝓖 (⨆ j : Fin (1 + 1), MeasurableSpace.comap (oneCoinWalk j) inferInstance)
          fairCoin ∧
        ∀ i : Fin (1 + 1), oneCoinFiltration (gridTime 1 1 i) =
          𝓖 ⊔ (⨆ (j : Fin (1 + 1)) (_ : j ≤ i),
              MeasurableSpace.comap (oneCoinWalk j) inferInstance)
            ⊔ MeasurableSpace.generateFrom
                {A | MeasurableSet[Bool.instMeasurableSpace] A ∧ fairCoin A = 0}) ∧
      InSN fairCoin oneCoinFiltration 1 1 oneCoinWalk oneCoinTuple :=
  ⟨inferInstance, isDrivingMartingale_oneCoinWalk, fun U _ hU => oneCoin_prp U hU,
    oneCoinFiltration_generated, oneCoinTuple_inSN⟩

/-- The hypotheses of the Bernoulli example of Remark 2.1, `rmk21_bernoulli_prp`, hold together
on one coin (`T = N = 1`, `m = d = 1`): the walk `W_0 = 0`, `W_1 = ±1` is a driving martingale
whose increment takes the two values `±√τ_1` and is independent of the past, the filtration is
generated at the grid times by `W`, the trivial σ-algebra and the null sets, and `U = W` is a
square-integrable grid martingale. -/
theorem rmk21_bernoulli_prp_hypotheses :
    IsProbabilityMeasure fairCoin ∧
      IsDrivingMartingale fairCoin oneCoinFiltration 1 1 oneCoinWalk ∧
      (∀ (i : Fin 1) (k : Fin 1), ∃ a b : ℝ, ∀ᵐ ω ∂fairCoin,
        increment oneCoinWalk i ω k = a ∨ increment oneCoinWalk i ω k = b) ∧
      (∀ i : Fin 1, Indep (MeasurableSpace.comap (increment oneCoinWalk i) inferInstance)
        (⨆ (j : Fin (1 + 1)) (_ : j ≤ i.castSucc),
          MeasurableSpace.comap (oneCoinWalk j) inferInstance) fairCoin) ∧
      (∃ 𝓖 : MeasurableSpace Bool, 𝓖 ≤ Bool.instMeasurableSpace ∧
        Indep 𝓖 (⨆ j : Fin (1 + 1), MeasurableSpace.comap (oneCoinWalk j) inferInstance)
          fairCoin ∧
        ∀ i : Fin (1 + 1), oneCoinFiltration (gridTime 1 1 i) =
          𝓖 ⊔ (⨆ (j : Fin (1 + 1)) (_ : j ≤ i),
              MeasurableSpace.comap (oneCoinWalk j) inferInstance)
            ⊔ MeasurableSpace.generateFrom
                {A | MeasurableSet[Bool.instMeasurableSpace] A ∧ fairCoin A = 0}) ∧
      GridAdaptedL2 fairCoin oneCoinFiltration 1 1 oneCoinWalk ∧
      IsGridMartingale fairCoin oneCoinFiltration 1 1 oneCoinWalk :=
  ⟨inferInstance, isDrivingMartingale_oneCoinWalk,
    fun i k => ⟨_, _, (oneCoinWalk_increment_values i).mono fun _ h => h k⟩,
    oneCoinWalk_increment_indep, oneCoinFiltration_generated,
    isDrivingMartingale_oneCoinWalk.adaptedL2, isDrivingMartingale_oneCoinWalk.martingale⟩

/-- The hypotheses of the Bernoulli example of Remark 2.1 in dimension one,
`rmk21_bernoulli_prp_dim_one`, are those of `rmk21_bernoulli_prp` at `d = 1`; they hold together
at the instance of `rmk21_bernoulli_prp_hypotheses`. -/
theorem rmk21_bernoulli_prp_dim_one_hypotheses :
    IsProbabilityMeasure fairCoin ∧
      IsDrivingMartingale fairCoin oneCoinFiltration 1 1 oneCoinWalk ∧
      (∀ (i : Fin 1) (k : Fin 1), ∃ a b : ℝ, ∀ᵐ ω ∂fairCoin,
        increment oneCoinWalk i ω k = a ∨ increment oneCoinWalk i ω k = b) ∧
      (∀ i : Fin 1, Indep (MeasurableSpace.comap (increment oneCoinWalk i) inferInstance)
        (⨆ (j : Fin (1 + 1)) (_ : j ≤ i.castSucc),
          MeasurableSpace.comap (oneCoinWalk j) inferInstance) fairCoin) ∧
      (∃ 𝓖 : MeasurableSpace Bool, 𝓖 ≤ Bool.instMeasurableSpace ∧
        Indep 𝓖 (⨆ j : Fin (1 + 1), MeasurableSpace.comap (oneCoinWalk j) inferInstance)
          fairCoin ∧
        ∀ i : Fin (1 + 1), oneCoinFiltration (gridTime 1 1 i) =
          𝓖 ⊔ (⨆ (j : Fin (1 + 1)) (_ : j ≤ i),
              MeasurableSpace.comap (oneCoinWalk j) inferInstance)
            ⊔ MeasurableSpace.generateFrom
                {A | MeasurableSet[Bool.instMeasurableSpace] A ∧ fairCoin A = 0}) ∧
      GridAdaptedL2 fairCoin oneCoinFiltration 1 1 oneCoinWalk ∧
      IsGridMartingale fairCoin oneCoinFiltration 1 1 oneCoinWalk :=
  rmk21_bernoulli_prp_hypotheses

end MVFBSDE.Acceptance
