/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.Examples.Solutions
import MVFBSDE.Examples.OneCoin
import MVFBSDE.Examples.DriftSource
import MVFBSDE.Examples.TwoCoins
import MVFBSDE.LinearScheme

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

A theorem `¬ PaperSpec.<name>` refutes a proposition by a counterexample: the journal's drift
term in Proposition 2.1 on the coin space with the deterministic solution `driftTuple`, and the
Bernoulli example of Remark 2.1 in dimension `d = 2` on two coins (`twoCoins` on `Bool × Bool`,
`T = N = 1`), which also gives the existence claim of the same remark.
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

/-- The journal's printing of Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal
version), `stab_exp_journal`, is false. It multiplies the source difference `φ_i − φ̄_i` of the
drift term by `λ₀`, so at `λ₀ = 0` two solutions of (2.3) for the same generator whose sources
differ only in `φ` have right side `0`. On the coin space with `T = 1` and the linear generator
(`G = I_1`, `α = β₁ = β₂ = L = 1`, adapted and measurable), for every `N ≥ 1` with the coin walk,
`linSol` with initial value `0` and zero sources and `driftTuple` with the sources
`driftSources` are such solutions, with `𝔼|Y_0 − Ȳ_0|² = 1`. The inequality fails for every `N`
and every `C` at this one driving martingale, so the uniformity over driving martingales in the
Lean statement is not used. The coin space is not complete and its filtration is not
right-continuous, so the instance lies outside the usual conditions the paper assumes: this
refutes the proposition, which quantifies over every filtered probability space, not yet the
printed statement in the paper's class. It says nothing against `stab_exp`, whose drift term
`λ₀(b − b̄) + φ_i − φ̄_i` is the one of the proof. -/
theorem stab_exp_journal : ¬ PaperSpec.stab_exp_journal := by
  intro h
  have H := linearGenerator_assumptionH1 coinMeasure coinFiltration 1
    (memL2At_zero (P := coinMeasure) (m := coinFiltration 0) (E := Vec 1))
  obtain ⟨N, hN, C, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos CoinSpace _
    coinMeasure inferInstance coinFiltration (linearGenerator CoinSpace 1) 1 1 1 1 1
    H.measurable H.monotone H.lipschitz H.integrable.coeff
  set v : Vec 1 := EuclideanSpace.single 0 1 with hv
  have key := hall N hN le_rfl (coinWalk 1 N) (isDrivingMartingale_coinWalk one_pos hN) 0
    ⟨le_rfl, zero_le_one⟩ (linSol 1 1 N fun _ => 0) 0 (fun _ => 0)
    (linSol_inSN _ _ zero_le_one _ _ memL2At_zero) (Sources.zero_admissible _ _ _ _)
    memL2At_zero (linSol_solvesLambda _ _ _ _ _ _)
    (driftTuple 1 N v) (linearGenerator CoinSpace 1) (driftSources 1 1 N v) (fun _ => 0)
    (driftTuple_inSN _ _ _ _ _ _) H.measurable H.integrable.coeff
    (driftSources_admissible _ _ _ _ _) memL2At_zero
    (driftTuple_solvesLambda _ one_pos hN _ _ _)
  -- at `λ₀ = 0` every term of the right side vanishes
  simp only [meanSq, sub_self, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, lintegral_const, measure_univ, mul_one, smul_zero, Sources.zero_η, add_zero,
    driftSources_η, Sources.zero_γ, driftSources_γ, zero_mul, Sources.zero_φ, zero_sub, smul_neg,
    zero_smul, neg_zero, Sources.zero_ψ, driftSources_ψ, Finset.sum_const_zero, mul_zero,
    nonpos_iff_eq_zero] at key
  have hY : meanSq coinMeasure (fun ω => (linSol 1 1 N fun _ => 0).Y 0 ω
      - (driftTuple 1 N v).Y 0 ω) = 1 := by
    simp [linSol, meanSq, v, ← ofReal_norm]
  have hle : (1 : ℝ≥0∞) ≤ errorSq coinMeasure 1 N (linSol 1 1 N fun _ => 0) (driftTuple 1 N v) :=
    hY ▸ le_add_right (le_add_right (le_iSup_of_le (0 : Fin (N + 1)) (le_add_left le_rfl)))
  rw [key] at hle
  exact absurd hle (by simp)

/-- The Bernoulli example of Remark 2.1 (arXiv v3, l. 903–906) read in every dimension with
independent two-valued coordinates, `rmk21_bernoulli_prp`, is false at `d = 2`. On two coins
with `T = N = 1` (a complete space, a right-continuous filtration containing the null sets), the
walk `W_1 = (ε₁, ε₂)` of the two signs is a driving martingale whose coordinates take two values,
with increment independent of `W_0`, the filtration is generated by `W`, the trivial σ-algebra
and the null sets, and `U_1 = ε₁ ε₂` is not `Z_0 ΔW_0` for any `𝓕_0`-measurable `Z_0`. It says
nothing against the scalar example (`rmk21_bernoulli_prp_dim_one`) or against the claim that
the representation property gives `M = 0` (`rmk21_prp_M_zero`). -/
theorem rmk21_bernoulli_prp : ¬ PaperSpec.rmk21_bernoulli_prp := fun h =>
  twoCoins_not_representable (h 1 2 one_pos two_pos 1 one_pos 1 le_rfl TwoCoins _ twoCoins
    inferInstance twoCoinsFiltration twoCoinsWalk isDrivingMartingale_twoCoinsWalk
    twoCoinsWalk_increment_values twoCoinsWalk_increment_indep twoCoinsFiltration_generated
    twoCoinsProd twoCoinsProd_adaptedL2 isGridMartingale_twoCoinsProd)

/-- Remark 2.1 (arXiv v3, l. 888–896), `rmk21_no_prp`: on two coins with `T = N = 1` and
`m = 1`, `d = 2` (a complete space, a right-continuous filtration containing the null sets), the
martingale `U_1 = ε₁ ε₂` has no representation `ΔU_0 = Z_0 ΔW_0` by the driving martingale
`W_1 = (ε₁, ε₂)`. -/
theorem rmk21_no_prp : PaperSpec.rmk21_no_prp :=
  ⟨1, 2, one_pos, two_pos, 1, one_pos, 1, le_rfl, TwoCoins, _, twoCoins, inferInstance,
    twoCoinsFiltration, twoCoinsWalk, isDrivingMartingale_twoCoinsWalk, twoCoinsProd,
    twoCoinsProd_adaptedL2, isGridMartingale_twoCoinsProd, twoCoins_not_representable⟩

/-- Lemma 2.3 of arXiv v3 (Lemma 2.6 of the journal version): the system (2.3) with `λ = 0`
has a solution in `𝒮_N`, given by the Riccati ansatz `Y_i = P_i X_i + p_i`
(`LinearScheme.sol`). -/
theorem linear_existence : PaperSpec.linear_existence := by
  intro n m d _ _ _ T hT Ω m0 P _ 𝓕 β₁ β₂ hβ₁ hβ₂ G _ ξ₀ hξ N hN W hW s hs gen
  exact ⟨LinearScheme.sol P 𝓕 T N G β₁ β₂ ξ₀ s W,
    LinearScheme.sol_inSN hT hN hW hs hξ, LinearScheme.sol_solvesLambda hT.le hβ₁ hβ₂ gen⟩

end MVFBSDE.Acceptance
