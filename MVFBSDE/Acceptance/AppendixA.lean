/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.ODE.DiscreteGronwall
import MVFBSDE.PaperSpec.AppendixA
import MVFBSDE.Examples.Solutions
import MVFBSDE.AprioriTheorem

/-!
# Proofs of the statements of Appendix A

Each theorem has exactly a proposition of `MVFBSDE.PaperSpec` as its type. A theorem named
`<name>_hypotheses` is a witness: it shows that the hypotheses of `PaperSpec.<name>` hold
together at one instance.

The instances of Lemma A.2 are on the coin space (`coinMeasure`, `coinFiltration`) with `T = 1`
and `n = m = d = 1`: both generators are the linear generator (`linearGenerator`, `G = I_1`,
`α = β₁ = β₂ = L = 1`); for every `N ≥ 1` and every `λ₀ ∈ [0, 1]` the driver is the coin walk
`W = coinWalk 1 N`, the first solution is `u = linSol 1 1 N coinInit` (zero sources, initial
value `coinInit`, not almost surely zero), the second `v = walkTuple 1 N = (W, W, I_1, 0)`
(sources `walkSources`, initial value `W_0`), and `ε₁ = ε₂ = ε₃ = 1`.
-/

namespace MVFBSDE.Acceptance

open Finset MeasureTheory

theorem lemma_gronwall : PaperSpec.lemma_gronwall := by
  intro y g c _ hg hc hy n k hk
  obtain ⟨-, hkn⟩ := mem_Icc.mp hk
  set S : ℕ → ℝ := fun m => c + ∑ j ∈ range m, g j * y j with hS
  have hstep : ∀ m ≥ 0, S (m + 1) ≤ (1 + g m) * S m + 0 := by
    intro m _
    have := mul_le_mul_of_nonneg_left (hy m) (hg m)
    simp only [hS, sum_range_succ]
    nlinarith
  have hSk : S k ≤ c * Real.exp (∑ j ∈ range k, g j) := by
    have h := discrete_gronwall (u := S) (c := g) (b := fun _ => 0) (n₀ := 0)
      (by simpa [hS] using hc) hstep (fun m _ => hg m) (fun _ _ => le_rfl) (Nat.zero_le k)
    simpa [hS, ← range_eq_Ico] using h
  have hsum : ∑ j ∈ range k, g j ≤ ∑ j ∈ range n, g j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hkn) (fun j _ _ => hg j)
  calc y k ≤ S k := hy k
    _ ≤ c * Real.exp (∑ j ∈ range k, g j) := hSk
    _ ≤ c * Real.exp (∑ j ∈ range n, g j) := by gcongr

/-- The hypotheses of Lemma A.1 hold at `y n = 2 ^ n`, `g n = 1`, `c = 1`, with equality in
the recursive bound at every `n`. -/
theorem lemma_gronwall_hypotheses :
    (∀ n, (0 : ℝ) ≤ 2 ^ n) ∧ (∀ _ : ℕ, (0 : ℝ) ≤ 1) ∧ (0 : ℝ) ≤ 1 ∧
      (∀ n, (2 : ℝ) ^ n ≤ 1 + ∑ k ∈ range n, (1 : ℝ) * 2 ^ k) := by
  refine ⟨fun n => by positivity, fun _ => zero_le_one, zero_le_one, fun n => ?_⟩
  have h : ∀ m, 1 + ∑ k ∈ range m, (1 : ℝ) * 2 ^ k = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ← add_assoc, ih, pow_succ]; ring
  exact (h n).ge

/-- The hypotheses of Lemma A.2, `lemma_stab_a_priori_exp_uniform`, which sit under its `∃ C`,
hold together on the coin space with `T = 1` and `α = 1`: the linear generator satisfies (H.1)
with `coinInit` and is also the second generator; and for every `N ≥ 1` and `λ₀ ∈ [0, 1]`: the
zero sources and `walkSources`, the initial values `coinInit` and `W_0`, the coin walk, `linSol`
and `walkTuple` solving (2.3) with these data, and `ε₁ = ε₂ = ε₃ = 1`. -/
theorem lemma_stab_a_priori_exp_uniform_hypotheses :
    IsProbabilityMeasure coinMeasure ∧ (0 : ℝ) < 1 ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        (0 : Sources CoinSpace 1 1 1 N).Admissible coinMeasure coinFiltration 1 N ∧
        (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N ∧
        MemL2At coinMeasure (coinFiltration 0) coinInit ∧
        MemL2At coinMeasure (coinFiltration 0) (coinWalk 1 N 0) ∧
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
        SolvesLambda coinMeasure 1 N 1 1 1 lam coinInit (linearGenerator CoinSpace 1) 0
          (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0) (linearGenerator CoinSpace 1)
          (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N) ∧
        (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := by
  have h := coin_assumptionH1
  refine ⟨inferInstance, one_pos, h, h.measurable, h.integrable.coeff, fun N hN lam _ => ?_⟩
  exact ⟨Sources.zero_admissible _ _ _ _, walkSources_admissible one_pos hN,
    memL2At_coinInit, memL2At_coinWalk_zero one_pos hN, isDrivingMartingale_coinWalk one_pos hN,
    (coin_linSol_lambda N lam).1, (coin_linSol_lambda N lam).2,
    (coin_walkTuple_lambda hN lam).1, (coin_walkTuple_lambda hN lam).2, one_pos, one_pos,
    one_pos⟩

/-- The hypotheses of Lemma A.2 with both generators adapted,
`lemma_stab_a_priori_exp_adapted_uniform`, which sit under its `∃ C`, hold together at the
instance of `lemma_stab_a_priori_exp_uniform_hypotheses`. -/
theorem lemma_stab_a_priori_exp_adapted_uniform_hypotheses :
    IsProbabilityMeasure coinMeasure ∧ (0 : ℝ) < 1 ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      CoeffIntegrability coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1) ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        (0 : Sources CoinSpace 1 1 1 N).Admissible coinMeasure coinFiltration 1 N ∧
        (walkSources 1 N).Admissible coinMeasure coinFiltration 1 N ∧
        MemL2At coinMeasure (coinFiltration 0) coinInit ∧
        MemL2At coinMeasure (coinFiltration 0) (coinWalk 1 N 0) ∧
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
        SolvesLambda coinMeasure 1 N 1 1 1 lam coinInit (linearGenerator CoinSpace 1) 0
          (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0) (linearGenerator CoinSpace 1)
          (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N) ∧
        (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := by
  obtain ⟨hP, hT, h1, h2, h3, h⟩ := lemma_stab_a_priori_exp_uniform_hypotheses
  exact ⟨hP, hT, h1, h2, h3, linearGenerator_isAdapted coinFiltration 1,
    linearGenerator_isAdapted coinFiltration 1, h⟩

/-- Lemma A.2 with both generators adapted: the constant `aprioriConstant G β₁ β₂ L`, which
depends only on `G, β₁, β₂, L`, satisfies the estimate for every instance of the hypotheses. -/
theorem lemma_stab_a_priori_exp_adapted_uniform :
    PaperSpec.lemma_stab_a_priori_exp_adapted_uniform := by
  intro n m G β₁ β₂ L
  refine ⟨aprioriConstant G β₁ β₂ L, aprioriConstant_pos G β₁ β₂ L, ?_⟩
  intro Ω m0 P _ 𝓕 T hT d gen gen' ξ₀ ξ₀' α hH _ _ had had' N hN lam hlam s s' hs hs' hξ hξ'
    W hW u v hu husol hv hvsol ε₁ ε₂ ε₃ h₁ h₂ h₃
  exact stabAprioriEstimate_of_adapted hT hH had had' hN hlam hs hs' hξ hξ' hW hu husol hv hvsol
    h₁ h₂ h₃

end MVFBSDE.Acceptance
