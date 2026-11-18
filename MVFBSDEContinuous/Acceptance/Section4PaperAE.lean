/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4PaperAE
import MVFBSDEContinuous.Bridges.HorizonM2Weak
import MVFBSDEContinuous.Acceptance.Section4Paper
import MVFBSDEContinuous.Acceptance.AppendixA3Paper

/-!
# Section 4 and Lemma A.3 for the solution class `PaperSolutionAE`

The statements `<name>_paperAE` of `MVFBSDEContinuous.PaperSpec.Section4PaperAE`, each from the
statement `<name>_paper` applied to the solution `(X, Y, Z')` in `PaperSolution` of
`PaperSolutionAE.exists_paperSolution`, where `Z'` is equal to `Z` `dt ⊗ dP`-almost everywhere
on `[0, T]` (`invariant_of_aeEqOn` carries `ERR_π`, `ERR`, `R_π` and `Z̄_i` back to `Z`), with a
witness `<name>_paperAE_hypotheses` for each.

For the rate claim of Remark 4.1, the decoupling hypothesis `Z_t = 𝒱(t, X_t, ℙ_{X_t})` at every
`t ∈ [0, T]` makes `Z_t` square integrable at every time (`memLp_of_decoupling`), so `Z'_t = Z_t`
at every `t ∈ [0, T]` and the hypothesis holds for `Z'` as stated.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

/-- Proposition 4.1 (Proposition 4.2 of the journal version) for solutions in `PaperSolutionAE`,
with adapted coefficients. -/
theorem time_error_adapted_paperAE : PaperSpec.time_error_adapted_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨hEG, -, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨C, hC, N₀, hb⟩ := time_error_adapted_paper n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂
    L hH hAd hσ ρ hρ X Y Z' hsol'
  refine ⟨C, hC, N₀, fun N hN hN₀ u hu => ?_⟩
  simpa only [hEG, hR] using hb N hN hN₀ u hu

/-- Theorem 4.2 (Theorem 4.3 of the journal version), without the bound of `ℰ_π` by `ERR`, for
solutions in `PaperSolutionAE`, with adapted coefficients. -/
theorem a_posterior_conts_adapted_paperAE : PaperSpec.a_posterior_conts_adapted_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨hEG, hEC, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨C, hC, N₀, hb⟩ := a_posterior_conts_adapted_paper n m d hn hm hd T hT Ω P S ξ₀ gen G α
    β₁ β₂ L hH hAd hσ ρ hρ X Y Z' hsol'
  refine ⟨C, hC, N₀, fun N hN hN₀ Xh Yh Zh hu => ?_⟩
  simpa only [hEG, hEC, hR] using hb N hN hN₀ Xh Yh Zh hu

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) for solutions
in `PaperSolutionAE`, with adapted coefficients. -/
theorem efficient_T_adapted_paperAE : PaperSpec.efficient_T_adapted_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨-, hEC, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨C, hC, N₀, hb⟩ := efficient_T_adapted_paper n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂
    L hH hAd hσ ρ hρ X Y Z' hsol'
  refine ⟨C, hC, N₀, fun N hN hN₀ Xh Yh Zh hu => ?_⟩
  simpa only [hEC, hR] using hb N hN hN₀ Xh Yh Zh hu

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), with `ERR_π`,
for solutions in `PaperSolutionAE`, with adapted coefficients. -/
theorem reliable_T_errGrid_adapted_paperAE : PaperSpec.reliable_T_errGrid_adapted_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨hEG, -, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨C, hC, N₀, hb⟩ := reliable_T_errGrid_adapted_paper n m d hn hm hd T hT Ω P S ξ₀ gen G
    α β₁ β₂ L hH hAd hσ ρ hρ X Y Z' hsol'
  refine ⟨C, hC, N₀, fun N hN hN₀ Xh Yh Zh hu => ?_⟩
  simpa only [hEG, hR] using hb N hN hN₀ Xh Yh Zh hu

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version) for solutions in
`PaperSolutionAE`, with adapted coefficients. -/
theorem a_posterior_conts_errGrid_adapted_paperAE :
    PaperSpec.a_posterior_conts_errGrid_adapted_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨hEG, -, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨C, hC, N₀, hb⟩ := a_posterior_conts_errGrid_adapted_paper n m d hn hm hd T hT Ω P S ξ₀
    gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z' hsol'
  refine ⟨C, hC, N₀, fun N hN hN₀ Xh Yh Zh hu => ?_⟩
  simpa only [hEG, hR] using hb N hN hN₀ Xh Yh Zh hu

/-- Corollary 4.3 (Corollary 4.5 of the journal version) for solutions in `PaperSolutionAE`, with
adapted coefficients. -/
theorem deep_bsde_adapted_paperAE : PaperSpec.deep_bsde_adapted_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ 𝒴 𝒵 hadm hlin X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨-, hEC, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨C, hC, N₀, hb⟩ := deep_bsde_adapted_paper n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH hAd hσ ρ hρ 𝒴 𝒵 hadm hlin X Y Z' hsol'
  refine ⟨C, hC, N₀, fun N hN hN₀ c hc => ?_⟩
  simpa only [hEC, hR] using hb N hN hN₀ c hc

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, for solutions
in `PaperSolutionAE`, with adapted coefficients. -/
theorem rmk43_loss_adapted_paperAE : PaperSpec.rmk43_loss_adapted_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ 𝒴 𝒵 hadm hlin X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨-, -, hR, hzb⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨C, hC, N₀, hb⟩ := rmk43_loss_adapted_paper n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH hAd hσ ρ hρ 𝒴 𝒵 hadm hlin X Y Z' hsol'
  refine ⟨C, hC, N₀, fun N hN hN₀ => ?_⟩
  have hq : ∀ (c : Trial n m d N) (i : Fin N),
      meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW N) c i ω - zBar P S.filtration T N Z' i ω)
        = meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW N) c i ω
          - zBar P S.filtration T N Z i ω) := fun c i =>
    meanSq_sub_congr_ae (U := deepZ P T N ξ₀ gen (S.gridW N) c i) (hzb N i)
  simpa only [hR, hq] using hb N hN hN₀

/-- Remark 4.1, the vanishing of the path regularity, for solutions in `PaperSolutionAE`, with
adapted coefficients. -/
theorem rmkR_vanishing_paperAE : PaperSpec.rmkR_vanishing_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨-, -, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  simpa only [hR] using rmkR_vanishing_paper n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd
    hσ ρ hρ X Y Z' hsol'

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 for solutions in
`PaperSolutionAE`, with adapted coefficients. -/
theorem time_error_constant_dependence_adapted_paperAE :
    PaperSpec.time_error_constant_dependence_adapted_paperAE := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := time_error_constant_dependence_adapted_paper T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨hEG, -, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨N₀, hb⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH hAd hσ ρ hρ X Y Z' hsol'
  refine ⟨N₀, fun N hN hN₀ u hu => ?_⟩
  simpa only [hEG, hR] using hb N hN hN₀ u hu

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 for solutions in
`PaperSolutionAE`, with adapted coefficients. -/
theorem a_posterior_conts_constant_dependence_adapted_paperAE :
    PaperSpec.a_posterior_conts_constant_dependence_adapted_paperAE := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ :=
    a_posterior_conts_constant_dependence_adapted_paper T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨hEG, hEC, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨N₀, hb⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH hAd hσ ρ hρ X Y Z' hsol'
  refine ⟨N₀, fun N hN hN₀ Xh Yh Zh hu => ?_⟩
  simpa only [hEG, hEC, hR] using hb N hN hN₀ Xh Yh Zh hu

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 for solutions in
`PaperSolutionAE`, with adapted coefficients. -/
theorem deep_bsde_constant_dependence_adapted_paperAE :
    PaperSpec.deep_bsde_constant_dependence_adapted_paperAE := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := deep_bsde_constant_dependence_adapted_paper T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH hAd hσ ρ hρ 𝒴 𝒵 hadm hlin X Y Z hsol
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨-, hEC, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨N₀, hb⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH hAd hσ ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z' hsol'
  refine ⟨N₀, fun N hN hN₀ c hc => ?_⟩
  simpa only [hEC, hR] using hb N hN hN₀ c hc

/-- Remark 4.1, the rate under decoupling fields, for solutions in `PaperSolutionAE`, with adapted
coefficients. -/
theorem rmkR_rate_decoupling_paperAE : PaperSpec.rmkR_rate_decoupling_paperAE := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol U V hUY hVZ
    hK₁ hK₂
  obtain ⟨Z', hZ, hfix, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨-, -, hR, -⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  obtain ⟨K₂, hK₂'⟩ := hK₂
  have hX2 := (hsol.memLp_X_Y hT hH hρ).1
  have hVZ' : ∀ t ∈ Set.Icc 0 T, Z' t =ᵐ[P] fun ω => V t (X t ω) (law P (X t)) := by
    intro t ht
    have hZ2 : MemLp (Z t) 2 P := memLp_of_decoupling (hX2 t ht)
      (((hsol.Z_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable) (V := V t)
      (K := K₂) (fun x x' μ hμ μ' hμ' => (hK₂' t ht x x' μ hμ μ' hμ').2) (hVZ t ht)
    rw [hfix t ht hZ2]
    exact hVZ t ht
  obtain ⟨C, hC, N₀, hb⟩ := rmkR_rate_decoupling_paper n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂
    L hH hAd hσ ρ hρ X Y Z' hsol' U V hUY hVZ' hK₁ ⟨K₂, hK₂'⟩
  refine ⟨C, hC, N₀, fun N hN hN₀ => ?_⟩
  simpa only [hR] using hb N hN hN₀

/-- Lemma A.3 (the same number in the journal version) for solutions in `PaperSolutionAE`, with
adapted coefficients. -/
theorem a_prior_time_error_adapted_paperAE : PaperSpec.a_prior_time_error_adapted_paperAE := by
  intro n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  obtain ⟨C, hC, h⟩ := a_prior_time_error_adapted_paper n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  refine ⟨C, hC, ?_⟩
  intro d hd Ω _ P _ S ξ₀ gen hH hAd hσ ρ hρ N hN X Y Z hsol u hu
  obtain ⟨Z', hZ, -, hsol'⟩ :=
    hsol.exists_paperSolution hT hH hρ hAd (sigmaMeasurableW2_iff.1 hσ)
  obtain ⟨-, -, hR, hzb⟩ := invariant_of_aeEqOn (X := X) (Y := Y) S.filtration hT.le hZ
  exact PaperSpec.AprioriTimeErrorBound.of_modification (X' := X) (Y' := Y)
    (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl) (hzb N) (hR N)
    (h d hd Ω P S ξ₀ gen hH hAd hσ ρ hρ N hN X Y Z' hsol' u hu)

section Witnesses

/-- The hypotheses of `time_error_adapted_paperAE` hold together at the instance of
`time_error_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in `PaperSolutionAE`. -/
theorem time_error_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
          ((S.restrict 1).gridW N) (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    time_error_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

/-- The hypotheses of `efficient_T_adapted_paperAE` hold together at the instance of
`efficient_T_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in `PaperSolutionAE`.
-/
theorem efficient_T_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    efficient_T_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

/-- The hypotheses of `a_posterior_conts_adapted_paperAE` hold together at the instance of
`a_posterior_conts_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in
`PaperSolutionAE`. -/
theorem a_posterior_conts_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    a_posterior_conts_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

/-- The hypotheses of `reliable_T_errGrid_adapted_paperAE` hold together at the instance of
`reliable_T_errGrid_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in
`PaperSolutionAE`. -/
theorem reliable_T_errGrid_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    reliable_T_errGrid_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

/-- The hypotheses of `a_posterior_conts_errGrid_adapted_paperAE` hold together at the instance of
`a_posterior_conts_errGrid_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in
`PaperSolutionAE`. -/
theorem a_posterior_conts_errGrid_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
          (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z) := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    a_posterior_conts_errGrid_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

/-- The hypotheses of `deep_bsde_adapted_paperAE` hold together at the instance of
`deep_bsde_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in `PaperSolutionAE`. -/
theorem deep_bsde_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5, h6, h7⟩ :=
    deep_bsde_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5, h6.paperSolutionAE, h7⟩

/-- The hypotheses of `rmk43_loss_adapted_paperAE` hold together at the instance of
`rmk43_loss_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in `PaperSolutionAE`. -/
theorem rmk43_loss_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
      (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
        LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
      (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5, h6, h7⟩ :=
    rmk43_loss_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5, h6.paperSolutionAE, h7⟩

/-- The hypotheses of `rmkR_vanishing_paperAE` hold together at the instance of
`rmkR_vanishing_paper_hypotheses`, whose solution in `PaperSolution` is in `PaperSolutionAE`. -/
theorem rmkR_vanishing_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4⟩ :=
    rmkR_vanishing_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4⟩

/-- The hypotheses of `time_error_constant_dependence_adapted_paperAE` hold together at the instance
of `time_error_constant_dependence_adapted_paper_hypotheses`, whose solution in `PaperSolution` is
in `PaperSolutionAE`. -/
theorem time_error_constant_dependence_adapted_paperAE_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
        (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
            ((S.restrict 1).gridW N) (termTuple S 1 N)) := by
  obtain ⟨hk, Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    time_error_constant_dependence_adapted_paper_hypotheses
  exact ⟨hk, Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

/-- The hypotheses of `a_posterior_conts_constant_dependence_adapted_paperAE` hold together at the
instance of `a_posterior_conts_constant_dependence_adapted_paper_hypotheses`, whose solution in
`PaperSolution` is in `PaperSolutionAE`. -/
theorem a_posterior_conts_constant_dependence_adapted_paperAE_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
        (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          InSN0 P (S.restrict 1).filtration 1 N ((S.restrict 1).gridW N)
            (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z)) := by
  obtain ⟨hk, Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    a_posterior_conts_constant_dependence_adapted_paper_hypotheses
  exact ⟨hk, Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

/-- The hypotheses of `deep_bsde_constant_dependence_adapted_paperAE` hold together at the instance
of `deep_bsde_constant_dependence_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in
`PaperSolutionAE`. -/
theorem deep_bsde_constant_dependence_adapted_paperAE_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
        (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
          LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
        (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
        PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) := by
  obtain ⟨hk, Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5, h6, h7⟩ :=
    deep_bsde_constant_dependence_adapted_paper_hypotheses
  exact ⟨hk, Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5, h6.paperSolutionAE, h7⟩

/-- The hypotheses of `rmkR_rate_decoupling_paperAE` hold together at the instance of
`rmkR_rate_decoupling_paper_hypotheses`, whose solution in `PaperSolution` is in `PaperSolutionAE`.
-/
theorem rmkR_rate_decoupling_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 decayInit (linearGenerator Ω 1) 1 1 1 1 1 ∧
      (linearGenerator Ω 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (linearGenerator Ω 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (linearGenerator Ω 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) decayInit (linearGenerator Ω 1) decay decay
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
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4⟩ :=
    rmkR_rate_decoupling_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4⟩

/-- The hypotheses of `a_prior_time_error_adapted_paperAE` hold together at the instance of
`a_prior_time_error_adapted_paper_hypotheses`, whose solution in `PaperSolution` is in
`PaperSolutionAE`. -/
theorem a_prior_time_error_adapted_paperAE_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
          ((S.restrict 1).gridW N) (termTuple S 1 N) := by
  obtain ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3, h4, h5⟩ :=
    a_prior_time_error_adapted_paper_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, ha, hσ, h2, h3.paperSolutionAE, h4, h5⟩

end Witnesses

end Acceptance

end MVFBSDE
