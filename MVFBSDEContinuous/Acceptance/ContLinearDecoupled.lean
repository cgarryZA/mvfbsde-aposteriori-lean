/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContLinearM2
import MVFBSDEContinuous.Acceptance.ContItoIntegral
import MVFBSDEContinuous.Acceptance.ContStep
import MVFBSDEContinuous.PaperSpec.ContLinearCaseOne

/-!
# The decoupled base case of the continuation method

`linear_fbsde_solvable_decoupled`: the interpolated system at `λ = 0` with `β₁ = 0`,
`dX = φ dt + ψ dW`, `X_0 = ξ₀`, `-dY = (β₂ G X + γ) dt - Z dW`, `Y_T = G X_T + η`, has a solution in
`ℳ²` for every `ξ₀ ∈ L²(𝓕_0)` and admissible sources. Its driver does not depend on `(Y, Z)`, so
the solution is explicit: `X_t = ξ₀ + ∫_0^t φ ds + ∫_0^t ψ dW`; with
`R = G X_T + η + ∫_0^T (β₂ G X + γ) ds ∈ L²(𝓕_T)` and its representation
`R = 𝔼[R | 𝓕_0] + ∫_0^T Z dW` (`martingale_representation_cited`), the process
`Y_t = 𝔼[R | 𝓕_0] + ∫_0^t Z dW - ∫_0^t (β₂ G X + γ) ds` solves the backward equation.

* `linear_fbsde_solvable_decoupled`: the decoupled base case.
* `fbsde_exists_M2_rankN`: existence for (1.1) in the second case of (H.1)(1) (`0 < α`,
  `0 < β₂`, `G` of rank `n`), with `cont_step`.
* `fbsde_exists_M2_of_linear`, `fbsde_exists_M2_of_caseOne`: existence for (1.1) under (H.1)
  follows from the base case `linear_fbsde_solvable`, and already from its first-case instances
  `linear_fbsde_solvable_caseOne` (the other constants are covered by the second case).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {𝓕 : Filtration ℝ m0}

/-- The difference of two processes in `ℳ²` lies in `ℳ²`. -/
lemma _root_.MVFBSDE.InM2.sub' {k : ℕ} {U V : ℝ → Ω → Vec k} (hU : InM2 P 𝓕 T U)
    (hV : InM2 P 𝓕 T V) :
    InM2 P 𝓕 T fun t ω => U t ω - V t ω := by
  have h := hU.add' (hV.clm (-ContinuousLinearMap.id ℝ (Vec k)))
  simpa [sub_eq_add_neg] using h

end ContStep

set_option maxHeartbeats 1000000 in
-- one context carries the explicit solution and its two equations
/-- **The decoupled base case of the continuation method.** For a matrix `G` and `β₂ ≥ 0`, the
interpolated system at `λ = 0` with `β₁ = 0` has a solution in `ℳ²` for every initial value in
`L²(𝓕_0)` and every admissible source. -/
theorem linear_fbsde_solvable_decoupled : PaperSpec.linear_fbsde_solvable_decoupled := by
  intro n m d hn hm hd T hT G β₂ hβ₂ Ω _ P _ S gen ξ₀ src hξ₀ hsrc
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  obtain ⟨J, hJ, hJi⟩ := itoIntegral_exists_on n d T hT Ω P S src.ψ hsrc.ψ
  set X : ℝ → Ω → Vec n := fun t ω => ξ₀ ω + (∫ s in Set.Icc 0 t, src.φ s ω) + J t ω with hXdef
  have hX : InM2 P S.filtration T X :=
    ((ContStep.inM2_const_time hξ₀).add' (ContStep.inM2_setIntegral S hT.le hsrc.φ)).add' hJ
  set h : ℝ → Ω → Vec m := fun s ω => β₂ • G' (X s ω) + src.γ s ω with hhdef
  have hh : InM2 P S.filtration T h := (hX.clm (β₂ • G')).add' hsrc.γ
  have hXT : MemLp (X T) 2 P :=
    (hξ₀.2.add (memLp_setIntegral_of_memLp_prod hT.le hsrc.φ.memLp_prod)).add
      (S.memLp_of_isMatItoIntegralAt hT hsrc.ψ hTI (hJi T hTI))
  set R : Ω → Vec m := fun ω => G' (X T ω) + src.η ω + ∫ s in Set.Icc 0 T, h s ω with hRdef
  have hR : MemL2At P (S.filtration T) R :=
    ⟨((G'.continuous.comp_stronglyMeasurable (hX.adapted T hTI)).add hsrc.η.1).add
      (ContStep.stronglyMeasurable_setIntegral_of_inM2 S hh hTI),
      ((G'.comp_memLp' hXT).add hsrc.η.2).add
        (memLp_setIntegral_of_memLp_prod hT.le hh.memLp_prod)⟩
  obtain ⟨Z, hZ, JR, hJR, hRe⟩ := martingale_representation_cited m d hm hd T hT Ω P S R hR
  obtain ⟨K, hK, hKi⟩ := itoIntegral_exists_on m d T hT Ω P S Z hZ
  set c : Ω → Vec m := P[R | S.filtration 0] with hcdef
  have hc : MemL2At P (S.filtration 0) c := ⟨stronglyMeasurable_condExp, hR.2.condExp one_le_two⟩
  set Y : ℝ → Ω → Vec m := fun t ω => c ω + K t ω - ∫ s in Set.Icc 0 t, h s ω with hYdef
  have hY : InM2 P S.filtration T Y :=
    ((ContStep.inM2_const_time hc).add' hK).sub' (ContStep.inM2_setIntegral S hT.le hh)
  have cb : ∀ ω s θ μ, (gen.interp G 0 β₂ 0 src).b ω s θ μ = src.φ s ω := by
    intro ω s θ μ
    simp [Generator.interp]
  have cσ : ∀ ω s θ μ, (gen.interp G 0 β₂ 0 src).σ ω s θ μ = src.ψ s ω := by
    intro ω s θ μ
    simp [Generator.interp]
  have cf : ∀ ω s θ μ, (gen.interp G 0 β₂ 0 src).f ω s θ μ = β₂ • G' θ.x + src.γ s ω := by
    intro ω s θ μ
    simp [Generator.interp, G']
  have cg : ∀ ω x ν, (gen.interp G 0 β₂ 0 src).g ω x ν = G' x + src.η ω := by
    intro ω x ν
    simp [Generator.interp, G']
  have hKT : K T =ᵐ[P] JR := S.isMatItoIntegralAt_unique hT hZ hTI (hKi T hTI) hJR
  have hint : ∀ᵐ ω ∂P, IntegrableOn (fun s => h s ω) (Set.Icc 0 T) :=
    LevyStochCalc.Ito.FiniteHorizon.ae_integrableOn_of_memLp hh.memLp_prod
  refine ⟨X, Y, Z, ?_⟩
  change PaperSolutionAE S ξ₀ (gen.interp G 0 β₂ 0 src) X Y Z
  refine ⟨hX, hY, hZ, ⟨src.ψ, hsrc.ψ, Eventually.of_forall fun ω =>
    Eventually.of_forall fun s => (cσ _ _ _ _).symm⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [LevyStochCalc.Ito.FiniteHorizon.ae_integrableOn_of_memLp
      hsrc.φ.memLp_prod] with ω hω
    simp only [cb]
    exact hω
  · filter_upwards [hint] with ω hω
    simp only [cf, tripleProcess, Triple.x_mk]
    exact hω
  · intro t ht
    refine ⟨J t, ?_, Eventually.of_forall fun ω => ?_⟩
    · simp only [cσ]
      exact hJi t ht
    · simp only [cb]
      rfl
  · intro t ht
    refine ⟨K T, K t, hKi T hTI, hKi t ht, ?_⟩
    filter_upwards [hKT, hRe, hint] with ω e1 e2 e3
    simp only [cg, cf, tripleProcess, Triple.x_mk]
    have hsplit : ∫ s in Set.Icc t T, h s ω
        = (∫ s in Set.Icc 0 T, h s ω) - ∫ s in Set.Icc 0 t, h s ω := by
      have h1 := setIntegral_Icc_sub_eq e3 ht
      rw [setIntegral_Icc_eq_intervalIntegral ht.1]
      rw [sub_eq_iff_eq_add] at h1
      rw [h1]
      abel
    have hR' : G' (X T ω) + src.η ω + ∫ s in Set.Icc 0 T, h s ω = c ω + K T ω := by
      rw [e1]
      exact e2
    have key : G' (X T ω) + src.η ω = c ω + K T ω - ∫ s in Set.Icc 0 T, h s ω := by
      rw [← hR']
      abel
    have hs' : (∫ s in Set.Icc t T, β₂ • G' (X s ω) + src.γ s ω) = ∫ s in Set.Icc t T, h s ω :=
      rfl
    rw [hs', hsplit, key]
    simp only [Y]
    abel

/-- **Existence for (1.1) in the second case of (H.1)(1)** (`0 < α`, `0 < β₂`, `G` of rank
`n`), under the hypotheses of `fbsde_exists_M2`. -/
theorem fbsde_exists_M2_rankN : PaperSpec.fbsde_exists_M2_rankN :=
  fbsde_exists_M2_rankN_of_decoupled linear_fbsde_solvable_decoupled ContStep.cont_step

/-- Existence for (1.1) under (H.1), with the hypotheses of `fbsde_exists_M2`, follows from the
base case `linear_fbsde_solvable`. -/
theorem fbsde_exists_M2_of_linear (hbase : PaperSpec.linear_fbsde_solvable) :
    PaperSpec.fbsde_exists_M2 :=
  fbsde_exists_M2_of hbase ContStep.cont_step

/-- **Existence for (1.1) from the base case of the first case of (H.1)(1).** The constants of
(H.1)(1) satisfy either `0 < α`, `0 < β₂` and `rank G = n`, where the decoupled base case
applies, or `0 < β₁` and `rank G = m`; so the base case `linear_fbsde_solvable_caseOne` gives
existence for (1.1) under the hypotheses of `fbsde_exists_M2`. -/
theorem fbsde_exists_M2_of_caseOne (hbase : PaperSpec.linear_fbsde_solvable_caseOne) :
    PaperSpec.fbsde_exists_M2 := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσm hbm hfm hb0 hσ0 hf0
  have hc := hH.monotone.constants
  by_cases h2 : 0 < α ∧ 0 < β₂ ∧ G.rank = n
  · exact fbsde_exists_M2_rankN n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L h2.1 h2.2.1
      h2.2.2 hH hAd hσm hbm hfm hb0 hσ0 hf0
  · have h1 : 0 < β₁ ∧ G.rank = m := by
      rcases lt_trichotomy m n with hmn | hmn | hmn
      · exact ⟨hc.beta₁_pos_of_lt hmn, by rw [hc.rank, min_eq_left hmn.le]⟩
      · subst hmn
        refine ⟨?_, by rw [hc.rank, min_self]⟩
        by_contra hb
        have hb0' : β₁ = 0 := le_antisymm (not_lt.1 hb) hc.beta₁_nonneg
        have hα : 0 < α := by linarith [hc.alpha_add_beta₁_pos]
        have hβ : 0 < β₂ := by linarith [hc.beta₁_add_beta₂_pos]
        exact h2 ⟨hα, hβ, by rw [hc.rank, min_self]⟩
      · exact absurd ⟨hc.alpha_pos_of_gt hmn, hc.beta₂_pos_of_gt hmn,
          by rw [hc.rank, min_eq_right hmn.le]⟩ h2
    have hH0 : AssumptionH1 P S.filtration T 0 gen G α β₁ β₂ L :=
      ⟨hH.measurable, hH.monotone, hH.lipschitz, ⟨memL2At_zero, hH.integrable.coeff⟩⟩
    exact exists_of_base_step ContStep.cont_step hn hm hd hT hH0 hAd hσm hbm hfm hb0 hσ0 hf0
      (fun ξ src hξ hsrc => hbase n m d hn hm hd T hT G α β₁ β₂ hc h1.1 h1.2 Ω P S gen ξ src
        hξ hsrc) hH.integrable.init

end Acceptance

end MVFBSDE
