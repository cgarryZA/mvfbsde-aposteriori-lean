/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.WassersteinBorel
import MVFBSDEContinuous.PaperSpec.AppendixA3

/-!
# The statements of Section 4 for solutions in the paper's class

A solution of (1.1) in the paper's class (`SolvesMVFBSDEM2`), for a generator whose diffusion has
the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`) and adapted
coefficients, has modifications `X'`, `Y'` of `X`, `Y` on `[0, T]` and a version `Z'` of `Z`
that solve `SolvesMVFBSDE`. The quantities of Section 4 read `X` and `Y` only through their laws
at fixed times of `[0, T]` and `Z` only through its `dt ⊗ dP`-class, so they do not change, and
the statements of Section 4 posed for `SolvesMVFBSDE` hold for solutions in the paper's class.

* `errCont_congr_modification`: `ERR` is unchanged when `X` and `Y` are replaced by
  modifications on `[0, T]`.
* `SolvesMVFBSDEM2.exists_solvesMVFBSDE_invariant_w2`: the modification, with the invariance of
  `Y_0`, `ERR_π`, `ERR`, `R_π` and `Z̄_i`.
* `PaperSpec.<name>.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2` for the statements
  `a_posterior_conts_adapted`, `efficient_T_adapted`, `reliable_T_errGrid_adapted`,
  `deep_bsde_adapted`, `rmk43_loss_adapted`, `rmkR_vanishing` (with adapted coefficients) and
  the three statements of Remark 3.1 for Section 4 with adapted coefficients.
* `PaperSpec.AprioriTimeErrorBound.of_modification` and
  `PaperSpec.a_prior_time_error_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2`: the same
  for Lemma A.3 with adapted coefficients.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

section Invariance

variable {P : Measure Ω} {T : ℝ}
variable {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- `ERR` is unchanged when `X` and `Y` are replaced by modifications on `[0, T]`. -/
lemma errCont_congr_modification (hT : 0 ≤ T) {N : ℕ}
    (hX : ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) (hY : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t)
    (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) :
    errCont P T N X' Y' Z Xh Yh Zh = errCont P T N X Y Z Xh Yh Zh := by
  unfold errCont
  congr 1
  refine iSup_congr fun i => iSup_congr fun t => iSup_congr fun ht => ?_
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have h0 : gridTime T N i ∈ Set.Icc 0 T := gridTime_mem_Icc hT hN i.2.le
  have h1 : gridTime T N (i + 1) ∈ Set.Icc 0 T := gridTime_mem_Icc hT hN i.2
  have htI : t ∈ Set.Icc 0 T := ⟨h0.1.trans ht.1, ht.2.trans h1.2⟩
  unfold meanSq
  congr 1
  · exact lintegral_congr_ae ((hX t htI).mono fun ω hω => by simp only [hω])
  · exact lintegral_congr_ae ((hY t htI).mono fun ω hω => by simp only [hω])

/-- `𝔼|U - V'|² = 𝔼|U - V|²` when `V' = V` almost surely. -/
lemma meanSq_sub_congr_ae {E : Type*} [NormedAddCommGroup E] {U V V' : Ω → E}
    (h : V' =ᵐ[P] V) : meanSq P (fun ω => U ω - V' ω) = meanSq P (fun ω => U ω - V ω) :=
  lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])

end Invariance

section Transfer

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A solution `(X, Y, Z)` of (1.1) in the paper's class, under (H.1), (H.2),
`Generator.IsAdapted` and `Generator.IsJointlyMeasurableLawσW2`, has modifications `X'`, `Y'` of
`X`, `Y` and a version `Z'` of `Z` such that `(X', Y', Z')` solves `SolvesMVFBSDE`, with
`Y'_0 = Y_0` almost surely and the same `ERR_π`, `ERR`, `R_π` and `Z̄_i`. -/
theorem SolvesMVFBSDEM2.exists_solvesMVFBSDE_invariant_w2
    {S : BrownianSetting P d} {T : ℝ} (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hAd : gen.IsAdapted S.filtration T)
    (hjoint : gen.IsJointlyMeasurableLawσW2 T)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X' Y' Z' ∧ Y' 0 =ᵐ[P] Y 0 ∧
      (∀ N : ℕ, 1 ≤ N → ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
        (Zh : Fin N → Ω → Mat m d),
        errGrid P S.filtration T N X' Y' Z' Xh Yh Zh = errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
      (∀ (N : ℕ) (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
        (Zh : Fin N → Ω → Mat m d),
        errCont P T N X' Y' Z' Xh Yh Zh = errCont P T N X Y Z Xh Yh Zh) ∧
      (∀ N : ℕ, pathRegularity P S.filtration T N X' Y' Z'
        = pathRegularity P S.filtration T N X Y Z) ∧
      (∀ (N : ℕ) (i : Fin N), zBar P S.filtration T N Z' i =ᵐ[P] zBar P S.filtration T N Z i) := by
  obtain ⟨X', Y', Z', hX, hY, hZ, hs⟩ :=
    h.exists_modification_solvesMVFBSDE_of_isAdapted_w2 hT hH hρ hAd hjoint
  refine ⟨X', Y', Z', hs, hY 0 ⟨le_rfl, hT.le⟩, fun N hN Xh Yh Zh => ?_,
    fun N Xh Yh Zh => ?_, fun N => ?_, fun N i => zBar_congr_ae _ hT.le hZ i⟩
  · rw [errGrid_congr_modification _ hT.le hN hX hY, errGrid_congr _ hT.le hZ]
  · rw [errCont_congr_modification hT.le hX hY, errCont_congr hT.le hZ]
  · rw [pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ]

end Transfer

namespace PaperSpec

/-- Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, without the bound of
`ℰ_π` by `ERR`, as `a_posterior_conts_adapted` states it, holds for every solution of (1.1) in the
paper's class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem a_posterior_conts_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : a_posterior_conts_adapted) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEG N h1, hEC N, hR N] at this
  exact this

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients, as `efficient_T_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem efficient_T_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2 (H : efficient_T_adapted) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh))
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEC N, hR N] at this
  exact this

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), with `ERR_π` and
adapted coefficients, as `reliable_T_errGrid_adapted` states it, holds for every solution of (1.1)
in the paper's class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem reliable_T_errGrid_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : reliable_T_errGrid_adapted) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEG N h1, hR N] at this
  exact this

/-- Corollary 4.3 (Corollary 4.5 of the journal version) with adapted coefficients, as
`deep_bsde_adapted` states it, holds for every solution of (1.1) in the paper's class, for
generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem deep_bsde_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2 (H : deep_bsde_adapted) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW T N) c)
            (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW T N) c)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ 𝒴 𝒵 hadm
    hlin X' Y' Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 c hc => ?_⟩
  have := hN N h1 h2 c hc
  simp only [hEC N, hR N] at this
  exact this

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, with adapted
coefficients, as `rmk43_loss_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem rmk43_loss_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2 (H : rmk43_loss_adapted) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), terminalLoss P T N ξ₀ gen (S.gridW T N) c) =
          (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW T N) (deepTuple P T N ξ₀ gen (S.gridW T N) c)) ∧
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW T N) (deepTuple P T N ξ₀ gen (S.gridW T N) c))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
                (meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c 0 ω - Y 0 ω)
                  + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW T N) c i ω
                      - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N)))
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ 𝒴 𝒵 hadm
    hlin X' Y' Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 => ?_⟩
  have := hN N h1 h2
  have hq : ∀ c : Trial n m d N,
      meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c 0 ω - Y' 0 ω)
        + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW T N) c i ω
          - zBar P S.filtration T N Z' i ω) * ENNReal.ofReal (stepSize T N)
      = meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW T N) c 0 ω - Y 0 ω)
        + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW T N) c i ω
          - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N) := fun c => by
    rw [meanSq_sub_congr_ae (U := deepY P T N ξ₀ gen (S.gridW T N) c 0) hY0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [meanSq_sub_congr_ae (U := deepZ P T N ξ₀ gen (S.gridW T N) c i) (hzb N i)]
  simp only [hR N, hq] at this
  exact this

/-- Remark 4.1, the vanishing of the path regularity, as `rmkR_vanishing` states it, with adapted
coefficients (`Generator.IsAdapted`), holds for every solution of (1.1) in the paper's class, for
generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem rmkR_vanishing.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2 (H : rmkR_vanishing) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      Tendsto (fun N : ℕ => pathRegularity P S.filtration T N X Y Z) atTop (𝓝 0)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  have := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 ρ hρ X' Y' Z' hsol'
  simp only [hR] at this
  exact this

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 with adapted coefficients, as
`time_error_constant_dependence_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem time_error_constant_dependence_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : time_error_constant_dependence_adapted) :
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)
    := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := H T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ X Y Z hsol =>
    ?_⟩
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨N₀, hN⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH1 hAd ρ hρ X' Y' Z' hsol'
  refine ⟨N₀, fun N h1 h2 u hu => ?_⟩
  have := hN N h1 h2 u hu
  simp only [hEG N h1, hR N] at this
  exact this

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 with adapted coefficients, as
`a_posterior_conts_constant_dependence_adapted` states it, holds for every solution of (1.1) in the
paper's class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem a_posterior_conts_constant_dependence_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : a_posterior_conts_constant_dependence_adapted) :
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)
    := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := H T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ X Y Z hsol =>
    ?_⟩
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨N₀, hN⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH1 hAd ρ hρ X' Y' Z' hsol'
  refine ⟨N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEG N h1, hEC N, hR N] at this
  exact this

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 with adapted coefficients, as
`deep_bsde_constant_dependence_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`). -/
theorem deep_bsde_constant_dependence_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : deep_bsde_constant_dependence_adapted) :
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW T N) c)
            (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW T N) c)
    := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := H T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z hsol => ?_⟩
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDE_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨N₀, hN⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH1 hAd ρ hρ 𝒴 𝒵 hadm hlin X' Y'
    Z' hsol'
  refine ⟨N₀, fun N h1 h2 c hc => ?_⟩
  have := hN N h1 h2 c hc
  simp only [hEC N, hR N] at this
  exact this


set_option linter.unusedSimpArgs false in
/-- The inequality of Lemma A.3 for `(X', Y', Z')` gives the inequality for `(X, Y, Z)` when
`X'`, `Y'` agree with `X`, `Y` almost surely at the grid times, the averages `Z̄_i` of `Z'` and
`Z` agree almost surely, and `R_π(X', Y', Z') = R_π(X, Y, Z)`. -/
theorem AprioriTimeErrorBound.of_modification {Ω : Type} [MeasurableSpace Ω] {n m d : ℕ}
    {P : Measure Ω} {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} {N : ℕ}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ ε₁ ε₂ C : ℝ} {ρ : ℝ≥0∞ → ℝ≥0∞}
    {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}
    {u : Tuple Ω n m d N}
    (hX : ∀ i : Fin (N + 1), X' (gridTime T N i) =ᵐ[P] X (gridTime T N i))
    (hY : ∀ i : Fin (N + 1), Y' (gridTime T N i) =ᵐ[P] Y (gridTime T N i))
    (hZ : ∀ i : Fin N, zBar P 𝓕 T N Z' i =ᵐ[P] zBar P 𝓕 T N Z i)
    (hR : pathRegularity P 𝓕 T N X' Y' Z' = pathRegularity P 𝓕 T N X Y Z)
    (h : AprioriTimeErrorBound P 𝓕 T N G α β₁ β₂ ε₁ ε₂ C ρ X' Y' Z' u) :
    AprioriTimeErrorBound P 𝓕 T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u := by
  have hae : ∀ᵐ ω ∂P, (∀ i : Fin (N + 1), X' (gridTime T N i) ω = X (gridTime T N i) ω) ∧
      (∀ i : Fin (N + 1), Y' (gridTime T N i) ω = Y (gridTime T N i) ω) ∧
      ∀ i : Fin N, zBar P 𝓕 T N Z' i ω = zBar P 𝓕 T N Z i ω := by
    filter_upwards [ae_all_iff.2 hX, ae_all_iff.2 hY, ae_all_iff.2 hZ] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  unfold AprioriTimeErrorBound at h ⊢
  simp only [hR, meanSq] at h ⊢
  convert h using 3
  all_goals first
    | exact lintegral_congr_ae (hae.mono fun ω h => by simp only [h.1, h.2.1, h.2.2])
    | (congr 1; exact lintegral_congr_ae (hae.mono fun ω h => by simp only [h.1, h.2.1, h.2.2]))
    | (refine Finset.sum_congr rfl fun _ _ => ?_; congr 1
       exact lintegral_congr_ae (hae.mono fun ω h => by simp only [h.1, h.2.1, h.2.2]))
    | (congr 1; refine Finset.sum_congr rfl fun _ _ => ?_; congr 1
       exact lintegral_congr_ae (hae.mono fun ω h => by simp only [h.1, h.2.1, h.2.2]))

/-- Lemma A.3 with adapted coefficients, as `a_prior_time_error_adapted` states it, holds for
every solution of (1.1) in the paper's class, for generators whose diffusion has the paper's
printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem a_prior_time_error_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : a_prior_time_error_adapted) :
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    gen.IsJointlyMeasurableLawσW2 T →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u := by
  intro n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  obtain ⟨C, hC, h⟩ := H n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  refine ⟨C, hC, fun d hd Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ N hN X Y Z hsol u hu => ?_⟩
  obtain ⟨X', Y', Z', hX, hY, hZ, hsol'⟩ :=
    hsol.exists_modification_solvesMVFBSDE_of_isAdapted_w2 hT hH1 hρ hAd hjoint
  have hmem : ∀ i : Fin (N + 1), gridTime T N i ∈ Set.Icc 0 T := fun i =>
    gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 i.2)
  exact AprioriTimeErrorBound.of_modification (fun i => hX _ (hmem i)) (fun i => hY _ (hmem i))
    (fun i => zBar_congr_ae _ hT.le hZ i)
    (by rw [pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ])
    (h d hd Ω P S ξ₀ gen hH1 hAd ρ hρ N hN X' Y' Z' hsol' u hu)

end PaperSpec

end MVFBSDE
