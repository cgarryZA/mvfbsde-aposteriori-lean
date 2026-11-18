/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.HorizonM2
import MVFBSDEContinuous.PaperSpec.AppendixA3Horizon

/-!
# Lemma A.3 on `[0, T]` for solutions in the paper's class

`PaperSpec.a_prior_time_error_adapted_on.of_solvesMVFBSDEOnM2` is the statement
`a_prior_time_error_adapted_on` with `SolvesMVFBSDEOn` replaced by `SolvesMVFBSDEOnM2` and
`Generator.IsJointlyMeasurableLawσW2` added. The inequality of Lemma A.3 is read at the grid
times, through the averages `Z̄_i` and through `R_π`, all of which are unchanged under the
modification of `SolvesMVFBSDEOnM2.exists_modification_solvesMVFBSDEOn_of_isAdapted_w2`
(`PaperSpec.AprioriTimeErrorBound.of_modification`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Lemma A.3 (the same number in the journal version) with adapted coefficients on the horizon
`[0, T]`, as `a_prior_time_error_adapted_on` states it, holds for every solution of (1.1) on
`[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose diffusion has the paper's
printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem a_prior_time_error_adapted_on.of_solvesMVFBSDEOnM2 (H : a_prior_time_error_adapted_on) :
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    gen.IsJointlyMeasurableLawσW2 T →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u := by
  intro n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  obtain ⟨C, hC, h⟩ := H n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  refine ⟨C, hC, fun d hd Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ N hN X Y Z hsol u hu => ?_⟩
  obtain ⟨X', Y', Z', hX, hY, hZ, hsol'⟩ :=
    hsol.exists_modification_solvesMVFBSDEOn_of_isAdapted_w2 hT hH1 hρ hAd hjoint
  have hmem : ∀ i : Fin (N + 1), gridTime T N i ∈ Set.Icc 0 T := fun i =>
    gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 i.2)
  exact AprioriTimeErrorBound.of_modification (fun i => hX _ (hmem i)) (fun i => hY _ (hmem i))
    (fun i => zBar_congr_ae _ hT.le hZ i)
    (by rw [pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ])
    (h d hd Ω P S ξ₀ gen hH1 hAd ρ hρ N hN X' Y' Z' hsol' u hu)

end MVFBSDE.PaperSpec
