/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.HorizonM2
import MVFBSDEContinuous.PaperSpec.Section4Horizon
import MVFBSDEContinuous.PaperSpec.Section4HorizonRemark

/-!
# The statements of Section 4 on `[0, T]` for solutions in the paper's class

A solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), in a finite-horizon
setting, for a generator with adapted coefficients whose diffusion has the paper's printed
measurability (`Generator.IsJointlyMeasurableLawσW2`), has modifications `X'`, `Y'` of `X`, `Y`
and a version `Z'` of `Z` that solve `SolvesMVFBSDEOn`, with the same `Y_0` in law, `ERR_π`,
`ERR`, `R_π` and `Z̄_i` (`SolvesMVFBSDEOnM2.exists_solvesMVFBSDEOn_invariant_w2`). So each
statement `<name>_on` posed for `SolvesMVFBSDEOn` holds for solutions in the paper's class:
`PaperSpec.<name>_on.of_solvesMVFBSDEOnM2` is that statement with `SolvesMVFBSDEOn` replaced by
`SolvesMVFBSDEOnM2` and `Generator.IsJointlyMeasurableLawσW2` added; for `rmkR_vanishing_on`,
`Generator.IsAdapted` is added as well.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients on the
horizon `[0, T]`, as `time_error_adapted_on` states it, holds for every solution of (1.1) on
`[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose diffusion has the paper's
printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem time_error_adapted_on.of_solvesMVFBSDEOnM2 (H : time_error_adapted_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 u hu => ?_⟩
  have := hN N h1 h2 u hu
  simp only [hEG N h1, hR N] at this
  exact this

/-- Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, without the bound of
`ℰ_π` by `ERR`, on the horizon `[0, T]`, as `a_posterior_conts_adapted_on` states it, holds for
every solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem a_posterior_conts_adapted_on.of_solvesMVFBSDEOnM2 (H : a_posterior_conts_adapted_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEG N h1, hEC N, hR N] at this
  exact this

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients on the horizon `[0, T]`, as `efficient_T_adapted_on` states it, holds for every
solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem efficient_T_adapted_on.of_solvesMVFBSDEOnM2 (H : efficient_T_adapted_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh))
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEC N, hR N] at this
  exact this

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), with `ERR_π` and
adapted coefficients, on the horizon `[0, T]`, as `reliable_T_errGrid_adapted_on` states it, holds
for every solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators
whose diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem reliable_T_errGrid_adapted_on.of_solvesMVFBSDEOnM2 (H : reliable_T_errGrid_adapted_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEG N h1, hR N] at this
  exact this

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients
on the horizon `[0, T]`, as `a_posterior_conts_errGrid_adapted_on` states it, holds for every
solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem a_posterior_conts_errGrid_adapted_on.of_solvesMVFBSDEOnM2
    (H : a_posterior_conts_errGrid_adapted_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEG N h1, hR N] at this
  exact this

/-- Corollary 4.3 (Corollary 4.5 of the journal version) with adapted coefficients on the horizon
`[0, T]`, as `deep_bsde_adapted_on` states it, holds for every solution of (1.1) on `[0, T]` in the
paper's class (`SolvesMVFBSDEOnM2`), for generators whose diffusion has the paper's printed
measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem deep_bsde_adapted_on.of_solvesMVFBSDEOnM2 (H : deep_bsde_adapted_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW N) c)
            (deepY P T N ξ₀ gen (S.gridW N) c) (deepZ P T N ξ₀ gen (S.gridW N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW N) c)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ 𝒴 𝒵 hadm
    hlin X' Y' Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 c hc => ?_⟩
  have := hN N h1 h2 c hc
  simp only [hEC N, hR N] at this
  exact this

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, with adapted
coefficients, on the horizon `[0, T]`, as `rmk43_loss_adapted_on` states it, holds for every
solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem rmk43_loss_adapted_on.of_solvesMVFBSDEOnM2 (H : rmk43_loss_adapted_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), terminalLoss P T N ξ₀ gen (S.gridW N) c) =
          (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW N) (deepTuple P T N ξ₀ gen (S.gridW N) c)) ∧
        (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
            estimator P T N ξ₀ gen (S.gridW N) (deepTuple P T N ξ₀ gen (S.gridW N) c))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
                (meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW N) c 0 ω - Y 0 ω)
                  + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW N) c i ω
                      - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N)))
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ 𝒴 𝒵 hadm
    hlin X' Y' Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 => ?_⟩
  have := hN N h1 h2
  have hq : ∀ c : Trial n m d N,
      meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW N) c 0 ω - Y' 0 ω)
        + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW N) c i ω
          - zBar P S.filtration T N Z' i ω) * ENNReal.ofReal (stepSize T N)
      = meanSq P (fun ω => deepY P T N ξ₀ gen (S.gridW N) c 0 ω - Y 0 ω)
        + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen (S.gridW N) c i ω
          - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N) := fun c => by
    rw [meanSq_sub_congr_ae (U := deepY P T N ξ₀ gen (S.gridW N) c 0) hY0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [meanSq_sub_congr_ae (U := deepZ P T N ξ₀ gen (S.gridW N) c i) (hzb N i)]
  simp only [hR N, hq] at this
  exact this

/-- Remark 4.1, the vanishing of the path regularity, with adapted coefficients
(`Generator.IsAdapted`), on the horizon `[0, T]`, as `rmkR_vanishing_on` states it, holds for every
solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem rmkR_vanishing_on.of_solvesMVFBSDEOnM2 (H : rmkR_vanishing_on) :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      Tendsto (fun N : ℕ => pathRegularity P S.filtration T N X Y Z) atTop (𝓝 0)
    := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  have := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 ρ hρ X' Y' Z' hsol'
  simp only [hR] at this
  exact this

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 with adapted coefficients on
the horizon `[0, T]`, as `time_error_constant_dependence_adapted_on` states it, holds for every
solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem time_error_constant_dependence_adapted_on.of_solvesMVFBSDEOnM2
    (H : time_error_constant_dependence_adapted_on) :
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)
    := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := H T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ X Y Z hsol =>
    ?_⟩
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨N₀, hN⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH1 hAd ρ hρ X' Y' Z' hsol'
  refine ⟨N₀, fun N h1 h2 u hu => ?_⟩
  have := hN N h1 h2 u hu
  simp only [hEG N h1, hR N] at this
  exact this

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 with adapted coefficients on the
horizon `[0, T]`, as `a_posterior_conts_constant_dependence_adapted_on` states it, holds for every
solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem a_posterior_conts_constant_dependence_adapted_on.of_solvesMVFBSDEOnM2
    (H : a_posterior_conts_constant_dependence_adapted_on) :
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)
    := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := H T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ X Y Z hsol =>
    ?_⟩
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨N₀, hN⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH1 hAd ρ hρ X' Y' Z' hsol'
  refine ⟨N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  simp only [hEG N h1, hEC N, hR N] at this
  exact this

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 with adapted coefficients on
the horizon `[0, T]`, as `deep_bsde_constant_dependence_adapted_on` states it, holds for every
solution of (1.1) on `[0, T]` in the paper's class (`SolvesMVFBSDEOnM2`), for generators whose
diffusion has the paper's printed measurability (`Generator.IsJointlyMeasurableLawσW2`). -/
theorem deep_bsde_constant_dependence_adapted_on.of_solvesMVFBSDEOnM2
    (H : deep_bsde_constant_dependence_adapted_on) :
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOnM2 S ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW N) c)
            (deepY P T N ξ₀ gen (S.gridW N) c) (deepZ P T N ξ₀ gen (S.gridW N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW N) c)
    := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := H T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω _ P _ S ξ₀ gen hH1 hAd hjoint ρ hρ 𝒴 𝒵 hadm
    hlin X Y Z hsol => ?_⟩
  obtain ⟨X', Y', Z', hsol', hY0, hEG, hEC, hR, hzb⟩ :=
    hsol.exists_solvesMVFBSDEOn_invariant_w2 hT hH1 hρ hAd hjoint
  obtain ⟨N₀, hN⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH1 hAd ρ hρ 𝒴 𝒵 hadm hlin X' Y'
    Z' hsol'
  refine ⟨N₀, fun N h1 h2 c hc => ?_⟩
  have := hN N h1 h2 c hc
  simp only [hEC N, hR N] at this
  exact this

end MVFBSDE.PaperSpec
