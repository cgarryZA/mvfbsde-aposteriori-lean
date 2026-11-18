/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4Paper
import MVFBSDEContinuous.PaperSpec.AppendixA3Paper
import MVFBSDEContinuous.Horizon.SolutionM2Weak

/-!
# Statements of Section 4 and Lemma A.3 for the solution class `PaperSolutionAE`

Each proposition `<name>_paperAE` here is the statement `<name>_paper` of
`MVFBSDEContinuous.PaperSpec.Section4Paper` or `MVFBSDEContinuous.PaperSpec.AppendixA3Paper` with
the solution of (1.1) taken in `PaperSolutionAE` in place of `PaperSolution`: the diffusion along
the solution is asked to agree `dt ⊗ dP`-almost everywhere on `[0, T]` with a process in `ℳ²`,
not to lie in `ℳ²` itself. Nothing else changes.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients, in the
paper's setting: a Brownian motion on `[0, T]`, its augmented filtration with an independent initial
σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process of `ℳ²` up to a
`dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `time_error_adapted_paper` with `PaperSolution`
replaced by `PaperSolutionAE`. -/
def time_error_adapted_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)

/-- Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, without the bound of
`ℰ_π` by `ERR`, in the paper's setting: a Brownian motion on `[0, T]`, its augmented filtration with
an independent initial σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process
of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `a_posterior_conts_adapted_paper` with
`PaperSolution` replaced by `PaperSolutionAE`. -/
def a_posterior_conts_adapted_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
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

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients, in the paper's setting: a Brownian motion on `[0, T]`, its augmented filtration with
an independent initial σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process
of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `efficient_T_adapted_paper` with
`PaperSolution` replaced by `PaperSolutionAE`. -/
def efficient_T_adapted_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh))

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), with `ERR_π` and
adapted coefficients, in the paper's setting: a Brownian motion on `[0, T]`, its augmented
filtration with an independent initial σ-algebra, a solution in `ℳ²` whose diffusion along it agrees
with a process of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ`
jointly measurable (`Generator.SigmaMeasurableW2`). It is the statement
`reliable_T_errGrid_adapted_paper` with `PaperSolution` replaced by `PaperSolutionAE`. -/
def reliable_T_errGrid_adapted_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z + errGrid P S.filtration T N X Y Z Xh Yh Zh)

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients,
in the paper's setting: a Brownian motion on `[0, T]`, its augmented filtration with an independent
initial σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process of `ℳ²` up to a
`dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `a_posterior_conts_errGrid_adapted_paper` with
`PaperSolution` replaced by `PaperSolutionAE`. -/
def a_posterior_conts_errGrid_adapted_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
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

/-- Corollary 4.3 (Corollary 4.5 of the journal version) with adapted coefficients, in the paper's
setting: a Brownian motion on `[0, T]`, its augmented filtration with an independent initial
σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process of `ℳ²` up to a
`dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `deep_bsde_adapted_paper` with `PaperSolution`
replaced by `PaperSolutionAE`. -/
def deep_bsde_adapted_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW N) c)
            (deepY P T N ξ₀ gen (S.gridW N) c) (deepZ P T N ξ₀ gen (S.gridW N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW N) c)

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, with adapted
coefficients, in the paper's setting: a Brownian motion on `[0, T]`, its augmented filtration with
an independent initial σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process
of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `rmk43_loss_adapted_paper` with `PaperSolution`
replaced by `PaperSolutionAE`. -/
def rmk43_loss_adapted_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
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

/-- Remark 4.1, the vanishing of the path regularity, with adapted coefficients
(`Generator.IsAdapted`), in the paper's setting: a Brownian motion on `[0, T]`, its augmented
filtration with an independent initial σ-algebra, a solution in `ℳ²` whose diffusion along it agrees
with a process of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ`
jointly measurable (`Generator.SigmaMeasurableW2`). It is the statement `rmkR_vanishing_paper` with
`PaperSolution` replaced by `PaperSolutionAE`. -/
def rmkR_vanishing_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      Tendsto (fun N : ℕ => pathRegularity P S.filtration T N X Y Z) atTop (𝓝 0)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 (Proposition 4.2 of the
journal version) with adapted coefficients, in the paper's setting: a Brownian motion on `[0, T]`,
its augmented filtration with an independent initial σ-algebra, a solution in `ℳ²` whose diffusion
along it agrees with a process of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted
coefficients, `σ` jointly measurable (`Generator.SigmaMeasurableW2`). It is the statement
`time_error_constant_dependence_adapted_paper` with `PaperSolution` replaced by `PaperSolutionAE`.
-/
def time_error_constant_dependence_adapted_paperAE : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 (Theorem 4.3 of the journal
version) with adapted coefficients, in the paper's setting: a Brownian motion on `[0, T]`, its
augmented filtration with an independent initial σ-algebra, a solution in `ℳ²` whose diffusion along
it agrees with a process of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted
coefficients, `σ` jointly measurable (`Generator.SigmaMeasurableW2`). It is the statement
`a_posterior_conts_constant_dependence_adapted_paper` with `PaperSolution` replaced by
`PaperSolutionAE`. -/
def a_posterior_conts_constant_dependence_adapted_paperAE : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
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

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 (Corollary 4.5 of the journal
version) with adapted coefficients, in the paper's setting: a Brownian motion on `[0, T]`, its
augmented filtration with an independent initial σ-algebra, a solution in `ℳ²` whose diffusion along
it agrees with a process of `ℳ²` up to a `dt ⊗ dP`-null set (`PaperSolutionAE`), adapted
coefficients, `σ` jointly measurable (`Generator.SigmaMeasurableW2`). It is the statement
`deep_bsde_constant_dependence_adapted_paper` with `PaperSolution` replaced by `PaperSolutionAE`. -/
def deep_bsde_constant_dependence_adapted_paperAE : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (α β₁ β₂ L κ κ₁ κ₂ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (𝒴 : ℕ → Set (Vec n → Vec m)) (𝒵 : ∀ N : ℕ, Fin N → Set (Vec n → Mat m d)),
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), c.Admissible) →
      (∀ N, ∀ c ∈ trialFamily (𝒴 N) (𝒵 N), LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
        errCont P T N X Y Z (deepX P T N ξ₀ gen (S.gridW N) c)
            (deepY P T N ξ₀ gen (S.gridW N) c) (deepZ P T N ξ₀ gen (S.gridW N) c)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + terminalLoss P T N ξ₀ gen (S.gridW N) c)

/-- Remark 4.1, the rate under decoupling fields, with adapted coefficients (`Generator.IsAdapted`),
in the paper's setting: a Brownian motion on `[0, T]`, its augmented filtration with an independent
initial σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process of `ℳ²` up to a
`dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `rmkR_rate_decoupling_paper` with
`PaperSolution` replaced by `PaperSolutionAE`. -/
def rmkR_rate_decoupling_paperAE : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
    ∀ (U : ℝ → Vec n → Measure (Vec n) → Vec m) (V : ℝ → Vec n → Measure (Vec n) → Mat m d),
      (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => U t (X t ω) (law P (X t))) →
      (∀ t ∈ Set.Icc 0 T, Z t =ᵐ[P] fun ω => V t (X t ω) (law P (X t))) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
        ‖U t x μ - U s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ) ∧
          ‖V t x μ - V s x μ‖ ≤ K * |t - s| ^ (1 / 2 : ℝ)) →
      (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
        ‖U t x μ - U t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal) ∧
          ‖V t x μ - V t x' μ'‖ ≤ K * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N)

/-- Lemma A.3 (the same number in the journal version) with adapted coefficients, in the paper's
setting: a Brownian motion on `[0, T]`, its augmented filtration with an independent initial
σ-algebra, a solution in `ℳ²` whose diffusion along it agrees with a process of `ℳ²` up to a
`dt ⊗ dP`-null set (`PaperSolutionAE`), adapted coefficients, `σ` jointly measurable
(`Generator.SigmaMeasurableW2`). It is the statement `a_prior_time_error_adapted_paper` with
`PaperSolution` replaced by `PaperSolutionAE`. -/
def a_prior_time_error_adapted_paperAE : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    gen.SigmaMeasurableW2 T →
  ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
    PaperSolutionAE S ξ₀ gen X Y Z →
  ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
    AprioriTimeErrorBound P S.filtration T N G α β₁ β₂ ε₁ ε₂ C ρ X Y Z u

end MVFBSDE.PaperSpec
