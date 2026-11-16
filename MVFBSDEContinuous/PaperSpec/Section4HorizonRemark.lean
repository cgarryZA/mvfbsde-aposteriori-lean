/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4
import MVFBSDEContinuous.Horizon.Setting

/-!
# Statements of Remark 4.1 on the horizon `[0, T]`

The two formal claims of Remark 4.1 on the path regularity `R_π(X, Y, Z)`, posed as in
`MVFBSDEContinuous.PaperSpec.Section4Horizon`: each proposition here is the statement of the same
name in `MVFBSDEContinuous.PaperSpec.Section4` without the suffix `_on`, with the setting replaced
by a finite-horizon setting `S : BrownianSettingOn P T d`, the filtration by `S.filtration` and
the solutions of (1.1) by `SolvesMVFBSDEOn S`. Nothing else changes; in particular no
adaptedness of the coefficients is added, since the printed statements have none.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- Remark 4.1, the vanishing of the path regularity, on the horizon `[0, T]`: the statement
`rmkR_vanishing` for a finite-horizon setting `S` (`BrownianSettingOn`), its filtration, and the
solutions of (1.1) on `[0, T]` (`SolvesMVFBSDEOn`). -/
def rmkR_vanishing_on : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOn S ξ₀ gen X Y Z →
      Tendsto (fun N : ℕ => pathRegularity P S.filtration T N X Y Z) atTop (𝓝 0)

/-- Remark 4.1, the rate under decoupling fields, on the horizon `[0, T]`: the statement
`rmkR_rate_decoupling` for a finite-horizon setting `S` (`BrownianSettingOn`), its filtration,
and the solutions of (1.1) on `[0, T]` (`SolvesMVFBSDEOn`). -/
def rmkR_rate_decoupling_on : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOn S ξ₀ gen X Y Z →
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

end MVFBSDE.PaperSpec
