/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.ContExistence

/-!
# The base case of the continuation method in the first case of (H.1)(1)

`linear_fbsde_solvable_caseOne`: the base case `linear_fbsde_solvable` for the constants of the
first case of (H.1)(1), `0 < β₁` and `G` of rank `m` (`G^*` injective). Narrower than
`linear_fbsde_solvable`. In this case the reference system stays coupled, through the terminal
condition `Y_T = G X_T + η` and the terms `-β₁ G^* Y`, `-β₁ G^* Z` of the forward equation.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- **The base case in the first case of (H.1)(1).** For constants `G, α, β₁, β₂` satisfying the
conditions of (H.1)(1) with `0 < β₁` and `G` of rank `m`, the interpolated system at `λ = 0`, the
linear reference system `dX = (-β₁ G^* Y + φ) dt + (-β₁ G^* Z + ψ) dW`,
`-dY = (β₂ G X + γ) dt - Z dW`, `Y_T = G X_T + η`, has a solution in `ℳ²` for every initial value
`ξ₀ ∈ L²(𝓕_0)` and every admissible source. -/
def linear_fbsde_solvable_caseOne : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ), MonotonicityConstants G α β₁ β₂ →
      0 < β₁ → G.rank = m →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (gen : Generator Ω n m d) (ξ₀ : Ω → Vec n)
      (src : ContSources Ω n m d), MemL2At P (S.filtration 0) ξ₀ →
      src.Admissible P S.filtration T →
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ β₂ 0 ξ₀ gen src X Y Z

end MVFBSDE.PaperSpec
