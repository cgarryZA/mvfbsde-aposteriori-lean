/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4

/-!
# The first-order rate of Remark 4.1 attributed to the literature

Remark 4.1 (the same number in the journal version) attributes to the literature the bound
`R_π(X, Y, Z) = O(τ_N)` when `b` and `σ` do not depend on `Z` and its law. The cited argument
(Malliavin calculus) yields two properties of the control process `Z`, stated here as
predicates:

* `ZSecondMomentBound`: `𝔼|Z_t|² ≤ K` for almost every `t ∈ [0, T]`;
* `ZL2TimeRegularity`: on every uniform grid `π_N`, `Z` is within `C τ_N` of a process that is
  constant on each cell with a value in `L²(𝓕_{t_i})` on the cell `[t_i, t_{i+1}]`, in the
  distance `∑_i 𝔼 ∫_{t_i}^{t_{i+1}} |Z_t - η_i|² dt` (the cited estimate with `p = 2` gives
  this with `η_i = Z_{t_i}`).

`rmkR_rate_of_zRegularity` states that these two properties give `R_π(X, Y, Z) = O(τ_N)` for a
solution of (1.1) under (H.1) and (H.2), whatever the dependence of `b` and `σ` on `Z`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

variable {Ω : Type} {m0 : MeasurableSpace Ω} {m d : ℕ}

/-- A process `Z` on `[0, T]` has bounded second moments: there is `K` with `𝔼|Z_t|² ≤ K` for
almost every `t ∈ [0, T]`. -/
def ZSecondMomentBound (P : Measure Ω) (T : ℝ) (Z : ℝ → Ω → Mat m d) : Prop :=
  ∃ K : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), meanSq P (Z t) ≤ ENNReal.ofReal K

/-- The `L²` time regularity of a process `Z` at first order on the uniform grids: there is `C`
such that for every `N ≥ 1` there are `η_i ∈ L²(𝓕_{t_i})`, `i < N`, with
`∑_{i<N} 𝔼 ∫_{t_i}^{t_{i+1}} |Z_t - η_i|² dt ≤ C τ_N`. -/
def ZL2TimeRegularity (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (Z : ℝ → Ω → Mat m d) :
    Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∃ η : Fin N → Ω → Mat m d,
    (∀ i : Fin N, StronglyMeasurable[𝓕 (gridTime T N i)] (η i) ∧ MemLp (η i) 2 P) ∧
    ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
        ‖Z t ω - η i ω‖ₑ ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (C * stepSize T N)

/-- Remark 4.1, the first-order rate attributed to the literature, with the cited properties of
`Z` as hypotheses: under (H.1) and (H.2), if a solution `(X, Y, Z)` of (1.1) has a control
process `Z` with bounded second moments and with `L²` time regularity at first order, then
`R_π(X, Y, Z) = O(τ_N)`. -/
def rmkR_rate_of_zRegularity : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ZSecondMomentBound P T Z → ZL2TimeRegularity P S.filtration T Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N)

end MVFBSDE.PaperSpec
