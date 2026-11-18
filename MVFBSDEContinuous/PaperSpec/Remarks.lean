/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4
import MVFBSDEContinuous.PaperSpec.Section5

/-!
# Statements of Remarks 2.2 and 4.2

Closed propositions for two assertions of the paper's remarks (arXiv v3 numbering).

* Remark 2.2 (Remark 2.2 of the journal version) says that (H.1) can be satisfied by the linear
  MV-FBSDEs that the stochastic maximum principle produces for linear-quadratic control problems
  and mean field games, monotonicity coming from the concavity of the Hamiltonian. The remark
  names no class of equations; the paper's own instances of that class are the equation (5.1)
  of a linear-quadratic mean field game (Section 5.1) and the equation (5.8) with `β = 0` of a
  linear-quadratic control problem (Section 5.2). The assertion is stated for each family
  (`rmk22_LQ_mfg`, `rmk22_LQ_control`), in its hedged reading that some such equation satisfies
  (H.1) (`rmk22_LQ_some`), and corrected (`rmk22_LQ_mfg_corrected`,
  `rmk22_LQ_control_corrected`).
* Remark 4.2 (Remark 4.4 of the journal version) says that the modulus `ω̄(τ_N)` of (H.2) and the
  path regularity `R_π(X, Y, Z)` vanish as the step size tends to zero, so that the terms of
  (4.4) and (4.5) besides the error and the estimator vanish (`rmk42_modulus_vanishing`,
  `rmk42_rhs_vanishing`).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-! ### Remark 2.2: linear-quadratic problems -/

/-- Remark 2.2, its sentence on linear-quadratic problems, for the mean field game of
Section 5.1: for the printed parameters `x_0, T, c_α, σ, c_x, h̄ > 0`, a terminal weight
`c_g ≥ 0` (a convex terminal cost) and the condition `-c_x + h̄²/(4c_α) < 0` of Section 5.1,
the linear MV-FBSDE (5.1) satisfies (H.1) for some constants `G, α, β₁, β₂, L`. -/
def rmk22_LQ_mfg : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    -cx + h ^ 2 / (4 * cα) < 0 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (α β₁ β₂ L : ℝ),
        AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg) G α β₁ β₂ L

/-- Remark 2.2, its sentence on linear-quadratic problems, for the control problem of
Section 5.2: for every `n ≥ 1`, `T > 0`, `γ > 0`, `σ ∈ ℝ^{n×n}` and square-integrable
`𝓕_0`-measurable initial values, the linear MV-FBSDE (5.8) with `β = 0` satisfies (H.1) for some
constants `G, α, β₁, β₂, L`. -/
def rmk22_LQ_control : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
      ∃ (G : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (α β₁ β₂ L : ℝ),
        AssumptionH1 P S.filtration T (csInit x0 v0) (csGenerator Ω n 0 γ σ) G α β₁ β₂ L

/-- Remark 2.2, its sentence on linear-quadratic problems, in the reading that (H.1) can be
satisfied: for some printed parameters `x_0, T, c_α, σ, c_x, h̄ > 0` and some `c_g`, the linear
MV-FBSDE (5.1) of a linear-quadratic mean field game satisfies (H.1) in every Brownian setting. -/
def rmk22_LQ_some : Prop :=
  ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (α β₁ β₂ L : ℝ),
        AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg) G α β₁ β₂ L

/-- Remark 2.2, its sentence on linear-quadratic problems, corrected for the mean field game of
Section 5.1: for the printed parameters and `-c_x + h̄²/(4c_α) < 0`, the MV-FBSDE (5.1) satisfies
(H.1) for some constants exactly when `c_g > 0`, and then with `G = 1`, `α = c_g`, `β₁ = 0`,
`β₂ = c_x - h̄²/(4c_α)` and some `L`. -/
def rmk22_LQ_mfg_corrected : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    -cx + h ^ 2 / (4 * cα) < 0 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      ((∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (α β₁ β₂ L : ℝ),
          AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg) G α β₁ β₂ L) ↔
        0 < cg) ∧
      (0 < cg → ∃ L : ℝ, AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg)
        1 cg 0 (cx - h ^ 2 / (4 * cα)) L)

/-- Remark 2.2, its sentence on linear-quadratic problems, corrected for the control problem of
Section 5.2: the linear MV-FBSDE (5.8) with `β = 0` satisfies (H.1) for no choice of the
constants `G, α, β₁, β₂, L`. -/
def rmk22_LQ_control_corrected : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
      ∀ (G : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (α β₁ β₂ L : ℝ),
        ¬ AssumptionH1 P S.filtration T (csInit x0 v0) (csGenerator Ω n 0 γ σ) G α β₁ β₂ L

/-! ### Remark 4.2: small step sizes -/

/-- Remark 4.2 (Remark 4.4 of the journal version), its first sentence for the modulus: for every
modulus `ω̄` of (H.2), `ω̄(τ_N) → 0` as the step size `τ_N = T/N` tends to zero, that is, as
`N → ∞`. -/
def rmk42_modulus_vanishing : Prop :=
  ∀ (n m d : ℕ) (T : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (gen : Generator Ω n m d) (ρ : ℝ≥0∞ → ℝ≥0∞), TimeRegularity P T gen ρ →
    Tendsto (fun N : ℕ => ρ (ENNReal.ofReal (stepSize T N))) atTop (𝓝 0)

/-- Remark 4.2 (Remark 4.4 of the journal version), its first sentence with its consequence for
(4.4) and (4.5): under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) and every constant
`C`, the term `C (ω̄(τ_N)² + R_π(X, Y, Z))` of the estimates tends to `0` as `N → ∞`. -/
def rmk42_rhs_vanishing : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
    ∀ C : ℝ,
      Tendsto (fun N : ℕ => ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
        + pathRegularity P S.filtration T N X Y Z)) atTop (𝓝 0)

end MVFBSDE.PaperSpec
