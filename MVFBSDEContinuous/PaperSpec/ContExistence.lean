/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.ContStability

/-!
# Existence for (1.1) by the continuation method: the statements

The existence half of the well-posedness asserted at the start of Section 4, and the two
ingredients of its proof by the continuation method in continuous time.

* `fbsde_exists_M2`: existence in `ℳ²` (`PaperSolutionAE`) under (H.1) with the measurability
  that its preamble prints (`b`, `σ`, `f` jointly measurable) and its item (3) read in `ℳ²`
  (`b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`). `fbsde_exists` reads (H.1)(3) pointwise in time and asks the
  joint measurability of `σ` only.
* `linear_fbsde_solvable`: the base case, the interpolated system at `λ = 0` (the linear
  reference system built from `G, β₁, β₂`) has a solution for every initial value and every
  admissible source.
* `linear_fbsde_solvable_decoupled`: the base case with `β₁ = 0`, where the reference system is
  decoupled: `X` solves a linear forward equation driven by the sources, and `(Y, Z)` a linear
  backward equation with known terminal value and driver.
* `cont_step`: the continuation step (the continuous-time analogue of Proposition 2.4 of arXiv v3,
  Proposition 2.7 of the journal version): if the interpolated system is solvable at
  `λ₀ ∈ [0, 1)` for every initial value and source, it is so at every `λ ∈ [λ₀, λ₀ + c₀]`,
  `λ ≤ 1`, with `c₀ > 0` depending only on `T` and the constants of (H.1).
* `fbsde_exists_M2_rankN`: `fbsde_exists_M2` for the second case of (H.1)(1) (`0 < α`,
  `0 < β₂`, `G` of rank `n`), narrower.
* `itoIntegral_exists_on`, `itoIntegral_closed_on`: existence of the Itô integral of `ℳ²`
  integrands on a finite horizon, and its closedness under `L²` limits, which the base case and
  the limit of the continuation step need.
* `linear_decoupled_reduction`: the decoupled base case follows from the martingale
  representation theorem that Section 4 cites and the existence of the Itô integral.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- The existence half of the well-posedness asserted at the start of Section 4 (arXiv v3; the
same assertion in the journal version), with adapted coefficients, the joint measurability of
`b`, `σ`, `f` that (H.1)'s preamble prints, and (H.1)(3) read in `ℳ²`
(`b(·, ·, 0, δ₀), σ(·, ·, 0, δ₀), f(·, ·, 0, δ₀) ∈ ℳ²`): under (H.1), (1.1) has a solution in
`ℳ²` (`PaperSolutionAE`). -/
def fbsde_exists_M2 : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T → gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) →
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z

/-- The well-posedness asserted at the start of Section 4 (arXiv v3; the same assertion in the
journal version), with adapted and jointly measurable coefficients and (H.1)(3) read in `ℳ²`:
under (H.1), (1.1) has a solution in `ℳ²`, and any two solutions agree. -/
def fbsde_wellposed_M2 : Prop := fbsde_exists_M2 ∧ fbsde_unique_measurable

/-- **The base case of the continuation method.** For constants `G, α, β₁, β₂` satisfying the
conditions of (H.1)(1), the interpolated system at `λ = 0`, the linear reference system
`dX = (-β₁ G^* Y + φ) dt + (-β₁ G^* Z + ψ) dW`, `-dY = (β₂ G X + γ) dt - Z dW`,
`Y_T = G X_T + η`, has a solution in `ℳ²` for every initial value `ξ₀ ∈ L²(𝓕_0)` and every
admissible source. -/
def linear_fbsde_solvable : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ), MonotonicityConstants G α β₁ β₂ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (gen : Generator Ω n m d) (ξ₀ : Ω → Vec n)
      (src : ContSources Ω n m d), MemL2At P (S.filtration 0) ξ₀ →
      src.Admissible P S.filtration T →
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ β₂ 0 ξ₀ gen src X Y Z

/-- **The decoupled base case.** For a matrix `G` and `β₂ ≥ 0`, the linear system
`dX = φ dt + ψ dW`, `-dY = (β₂ G X + γ) dt - Z dW`, `Y_T = G X_T + η` (the interpolated system at
`λ = 0` with `β₁ = 0`) has a solution in `ℳ²` for every initial value `ξ₀ ∈ L²(𝓕_0)` and every
admissible source. -/
def linear_fbsde_solvable_decoupled : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (β₂ : ℝ), 0 ≤ β₂ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (gen : Generator Ω n m d) (ξ₀ : Ω → Vec n)
      (src : ContSources Ω n m d), MemL2At P (S.filtration 0) ξ₀ →
      src.Admissible P S.filtration T →
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G 0 β₂ 0 ξ₀ gen src X Y Z

/-- **The continuation step in continuous time** (the analogue for (1.1) of Proposition 2.4 of
arXiv v3, Proposition 2.7 of the journal version). For constants `G, α, β₁, β₂, L` there is
`c₀ > 0`, depending only on `T` and these constants, such that for every generator satisfying
(H.1) with them, adapted, with `b`, `σ`, `f` jointly measurable and `b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`:
if for some `λ₀ ∈ [0, 1)` the interpolated system at `λ₀` has a solution in `ℳ²` for every initial
value and every admissible source, then so has the interpolated system at every
`λ ∈ [λ₀, λ₀ + c₀]` with `λ ≤ 1`. -/
def cont_step : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ), ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T 0 gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T → gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) →
    ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
      (∀ (ξ₀ : Ω → Vec n) (src : ContSources Ω n m d), MemL2At P (S.filtration 0) ξ₀ →
        src.Admissible P S.filtration T →
        ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
          PaperSolutionLambda S G β₁ β₂ lam₀ ξ₀ gen src X Y Z) →
    ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀), lam ≤ 1 →
      ∀ (ξ₀ : Ω → Vec n) (src : ContSources Ω n m d), MemL2At P (S.filtration 0) ξ₀ →
        src.Admissible P S.filtration T →
        ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
          PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z

/-- The existence half of `fbsde_exists_M2` for the generators of the second case of (H.1)(1):
`0 < α`, `0 < β₂` and `G` of rank `n`. Narrower than `fbsde_exists_M2`. -/
def fbsde_exists_M2_rankN : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ), 0 < α → 0 < β₂ → G.rank = n →
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T → gen.DriftMeasurableW2 T → gen.DriverMeasurableW2 T →
      InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) →
      InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) →
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z

/-- The Itô integral on a finite horizon exists for every integrand in `ℳ²`, as a family in
`ℳ²`: for `H ∈ ℳ²(0, T)` there is `J ∈ ℳ²(0, T)` with `J_t = ∫_0^t H dW` for every
`t ∈ [0, T]`. -/
def itoIntegral_exists_on : Prop :=
  ∀ (k d : ℕ) (T : ℝ), 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (H : ℝ → Ω → Mat k d), InM2 P S.filtration T H →
    ∃ J : ℝ → Ω → Vec k, InM2 P S.filtration T J ∧
      ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)

/-- The Itô integral on a finite horizon is closed under `L²` limits: if `H_j → H` in
`L²(dt ⊗ dP)` on `[0, T]`, `J_j = ∫_0^t H_j dW` and `J_j → J` in `L²(P)`, then
`J = ∫_0^t H dW`. -/
def itoIntegral_closed_on : Prop :=
  ∀ (k d : ℕ) (T : ℝ), 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (H : ℕ → ℝ → Ω → Mat k d) (H' : ℝ → Ω → Mat k d)
      (J : ℕ → Ω → Vec k) (J' : Ω → Vec k) (t : ℝ), t ∈ Set.Icc 0 T →
      (∀ j, InM2 P S.filtration T (H j)) → InM2 P S.filtration T H' →
      (∀ j, IsMatItoIntegralAt P S.filtration T S.W (H j) t (J j)) →
      Filter.Tendsto (fun j => ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖H j s ω - H' s ω‖ₑ ^ 2 ∂volume ∂P)
        Filter.atTop (nhds 0) →
      Filter.Tendsto (fun j => ∫⁻ ω, ‖J j ω - J' ω‖ₑ ^ 2 ∂P) Filter.atTop (nhds 0) →
      IsMatItoIntegralAt P S.filtration T S.W H' t J'

/-- The decoupled base case follows from the martingale representation theorem that Section 4
cites and the existence of the Itô integral of `ℳ²` integrands on a finite horizon. -/
def linear_decoupled_reduction : Prop :=
  martingale_representation_cited → itoIntegral_exists_on → linear_fbsde_solvable_decoupled

end MVFBSDE.PaperSpec
