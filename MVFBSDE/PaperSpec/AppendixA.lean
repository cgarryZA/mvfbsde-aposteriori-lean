/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import MVFBSDE.AprioriEstimate

/-!
# Statements of Appendix A

The claims of Appendix A of the paper, each a closed proposition written from the printed
statement.
-/

namespace MVFBSDE.PaperSpec

open Finset MeasureTheory

/-- Lemma A.1, the discrete Grönwall inequality in summation form: if nonnegative sequences
`y`, `g` and a constant `c ≥ 0` satisfy `y n ≤ c + ∑_{k<n} g k * y k` for every `n`, then
`y k ≤ c * exp (∑_{j<n} g j)` for every `n` and every `k` with `1 ≤ k ≤ n`. -/
def lemma_gronwall : Prop :=
  ∀ (y g : ℕ → ℝ) (c : ℝ), (∀ n, 0 ≤ y n) → (∀ n, 0 ≤ g n) → 0 ≤ c →
    (∀ n, y n ≤ c + ∑ k ∈ range n, g k * y k) →
    ∀ n, ∀ k ∈ Icc 1 n, y k ≤ c * Real.exp (∑ j ∈ range n, g j)

/-- Lemma A.2, as printed: for a generator satisfying (H.1) with constants `G, α, β₁, β₂, L`, a
second generator satisfying (H.1)(3), `N ≥ 1`, `λ₀ ∈ [0, 1]`, admissible sources, initial values
in `L²(𝓕_0)` and two solutions in `𝒮_N` of (2.3) with these data, for all `ε₁, ε₂, ε₃ > 0` the
estimate `StabAprioriEstimate` holds with some constant `C`. -/
def lemma_stab_a_priori_exp : Prop :=
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ m0) (T : ℝ), 0 < T →
  ∀ (n m d : ℕ) (gen gen' : Generator Ω n m d) (ξ₀ ξ₀' : Ω → Vec n)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → CoeffIntegrability P 𝓕 T gen' →
  ∀ (N : ℕ), 1 ≤ N → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (s s' : Sources Ω n m d N), s.Admissible P 𝓕 T N → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀ → MemL2At P (𝓕 0) ξ₀' →
  ∀ (W : Fin (N + 1) → Ω → Vec d), IsDrivingMartingale P 𝓕 T N W →
  ∀ (u v : Tuple Ω n m d N),
    InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
    InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W v →
  ∀ ε₁ ε₂ ε₃ : ℝ, 0 < ε₁ → 0 < ε₂ → 0 < ε₃ →
    ∃ C : ℝ, 0 < C ∧
      StabAprioriEstimate P T N G α β₁ β₂ lam gen gen' s s' ξ₀ ξ₀' u v ε₁ ε₂ ε₃ C

/-- Lemma A.2 with both generators adapted (`Generator.IsAdapted`), which (H.1) does not
state; otherwise as `lemma_stab_a_priori_exp`. -/
def lemma_stab_a_priori_exp_adapted : Prop :=
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ m0) (T : ℝ), 0 < T →
  ∀ (n m d : ℕ) (gen gen' : Generator Ω n m d) (ξ₀ ξ₀' : Ω → Vec n)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → CoeffIntegrability P 𝓕 T gen' →
    gen.IsAdapted 𝓕 T → gen'.IsAdapted 𝓕 T →
  ∀ (N : ℕ), 1 ≤ N → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (s s' : Sources Ω n m d N), s.Admissible P 𝓕 T N → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀ → MemL2At P (𝓕 0) ξ₀' →
  ∀ (W : Fin (N + 1) → Ω → Vec d), IsDrivingMartingale P 𝓕 T N W →
  ∀ (u v : Tuple Ω n m d N),
    InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
    InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W v →
  ∀ ε₁ ε₂ ε₃ : ℝ, 0 < ε₁ → 0 < ε₂ → 0 < ε₃ →
    ∃ C : ℝ, 0 < C ∧
      StabAprioriEstimate P T N G α β₁ β₂ lam gen gen' s s' ξ₀ ξ₀' u v ε₁ ε₂ ε₃ C

/-- Lemma A.2 with the dependence of its constant, as printed: given `G, β₁, β₂, L` there is
`C > 0` such that the estimate `StabAprioriEstimate` holds with `C` for every probability space,
`T`, `d`, pair of generators with (H.1) for `(G, α, β₁, β₂, L)` (any `α`) and (H.1)(3),
`N`, `λ₀`, sources, initial values, two solutions of (2.3) and `ε₁, ε₂, ε₃ > 0`. -/
def lemma_stab_a_priori_exp_uniform : Prop :=
  ∀ (n m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ L : ℝ), ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ m0) (T : ℝ), 0 < T →
  ∀ (d : ℕ) (gen gen' : Generator Ω n m d) (ξ₀ ξ₀' : Ω → Vec n) (α : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → CoeffIntegrability P 𝓕 T gen' →
  ∀ (N : ℕ), 1 ≤ N → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (s s' : Sources Ω n m d N), s.Admissible P 𝓕 T N → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀ → MemL2At P (𝓕 0) ξ₀' →
  ∀ (W : Fin (N + 1) → Ω → Vec d), IsDrivingMartingale P 𝓕 T N W →
  ∀ (u v : Tuple Ω n m d N),
    InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
    InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W v →
  ∀ ε₁ ε₂ ε₃ : ℝ, 0 < ε₁ → 0 < ε₂ → 0 < ε₃ →
    StabAprioriEstimate P T N G α β₁ β₂ lam gen gen' s s' ξ₀ ξ₀' u v ε₁ ε₂ ε₃ C

/-- Lemma A.2 with the dependence of its constant and both generators adapted
(`Generator.IsAdapted`); otherwise as `lemma_stab_a_priori_exp_uniform`. -/
def lemma_stab_a_priori_exp_adapted_uniform : Prop :=
  ∀ (n m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ L : ℝ), ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ m0) (T : ℝ), 0 < T →
  ∀ (d : ℕ) (gen gen' : Generator Ω n m d) (ξ₀ ξ₀' : Ω → Vec n) (α : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → CoeffIntegrability P 𝓕 T gen' →
    gen.IsAdapted 𝓕 T → gen'.IsAdapted 𝓕 T →
  ∀ (N : ℕ), 1 ≤ N → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (s s' : Sources Ω n m d N), s.Admissible P 𝓕 T N → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀ → MemL2At P (𝓕 0) ξ₀' →
  ∀ (W : Fin (N + 1) → Ω → Vec d), IsDrivingMartingale P 𝓕 T N W →
  ∀ (u v : Tuple Ω n m d N),
    InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
    InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W v →
  ∀ ε₁ ε₂ ε₃ : ℝ, 0 < ε₁ → 0 < ε₂ → 0 < ε₃ →
    StabAprioriEstimate P T N G α β₁ β₂ lam gen gen' s s' ξ₀ ξ₀' u v ε₁ ε₂ ε₃ C

end MVFBSDE.PaperSpec
