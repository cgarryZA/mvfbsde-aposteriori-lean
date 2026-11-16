/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2

/-!
# Proposition 2.4 with the threshold of Proposition 2.1

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) takes for `N₀` the natural
number of Proposition 2.1. The statements `moc_bwd_imp` and `moc_bwd_imp_dependence` assert a
threshold of their own. The statements here read `N₀` as Proposition 2.1's number: the
conclusion is asserted for every `N₀` from which the estimate of Proposition 2.1 holds, for the
given space, generator and constants, with some constant `C`.

* `StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C` is the conclusion of `stab_exp` after its `N₀` and
  `C`, and `StabilityFromAdapted` that of `stab_exp_adapted`; `stab_exp_iff` and
  `stab_exp_adapted_iff` say that the two propositions are these predicates under `∃ N₀ C`.
* `moc_bwd_imp_inherited`, `moc_bwd_imp_dependence_inherited` are the two clauses of
  Proposition 2.4 with that threshold, (H.1) as printed; `moc_bwd_imp_inherited_adapted` is the
  first with adapted coefficients and the threshold of Proposition 2.1 with adapted coefficients.
-/

namespace MVFBSDE.PaperSpec

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The estimate of Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version) from the
threshold `N₀` with the constant `C`, for one space, filtration, generator and constants: for
every `N ≥ N₀`, driving martingale and `λ₀ ∈ [0, 1]`, two solutions of (2.3), the second for a
measurable generator satisfying (H.1)(3), are as close as `stab_exp` asserts. -/
def StabilityFrom {n m d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ m0) (T : ℝ) (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ : ℝ) (N₀ : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (u : Tuple Ω n m d N) (s : Sources Ω n m d N) (ξ₀ : Ω → Vec n),
    InSN P 𝓕 T N W u → s.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀ →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
  ∀ (u' : Tuple Ω n m d N) (gen' : Generator Ω n m d) (s' : Sources Ω n m d N)
    (ξ₀' : Ω → Vec n),
    InSN P 𝓕 T N W u' → gen'.IsMeasurable (m0 := m0) T →
    CoeffIntegrability P 𝓕 T gen' → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀' → SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W u' →
  errorSq P T N u u' ≤ ENNReal.ofReal C *
    (meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
      + meanSq P (fun ω => lam • (gen.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))
          - gen'.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))) + s.η ω - s'.η ω)
      + ∑ i : Fin N,
          (meanSq P (fun ω => lam • (gen.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.γ i ω - s'.γ i ω)
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.φ i ω - s'.φ i ω)
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.ψ i ω - s'.ψ i ω)
              * ENNReal.ofReal (stepSize T N)))

/-- The estimate of Proposition 2.1 with adapted coefficients (`stab_exp_adapted`) from the
threshold `N₀` with the constant `C`: `StabilityFrom` with the second generator also adapted. -/
def StabilityFromAdapted {n m d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ m0) (T : ℝ) (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ : ℝ) (N₀ : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (u : Tuple Ω n m d N) (s : Sources Ω n m d N) (ξ₀ : Ω → Vec n),
    InSN P 𝓕 T N W u → s.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀ →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
  ∀ (u' : Tuple Ω n m d N) (gen' : Generator Ω n m d) (s' : Sources Ω n m d N)
    (ξ₀' : Ω → Vec n),
    InSN P 𝓕 T N W u' → gen'.IsMeasurable (m0 := m0) T →
    CoeffIntegrability P 𝓕 T gen' → gen'.IsAdapted 𝓕 T →
    s'.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W u' →
  errorSq P T N u u' ≤ ENNReal.ofReal C *
    (meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
      + meanSq P (fun ω => lam • (gen.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))
          - gen'.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))) + s.η ω - s'.η ω)
      + ∑ i : Fin N,
          (meanSq P (fun ω => lam • (gen.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.γ i ω - s'.γ i ω)
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.φ i ω - s'.φ i ω)
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.ψ i ω - s'.ψ i ω)
              * ENNReal.ofReal (stepSize T N)))

/-- Proposition 2.1 (`stab_exp`) is `StabilityFrom` under `∃ N₀ ≥ 1, ∃ C > 0`, for every
space, generator satisfying its hypotheses and constants. -/
lemma stab_exp_iff : stab_exp ↔
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
      LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧ StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C :=
  Iff.rfl

/-- Proposition 2.1 with adapted coefficients (`stab_exp_adapted`) is `StabilityFromAdapted`
under `∃ N₀ ≥ 1, ∃ C > 0`, for every space, adapted generator satisfying its hypotheses and
constants. -/
lemma stab_exp_adapted_iff : stab_exp_adapted ↔
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
      LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen → gen.IsAdapted 𝓕 T →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧ StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C :=
  Iff.rfl

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version), the continuation
step, with `N₀` the number of Proposition 2.1: under (H.1), for every `N₀ ≥ 1` from which the
estimate of Proposition 2.1 holds with some `C > 0` for this space, generator and constants, and
every `N ≥ N₀`, if (2.3) is uniquely solvable in `𝒮_N` at some `λ₀ ∈ [0, 1)` for all sources,
then there is `c₀ ∈ (0, 1)` such that it is uniquely solvable for all sources at every
`λ ∈ [λ₀, λ₀ + c₀] ∩ [0, 1]`. -/
def moc_bwd_imp_inherited : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∀ N₀ : ℕ, 1 ≤ N₀ → ∀ C : ℝ, 0 < C → StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C →
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u) ∧
      ∀ u v : Tuple Ω n m d N,
        InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u →
        InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W v → u.AEEq P v) →
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u) ∧
    ∀ u v : Tuple Ω n m d N,
      InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
      InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v → u.AEEq P v

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) with adapted
coefficients and `N₀` the number of Proposition 2.1 with adapted coefficients: the continuation
step of `moc_bwd_imp_inherited` for an adapted generator, for every `N₀ ≥ 1` from which the
estimate of `stab_exp_adapted` holds with some `C > 0`. -/
def moc_bwd_imp_inherited_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
  ∀ N₀ : ℕ, 1 ≤ N₀ → ∀ C : ℝ, 0 < C → StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C →
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u) ∧
      ∀ u v : Tuple Ω n m d N,
        InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u →
        InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W v → u.AEEq P v) →
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u) ∧
    ∀ u v : Tuple Ω n m d N,
      InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
      InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v → u.AEEq P v

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version), what `c₀` depends
on, with `N₀` the number of Proposition 2.1: one `c₀ ∈ (0, 1)`, chosen from `T, L, G, α, β₁, β₂`
alone, serves the continuation step for every space, generator satisfying (H.1) with these
constants, `N₀ ≥ 1` from which the estimate of Proposition 2.1 holds with some `C > 0`, `N ≥ N₀`
and `λ₀`. -/
def moc_bwd_imp_dependence_inherited : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∀ N₀ : ℕ, 1 ≤ N₀ → ∀ C : ℝ, 0 < C → StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C →
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u) ∧
      ∀ u v : Tuple Ω n m d N,
        InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u →
        InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W v → u.AEEq P v) →
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u) ∧
    ∀ u v : Tuple Ω n m d N,
      InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
      InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v → u.AEEq P v

end MVFBSDE.PaperSpec
