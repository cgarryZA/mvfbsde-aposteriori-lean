/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Estimator
import MVFBSDE.LiteralSpace
import Mathlib.Probability.Independence.Basic

/-!
# Statements of Section 2

The claims of Section 2 of the paper (arXiv v3, lines 835–1488), each a closed proposition
written from the printed statement: the stability estimate, the uniqueness, existence and
continuation results for the family (2.3), the well-posedness of the scheme (2.1), and the
checkable claims of Remark 2.1.

A quantity of the second system of Proposition 2.1, printed with a bar, is primed here
(`u'`, `gen'`, `s'`, `ξ₀'`). The dimensions `n, m, d` and the number `N` of steps are positive,
as the paper's `ℕ` is. Where (H.1) is assumed of a generator whose initial value the statement
quantifies later, the hypothesis is (H.1) without its clause on the initial value.

A proposition with the suffix `_literal` is a printed claim read literally on `[0, T]`: the
solution space of Definition 2.1 consists of step processes on `[0, T]` whose `M` and `M W^*` are
martingales for the whole filtration (`Bridges.LiteralInSN`), and each grid `π_N` has its own
driving martingale `W^N` on `[0, T]` (`Bridges.IsContinuousDriver`), the family `N ↦ W^N` being
given with the space, the filtration and the generator, before the constants. The sources stay
grid processes: only their grid values enter (2.3).
-/

namespace MVFBSDE.PaperSpec

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version), the stability of the
family (2.3), with the drift term `𝔼|λ₀(b − b̄)(t_i, Θ̄_i, ℙ_{Θ̄_i}) + φ_i − φ̄_i|² τ_N` as in its
proof: for a generator satisfying (H.1) there are `N₀` and `C > 0` such that the squared error
between two solutions of (2.3) with the same `λ₀`, the second for another generator that is
measurable and satisfies (H.1)(3), is at most `C` times the perturbation of the data. -/
def stab_exp : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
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

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version) with adapted
coefficients: the stability estimate of `stab_exp` when both generators are moreover adapted
to the filtration. -/
def stab_exp_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen → gen.IsAdapted 𝓕 T →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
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

/-- Proposition 2.4 of the journal version (Proposition 2.1 of arXiv v3) as the journal prints
it: the estimate of `stab_exp` with the drift term `𝔼|λ₀(b − b̄ + φ_i − φ̄_i)|² τ_N`, in which
the source difference is also multiplied by `λ₀`. -/
def stab_exp_journal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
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
              - gen'.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i)) + s.φ i ω - s'.φ i ω))
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.ψ i ω - s'.ψ i ω)
              * ENNReal.ofReal (stepSize T N)))

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version): under (H.1) there is
`N₀` such that for every `N ≥ N₀`, `λ₀ ∈ [0, 1]`, sources and initial value, the system (2.3)
with `λ = λ₀` has at most one solution in `𝒮_N`. -/
def uniqueness_bwd_imp : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
  ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
  ∀ u v : Tuple Ω n m d N,
    InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
    InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v →
    u.AEEq P v

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) with adapted
coefficients: the uniqueness of `uniqueness_bwd_imp` when the generator is moreover adapted to
the filtration. -/
def uniqueness_bwd_imp_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen → gen.IsAdapted 𝓕 T →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
  ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
  ∀ u v : Tuple Ω n m d N,
    InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
    InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v →
    u.AEEq P v

/-- Lemma 2.3 of arXiv v3 (Lemma 2.6 of the journal version): for `β₁, β₂ ≥ 0`, a full-rank
`G` and `ξ₀ ∈ L²(𝓕_0; ℝ^n)`, the linear system (2.3) with `λ = 0` has a solution in `𝒮_N` for
every `N` and all sources. The generator, multiplied by `λ = 0` in (2.3), is arbitrary. -/
def linear_existence : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ 𝓕 : Filtration ℝ m0,
  ∀ β₁ β₂ : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → ∀ G : Matrix (Fin m) (Fin n) ℝ, G.rank = min m n →
  ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
  ∀ N : ℕ, 1 ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
  ∀ gen : Generator Ω n m d,
  ∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ 0 ξ₀ gen s W u

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version), the continuation
step, with its constants in the printed order: under (H.1), for large `N`, if (2.3) is
uniquely solvable in `𝒮_N` at some `λ₀ ∈ [0, 1)` for all sources, then there is
`c₀ ∈ (0, 1)` such that it is uniquely solvable for all sources at every
`λ ∈ [λ₀, λ₀ + c₀] ∩ [0, 1]`. -/
def moc_bwd_imp : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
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
coefficients: the continuation step of `moc_bwd_imp` when the generator is moreover adapted to
the filtration. -/
def moc_bwd_imp_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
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
on: one `c₀ ∈ (0, 1)`, chosen from `T, L, G, α, β₁, β₂` alone, serves the continuation step
for every space, generator satisfying (H.1) with these constants, large `N` and `λ₀`. -/
def moc_bwd_imp_dependence : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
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

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version), what `c₀` depends
on, with adapted coefficients: `moc_bwd_imp_dependence` for generators that are moreover
adapted to the filtration. -/
def moc_bwd_imp_dependence_adapted : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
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

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version): under (H.1), for every
sufficiently large `N` the scheme (2.1) has exactly one solution in `𝒮_N`. -/
def wp_bwd_imp : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
    (∃ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u) ∧
    ∀ u v : Tuple Ω n m d N,
      IsSolution P 𝓕 T N ξ₀ gen W u → IsSolution P 𝓕 T N ξ₀ gen W v → u.AEEq P v

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) with adapted coefficients:
the well-posedness of `wp_bwd_imp` when the generator is moreover adapted to the filtration. -/
def wp_bwd_imp_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
    (∃ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u) ∧
    ∀ u v : Tuple Ω n m d N,
      IsSolution P 𝓕 T N ξ₀ gen W u → IsSolution P 𝓕 T N ξ₀ gen W v → u.AEEq P v

/-- The sentence after (2.3) (arXiv v3, l. 1163–1164): if (2.3) with `λ = 1` has exactly one
solution in `𝒮_N` for all sources, then (2.1) has exactly one solution in `𝒮_N`. -/
def lambda_one_implies : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∀ N : ℕ, 1 ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
    (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ 1 ξ₀ gen s W u) ∧
      ∀ u v : Tuple Ω n m d N,
        InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ 1 ξ₀ gen s W u →
        InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ 1 ξ₀ gen s W v → u.AEEq P v) →
    (∃ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u) ∧
    ∀ u v : Tuple Ω n m d N,
      IsSolution P 𝓕 T N ξ₀ gen W u → IsSolution P 𝓕 T N ξ₀ gen W v → u.AEEq P v

/-- Remark 2.1 (arXiv v3, l. 888–896): a driving martingale need not have the predictable
representation property. There are a setting, a driving martingale `W` and a square-integrable
`ℝ^m`-valued grid martingale `U` for which no adapted square-integrable `Z` gives
`ΔU_i = Z_i ΔW_i` for every `i < N`. -/
def rmk21_no_prp : Prop :=
  ∃ (m d : ℕ), 0 < m ∧ 0 < d ∧ ∃ T : ℝ, 0 < T ∧ ∃ N : ℕ, 1 ≤ N ∧
  ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
  ∃ (𝓕 : Filtration ℝ m0) (W : Fin (N + 1) → Ω → Vec d), IsDrivingMartingale P 𝓕 T N W ∧
  ∃ U : Fin (N + 1) → Ω → Vec m, GridAdaptedL2 P 𝓕 T N U ∧ IsGridMartingale P 𝓕 T N U ∧
    ¬ ∃ Z : Fin N → Ω → Mat m d, GridAdaptedL2 P 𝓕 T N Z ∧
      ∀ i : Fin N, increment U i =ᵐ[P] fun ω => Mat.mulVec (Z i ω) (increment W i ω)

/-- Remark 2.1 (arXiv v3, l. 903–911): if the driving martingale `W` has the predictable
representation property and the grid σ-algebras are those of the augmented filtration generated
by `W` and an independent initial σ-algebra `𝓖`, then the martingale component `M` of every
4-tuple in `𝒮_N` vanishes. -/
def rmk21_prp_M_zero : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T → ∀ N : ℕ, 1 ≤ N →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (W : Fin (N + 1) → Ω → Vec d), IsDrivingMartingale P 𝓕 T N W →
  (∀ U : Fin (N + 1) → Ω → Vec m, GridAdaptedL2 P 𝓕 T N U → IsGridMartingale P 𝓕 T N U →
    ∃ Z : Fin N → Ω → Mat m d, GridAdaptedL2 P 𝓕 T N Z ∧
      ∀ i : Fin N, increment U i =ᵐ[P] fun ω => Mat.mulVec (Z i ω) (increment W i ω)) →
  (∃ 𝓖 : MeasurableSpace Ω, 𝓖 ≤ m0 ∧
    Indep 𝓖 (⨆ j : Fin (N + 1), MeasurableSpace.comap (W j) inferInstance) P ∧
    ∀ i : Fin (N + 1), 𝓕 (gridTime T N i) =
      𝓖 ⊔ (⨆ (j : Fin (N + 1)) (_ : j ≤ i), MeasurableSpace.comap (W j) inferInstance)
        ⊔ MeasurableSpace.generateFrom {A | MeasurableSet[m0] A ∧ P A = 0}) →
  ∀ u : Tuple Ω n m d N, InSN P 𝓕 T N W u → ∀ i : Fin (N + 1), u.M i =ᵐ[P] 0

/-- Remark 2.1 (arXiv v3, l. 903–906), the example as printed, read coordinatewise: a driving
martingale in `ℝ^d` each coordinate of whose increments takes at most two values almost surely,
with increments independent of the past of `W`, has, for the augmented filtration generated by
`W` and an independent `𝓖`, the predictable representation property for `ℝ^m`-valued grid
martingales. -/
def rmk21_bernoulli_prp : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ T : ℝ, 0 < T → ∀ N : ℕ, 1 ≤ N →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (W : Fin (N + 1) → Ω → Vec d), IsDrivingMartingale P 𝓕 T N W →
  (∀ (i : Fin N) (k : Fin d), ∃ a b : ℝ, ∀ᵐ ω ∂P,
    increment W i ω k = a ∨ increment W i ω k = b) →
  (∀ i : Fin N, Indep (MeasurableSpace.comap (increment W i) inferInstance)
    (⨆ (j : Fin (N + 1)) (_ : j ≤ i.castSucc), MeasurableSpace.comap (W j) inferInstance) P) →
  (∃ 𝓖 : MeasurableSpace Ω, 𝓖 ≤ m0 ∧
    Indep 𝓖 (⨆ j : Fin (N + 1), MeasurableSpace.comap (W j) inferInstance) P ∧
    ∀ i : Fin (N + 1), 𝓕 (gridTime T N i) =
      𝓖 ⊔ (⨆ (j : Fin (N + 1)) (_ : j ≤ i), MeasurableSpace.comap (W j) inferInstance)
        ⊔ MeasurableSpace.generateFrom {A | MeasurableSet[m0] A ∧ P A = 0}) →
  ∀ U : Fin (N + 1) → Ω → Vec m, GridAdaptedL2 P 𝓕 T N U → IsGridMartingale P 𝓕 T N U →
    ∃ Z : Fin N → Ω → Mat m d, GridAdaptedL2 P 𝓕 T N Z ∧
      ∀ i : Fin N, increment U i =ᵐ[P] fun ω => Mat.mulVec (Z i ω) (increment W i ω)

/-- Remark 2.1 (arXiv v3, l. 903–906), the example in dimension one: `rmk21_bernoulli_prp`
for a real driving martingale (`d = 1`). -/
def rmk21_bernoulli_prp_dim_one : Prop :=
  ∀ m : ℕ, 0 < m → ∀ T : ℝ, 0 < T → ∀ N : ℕ, 1 ≤ N →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (W : Fin (N + 1) → Ω → Vec 1), IsDrivingMartingale P 𝓕 T N W →
  (∀ (i : Fin N) (k : Fin 1), ∃ a b : ℝ, ∀ᵐ ω ∂P,
    increment W i ω k = a ∨ increment W i ω k = b) →
  (∀ i : Fin N, Indep (MeasurableSpace.comap (increment W i) inferInstance)
    (⨆ (j : Fin (N + 1)) (_ : j ≤ i.castSucc), MeasurableSpace.comap (W j) inferInstance) P) →
  (∃ 𝓖 : MeasurableSpace Ω, 𝓖 ≤ m0 ∧
    Indep 𝓖 (⨆ j : Fin (N + 1), MeasurableSpace.comap (W j) inferInstance) P ∧
    ∀ i : Fin (N + 1), 𝓕 (gridTime T N i) =
      𝓖 ⊔ (⨆ (j : Fin (N + 1)) (_ : j ≤ i), MeasurableSpace.comap (W j) inferInstance)
        ⊔ MeasurableSpace.generateFrom {A | MeasurableSet[m0] A ∧ P A = 0}) →
  ∀ U : Fin (N + 1) → Ω → Vec m, GridAdaptedL2 P 𝓕 T N U → IsGridMartingale P 𝓕 T N U →
    ∃ Z : Fin N → Ω → Mat m 1, GridAdaptedL2 P 𝓕 T N Z ∧
      ∀ i : Fin N, increment U i =ᵐ[P] fun ω => Mat.mulVec (Z i ω) (increment W i ω)

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version), with the drift term of
its proof, as printed, read literally: the statement of `stab_exp` for the solution space of
Definition 2.1 on `[0, T]` and a family `N ↦ W^N` of driving martingales on `[0, T]`, one for
each grid, given with the space, the filtration and the generator, before `N₀` and `C`; `u` and
`u'` are the grid tuples of the two solutions. -/
def stab_exp_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (s : Sources Ω n m d N) (ξ₀ : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M → s.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀ →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X Y Z M) →
  ∀ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m)
    (gen' : Generator Ω n m d) (s' : Sources Ω n m d N) (ξ₀' : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' → gen'.IsMeasurable (m0 := m0) T →
    CoeffIntegrability P 𝓕 T gen' → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X' Y' Z' M') →
  ∀ u u' : Tuple Ω n m d N, Bridges.literalTuple T N X Y Z M = u →
    Bridges.literalTuple T N X' Y' Z' M' = u' →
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

/-- Proposition 2.4 of the journal version (Proposition 2.1 of arXiv v3) as the journal prints
it, read literally: the statement of `stab_exp_journal` for the solution space of Definition 2.1
on `[0, T]` and a family `N ↦ W^N` of driving martingales on `[0, T]`, given before `N₀`
and `C`; `u` and `u'` are the grid tuples of the two solutions. -/
def stab_exp_journal_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (s : Sources Ω n m d N) (ξ₀ : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M → s.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀ →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X Y Z M) →
  ∀ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m)
    (gen' : Generator Ω n m d) (s' : Sources Ω n m d N) (ξ₀' : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' → gen'.IsMeasurable (m0 := m0) T →
    CoeffIntegrability P 𝓕 T gen' → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X' Y' Z' M') →
  ∀ u u' : Tuple Ω n m d N, Bridges.literalTuple T N X Y Z M = u →
    Bridges.literalTuple T N X' Y' Z' M' = u' →
  errorSq P T N u u' ≤ ENNReal.ofReal C *
    (meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
      + meanSq P (fun ω => lam • (gen.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))
          - gen'.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))) + s.η ω - s'.η ω)
      + ∑ i : Fin N,
          (meanSq P (fun ω => lam • (gen.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.γ i ω - s'.γ i ω)
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i)) + s.φ i ω - s'.φ i ω))
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.ψ i ω - s'.ψ i ω)
              * ENNReal.ofReal (stepSize T N)))

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) as printed, read literally:
the statement of `uniqueness_bwd_imp` for the solution space of Definition 2.1 on `[0, T]` and a
family `N ↦ W^N` of driving martingales on `[0, T]`, given before `N₀`; two solutions agree
almost surely at every grid time. -/
def uniqueness_bwd_imp_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
  ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m),
    Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X Y Z M) →
    Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X' Y' Z' M') →
    (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) as printed, read literally: the
statement of `wp_bwd_imp` for the solution space of Definition 2.1 on `[0, T]` and a family
`N ↦ W^N` of driving martingales on `[0, T]`, given before `N₀`; two solutions agree almost
surely at every grid time. -/
def wp_bwd_imp_literal : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
    (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
      SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M)) ∧
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
      (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
      SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M) →
      Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
      SolvesScheme P T N ξ₀ gen (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X' Y' Z' M') →
      (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')

/-- The statement of `uniqueness_bwd_imp_literal` for generators that are also adapted
(`Generator.IsAdapted`): the correction of the literal reading. -/
def uniqueness_bwd_imp_literal_adapted : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen → gen.IsAdapted 𝓕 T →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
  ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m),
    Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X Y Z M) →
    Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
      (Bridges.literalTuple T N X' Y' Z' M') →
    (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version), with the drift term of
its proof, as printed, read literally with one driver: the statement of `stab_exp_literal` for a
single driving martingale `W` on `[0, T]` that serves every grid `π_N`, given with the space, the
filtration and the generator, before `N₀` and `C`. -/
def stab_exp_single : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (s : Sources Ω n m d N) (ξ₀ : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N W X Y Z M → s.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀ →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X Y Z M) →
  ∀ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m)
    (gen' : Generator Ω n m d) (s' : Sources Ω n m d N) (ξ₀' : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N W X' Y' Z' M' → gen'.IsMeasurable (m0 := m0) T →
    CoeffIntegrability P 𝓕 T gen' → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X' Y' Z' M') →
  ∀ u u' : Tuple Ω n m d N, Bridges.literalTuple T N X Y Z M = u →
    Bridges.literalTuple T N X' Y' Z' M' = u' →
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

/-- Proposition 2.4 of the journal version (Proposition 2.1 of arXiv v3) as the journal prints
it, read literally with one driver: the statement of `stab_exp_journal_literal` for a single
driving martingale `W` on `[0, T]` that serves every grid `π_N`, given before `N₀` and `C`. -/
def stab_exp_journal_single : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
  ∀ W : ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
  ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
    (s : Sources Ω n m d N) (ξ₀ : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N W X Y Z M → s.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀ →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X Y Z M) →
  ∀ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d) (M' : ℝ → Ω → Vec m)
    (gen' : Generator Ω n m d) (s' : Sources Ω n m d N) (ξ₀' : Ω → Vec n),
    Bridges.LiteralInSN P 𝓕 T N W X' Y' Z' M' → gen'.IsMeasurable (m0 := m0) T →
    CoeffIntegrability P 𝓕 T gen' → s'.Admissible P 𝓕 T N →
    MemL2At P (𝓕 0) ξ₀' →
    SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X' Y' Z' M') →
  ∀ u u' : Tuple Ω n m d N, Bridges.literalTuple T N X Y Z M = u →
    Bridges.literalTuple T N X' Y' Z' M' = u' →
  errorSq P T N u u' ≤ ENNReal.ofReal C *
    (meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
      + meanSq P (fun ω => lam • (gen.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))
          - gen'.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))) + s.η ω - s'.η ω)
      + ∑ i : Fin N,
          (meanSq P (fun ω => lam • (gen.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.γ i ω - s'.γ i ω)
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i)) + s.φ i ω - s'.φ i ω))
              * ENNReal.ofReal (stepSize T N)
            + meanSq P (fun ω => lam • (gen.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
              - gen'.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.ψ i ω - s'.ψ i ω)
              * ENNReal.ofReal (stepSize T N)))

end MVFBSDE.PaperSpec
