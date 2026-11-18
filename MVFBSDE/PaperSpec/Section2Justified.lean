/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Inherited

/-!
# Proposition 2.4 with the constant of Proposition 2.1, adapted coefficients

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) takes for `N₀` the natural
number of Proposition 2.1 and asserts a `c₀ ∈ (0, 1)` depending only on `T, L, G, α, β₁, β₂`. Its
proof obtains `c₀` from the constant `C` of Proposition 2.1, which it applies as a constant
depending only on the constants of (H.1); Remark 3.1 (Remark 3.3 of the journal version) says
the same of that constant. So the
constant `C` of Proposition 2.1 is chosen from the constants, and the threshold `N₀` is one from
which the estimate of Proposition 2.1 holds with that `C`.

* `UniformStabilityAdapted n m T G α β₁ β₂ L C`: for every dimension `d`, probability space and
  adapted generator satisfying the hypotheses of Proposition 2.1 with these constants, the
  estimate of Proposition 2.1 with adapted coefficients holds with the constant `C` from some
  threshold.
* `stab_exp_dependence_adapted`: Proposition 2.1 with adapted coefficients and a constant chosen
  from `n, m, T, G, α, β₁, β₂, L` alone.
* `moc_bwd_imp_dependence_inherited_adapted`: Proposition 2.4 with adapted coefficients, the
  constant `C` of Proposition 2.1 and `c₀` chosen from the constants, and the continuation step
  asserted from every threshold of Proposition 2.1 with that constant.
-/

namespace MVFBSDE.PaperSpec

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The estimate of Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version) with
adapted coefficients holds with the constant `C` for the constants `T, G, α, β₁, β₂, L`: for every
dimension `d`, probability space and adapted generator satisfying its hypotheses with these
constants, there is a threshold `N₀ ≥ 1` from which `StabilityFromAdapted` holds with `C`. -/
def UniformStabilityAdapted (n m : ℕ) (T : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (α β₁ β₂ L C : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen → gen.IsAdapted 𝓕 T →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version) with adapted
coefficients, with what its constant depends on (the proof of Proposition 2.4 and Remark 3.1 of
arXiv v3, Remark 3.3 of the journal version):
one `C > 0`, chosen from `T, G, α, β₁, β₂, L`, serves every dimension `d`, probability space and
adapted generator satisfying its hypotheses with these constants. -/
def stab_exp_dependence_adapted : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ C : ℝ, 0 < C ∧ UniformStabilityAdapted n m T G α β₁ β₂ L C

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) with adapted
coefficients, with what `c₀` depends on and `N₀` the number of Proposition 2.1: there are a
constant `C > 0` of Proposition 2.1 and `c₀ ∈ (0, 1)`, both chosen from `T, G, α, β₁, β₂, L`,
such that the estimate of Proposition 2.1 holds with `C` from some threshold for every adapted
generator satisfying its hypotheses, and for every space, adapted generator satisfying (H.1),
threshold `N₀ ≥ 1` from which that estimate holds with `C`, `N ≥ N₀` and `λ₀ ∈ [0, 1)`, unique
solvability of (2.3) at `λ₀` for all sources gives it at every `λ ∈ [λ₀, λ₀ + c₀] ∩ [0, 1]`. -/
def moc_bwd_imp_dependence_inherited_adapted : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ C : ℝ, 0 < C ∧ ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  UniformStabilityAdapted n m T G α β₁ β₂ L C ∧
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted 𝓕 T →
  ∀ N₀ : ℕ, 1 ≤ N₀ → StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C →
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
