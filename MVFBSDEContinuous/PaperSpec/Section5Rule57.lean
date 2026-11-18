/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5OutputRobust
import Mathlib.Probability.ProductMeasure

/-!
# The rate of (5.5) for the outputs of the hybrid algorithm under the parameter rule (5.7)

The true error (5.5) of Section 5.1 (arXiv v3, lines 3478–3492) read for the numerical solutions
that the hybrid algorithm of lines 3400–3464 produces when its parameters follow the rule (5.7)
(lines 3540–3547): the refinement index `j` fixes the number of time steps `N_j`, the number of
indicator functions `K_j ≈ N_j/2` on the computational interval `[0, 2]` and the sample size
`Λ_j ≈ N_j^l`, `l ∈ {3, 4, 5}`; the initial guess is the constant `1/K_j` (the sentence after
(5.7)) and the number `P` of Picard iterations is fixed, independently of `j` (`P = 5`, `10` or
`20` in the experiments that follow).

## What the text supports

The comparison (5.5) is written for "a given numerical solution", whose decoupling fields are
fixed once the weights are computed; the expectations in (5.5) are over the Brownian motion of
the equation, not over the training samples of the regression, and the text never averages over
the training samples (footnote 4 concerns the evaluation of the expectations, not the training).
The experiments are one run of the algorithm for each `j`. So the samples are random, (5.5) is
asserted for the computed output, and the constant of `O(N^{-2})` is that of the realised
sequence of outputs. This is the primary reading `lq_true_error_output_57`: almost surely in the
samples of all refinement levels (independent across levels and Gaussian within, the product law
`samples57`), the realised sequence of outputs satisfies (5.5) with a constant that may depend on
the realisation. Two other readings are stated for comparison: with probability tending to one
in the sense of a bound `C` chosen for each confidence level (`lq_true_error_output_57_prob`),
and almost surely with one constant for all realisations (`lq_true_error_output_57_unif`, the
reading of `lq_true_error_output_ae` restricted to (5.7)).

The paper prints the rule only for `j = 2, …, 9`; a rate as `N → ∞` needs it for every `j ≥ 2`,
and the statements extend it so. The least-squares problems need not have a unique minimiser and
the paper does not say which one is taken; every statement asks for some choice of minimisers.
The model parameters carry the conditions of `lq_true_error` (`c_g` unrestricted).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-! ### The parameter rule (5.7) -/

/-- The number of time steps `N_j = [2 √2^{j-1}]` of the rule (5.7), `[x]` the nearest
integer. -/
def rule57N (j : ℕ) : ℕ := (nkN j).toNat

/-- The number of indicator functions `K_j = max(⌈√2^{j-1}⌉, 3)` of the rule (5.7). -/
def rule57K (j : ℕ) : ℕ := (nkK j).toNat

/-- The sample size `Λ_j = [2 √2^{l(j-1)}]` of the rule (5.7). -/
def rule57Λ (l j : ℕ) : ℕ := (nkΛ l j).toNat

/-- The joint law of the sample increments of all refinement levels `j` under the rule (5.7),
with `P` Picard iterations: independent across levels, and at level `j` the Gaussian law
`sampleLaw` of the increments `ΔW^{p,λ}_i` on `π_{N_j}` with `Λ_j` samples. -/
def samples57 (T : ℝ) (l Pc : ℕ) :
    Measure (∀ j : ℕ, Fin Pc → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ) :=
  Measure.infinitePi fun j => sampleLaw T (rule57N j) (rule57Λ l j) Pc

/-! ### The two sides of (5.5) -/

/-- The left side of (5.5) (lines 3478–3492): the squared grid error of the hybrid scheme (5.3)
with the indicator basis of `K` functions on `[x_min, x_max]` and weights `a`, `b`, against the
solution `(X, Y)` of (5.1), with `Z` at the grid times given by its explicit version `σ η_t`. -/
def lqTrueErr (x0 T cα s cx _h cg : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (N K : ℕ)
    (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ) : ℝ≥0∞ :=
  let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
  let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
  let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (b i)
  errGridAt P T N X Y
    (fun i _ => oneMat (s * lqEta cα cx cg T (gridTime T N i)))
    (fun i ω => oneVec (hybridX cα s x0 T N yh w i ω))
    (fun i ω => oneVec (hybridY cα s x0 cg T N yh w i ω))
    (fun i ω => oneMat (hybridZ cα s x0 T N yh zh w i ω))

/-- The right side of (5.5) without its remainder (lines 3478–3492): the error of the hybrid
scheme measured against the Euler reference `X^MS` and the explicit fields `η`, `ξ`, `σ η`. -/
def lqRefErr (x0 T cα s cx h cg : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : BrownianSetting P 1) (Y : ℝ → Ω → Vec 1) (N K : ℕ)
    (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ) : ℝ≥0∞ :=
  let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
  let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
  let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (b i)
  let Xh := hybridX cα s x0 T N yh w
  let Yh := hybridY cα s x0 cg T N yh w
  let Zh := hybridZ cα s x0 T N yh zh w
  let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
  let XMS := lqXMS cα s x0 cx h cg T m N w
  (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
      + meanSq P (fun ω => lqEta cα cx cg T (gridTime T N i) * XMS i ω
        + lqXi cα cx h cg T m (gridTime T N i) - Yh i ω))
    + ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i) - Zh i ω)
      * ENNReal.ofReal (stepSize T N)

/-- The two sides of (5.5) on `π_N` are within `C/N²` of each other. -/
def LqRateBound (x0 T cα s cx h cg : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (N K : ℕ)
    (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ) (C : ℝ) : Prop :=
  lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b
      ≤ lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b + ENNReal.ofReal (C / (N : ℝ) ^ 2) ∧
    lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b
      ≤ lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b + ENNReal.ofReal (C / (N : ℝ) ^ 2)

/-! ### Outputs under the rule (5.7) -/

/-- `(a, b)` are final weights of the hybrid algorithm at refinement level `j` of the rule
(5.7): `P` Picard updates with least-squares regression (lines 3400–3464) on `π_{N_j}`, with
`K_j` indicator functions on `[0, 2]`, the sample increments `dW` of `Λ_j` samples, and the
initial guess `α^0 = 1/K_j` (the sentences around (5.7)). -/
def IsOutput57 (x0 T cα s cx h cg : ℝ) (l Pc j : ℕ)
    (dW : Fin Pc → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ)
    (a b : Fin (rule57N j) → Fin (rule57K j) → ℝ) : Prop :=
  ∃ α β : Fin (Pc + 1) → Fin (rule57N j) → Fin (rule57K j) → ℝ,
    IsPicardIteration cα s x0 cx h cg T (rule57N j) (rule57K j) (rule57Λ l j) Pc
      (indicatorBasis 0 2 (rule57K j)) α β dW ∧
    α 0 = (fun _ _ => 1 / (rule57K j : ℝ)) ∧ α (Fin.last Pc) = a ∧ β (Fin.last Pc) = b

/-- The true error (5.5) (lines 3478–3492) for the outputs of the hybrid algorithm under the
rule (5.7), almost surely with a constant depending on the realisation: for `l ∈ {3, 4, 5}` and
`P ≥ 1` Picard iterations, for almost every realisation of the sample increments of all
refinement levels (`samples57`), there are a constant `C` and, at every level `j ≥ 2`, final
weights of the algorithm (`IsOutput57`) whose two sides of (5.5) differ by at most `C/N_j²`. -/
def lq_true_error_output_57 : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc →
    ∀ᵐ dW ∂(samples57 T l Pc), ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j (dW j) a b ∧
        LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C

/-- The true error (5.5) (lines 3478–3492) for the outputs of the hybrid algorithm under the
rule (5.7), in probability: for `l ∈ {3, 4, 5}`, `P ≥ 1` and every `ε > 0` there is a constant
`C` such that at every level `j ≥ 2` the samples for which no choice of the final weights of the
algorithm has the two sides of (5.5) within `C/N_j²` have probability at most `ε`. -/
def lq_true_error_output_57_prob : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      sampleLaw T (rule57N j) (rule57Λ l j) Pc {dW | ¬ ∃ a b,
        IsOutput57 x0 T cα s cx h cg l Pc j dW a b ∧
          LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C}
        ≤ ENNReal.ofReal ε

/-- The true error (5.5) (lines 3478–3492) for the outputs of the hybrid algorithm under the
rule (5.7), almost surely with one constant: for `l ∈ {3, 4, 5}` and `P ≥ 1` there is a constant
`C` such that at every level `j ≥ 2`, for almost every realisation of the sample increments,
some final weights of the algorithm have the two sides of (5.5) within `C/N_j²`. -/
def lq_true_error_output_57_unif : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc →
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j → ∀ᵐ dW ∂(sampleLaw T (rule57N j) (rule57Λ l j) Pc),
      ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j dW a b ∧
        LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C

end MVFBSDE.PaperSpec
