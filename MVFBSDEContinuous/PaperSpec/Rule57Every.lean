/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5Rule57

/-!
# The rate of (5.5) for every output of the hybrid algorithm under the parameter rule (5.7)

The true error (5.5) of Section 5.1 (arXiv v3, lines 3478–3492) read, as in
`lq_true_error_output_57`, for the outputs of the hybrid algorithm of lines 3400–3464 under the
parameter rule (5.7) (lines 3540–3547), almost surely in the samples of all refinement levels and
with a constant that may depend on the realisation, but for every output instead of some output.

The least-squares problems of the algorithm need not have a unique minimiser, and the paper
names no selection: the weight of a cell that holds no sample point is not fixed by any loss.
`lq_true_error_output_57` asks the comparison for some choice of the minimisers at every level;
the statement here asks it for every choice. It is stated to compare the two readings, which
differ only in the selection of minimisers.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- The true error (5.5) (lines 3478–3492) for every output of the hybrid algorithm under the
rule (5.7), almost surely with a constant depending on the realisation: for `l ∈ {3, 4, 5}` and
`P ≥ 1` Picard iterations, for almost every realisation of the sample increments of all
refinement levels (`samples57`), there is a constant `C` such that at every level `j ≥ 2` all
final weights of the algorithm (`IsOutput57`) have the two sides of (5.5) within `C/N_j²`. -/
def lq_true_error_every_output_57 : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc →
    ∀ᵐ dW ∂(samples57 T l Pc), ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      ∀ a b, IsOutput57 x0 T cα s cx h cg l Pc j (dW j) a b →
        LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C

end MVFBSDE.PaperSpec
