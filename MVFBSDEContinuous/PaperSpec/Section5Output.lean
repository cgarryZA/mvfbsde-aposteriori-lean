/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5

/-!
# The rate of (5.5) for the outputs of the hybrid algorithm

The true error (5.5) of Section 5.1 (arXiv v3, lines 3478–3492) read for the numerical solutions
that the Picard iteration with least-squares Monte Carlo regression of lines 3400–3464 produces,
rather than for every member of the approximation class (5.3) (`PaperSpec.lq_true_error`).

An output on `π_N` is the pair of final weights `(α^P, β^P)` of `P ≥ 1` Picard updates
(`IsPicardIteration`) with a sample size `Λ ≥ 1`, from some initial guess `α^0` and some values
`ΔW^{p,λ}_i` of the sample increments. The paper draws the increments as independent copies of
`ΔW_i`; `IsPicardIteration` takes their values as given, so the statement covers every
realisation of the samples.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- The true error (5.5) (lines 3478–3492) for outputs of the hybrid algorithm: as
`lq_true_error`, for a family of weights `(α^N, β^N)` such that, for every `N ≥ 1`, `(α^N, β^N)`
are the final weights of `P ≥ 1` Picard updates with least-squares regression (lines 3400–3464)
with some sample size `Λ ≥ 1`, initial guess and sample increments, the two sides differ by
`O(N^{-2})`, the constant depending on the family. -/
def lq_true_error_output : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ (K : ℕ → ℕ), (∀ N, 3 ≤ K N) → ∀ (xmin xmax : ℝ) (a b : ∀ N : ℕ, Fin N → Fin (K N) → ℝ),
    (∀ N : ℕ, 1 ≤ N → ∃ Λ Pc : ℕ, 1 ≤ Λ ∧ 1 ≤ Pc ∧
      ∃ (α β : Fin (Pc + 1) → Fin N → Fin (K N) → ℝ) (dW : Fin Pc → Fin N → Fin Λ → ℝ),
        IsPicardIteration cα s x0 cx h cg T N (K N) Λ Pc (indicatorBasis xmin xmax (K N)) α β dW ∧
        a N = α (Fin.last Pc) ∧ b N = β (Fin.last Pc)) →
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (a N i)
      let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (b N i)
      let Xh := hybridX cα s x0 T N yh w
      let Yh := hybridY cα s x0 cg T N yh w
      let Zh := hybridZ cα s x0 T N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
      let XMS := lqXMS cα s x0 cx h cg T m N w
      let lhs := errGridAt P T N X Y
        (fun i _ => oneMat (s * lqEta cα cx cg T (gridTime T N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta cα cx cg T (gridTime T N i) * XMS i ω
            + lqXi cα cx h cg T m (gridTime T N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i) - Zh i ω)
          * ENNReal.ofReal (stepSize T N)
      lhs ≤ rhs + ENNReal.ofReal (C / (N : ℝ) ^ 2) ∧ rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)

end MVFBSDE.PaperSpec
