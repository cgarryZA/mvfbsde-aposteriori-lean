/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The rate of (5.5) for the outputs of the hybrid algorithm, almost surely in the samples

The true error (5.5) of Section 5.1 (arXiv v3, lines 3478–3492) read for the numerical solutions
that the Picard iteration with least-squares Monte Carlo regression of lines 3400–3464 produces,
with the sample increments random as the paper draws them.

The paper takes the increments `ΔW^{p,λ}_i` to be independent copies of `ΔW_i`, so their law on
`π_N` is the product of centred Gaussian laws with variance `τ_N` (`sampleLaw`). The least-squares
problems of lines 3426–3464 need not have a unique minimiser, and the paper does not say which one
is taken. The comparison of the two sides of (5.5) is required here only for almost every
realisation of the increments and only for some choice of the minimisers, with a constant that
depends neither on `N` nor on the samples.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- The law of the sample increments `(ΔW^{p,λ}_i)` of `P` Picard iterations with `Λ` samples on
`π_N` of `[0, T]` (lines 3400–3464): independent centred Gaussian variables with variance `τ_N`. -/
def sampleLaw (T : ℝ) (N Λ Pc : ℕ) : Measure (Fin Pc → Fin N → Fin Λ → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ =>
    gaussianReal 0 (Real.toNNReal (stepSize T N))

/-- The true error (5.5) (lines 3478–3492) for outputs of the hybrid algorithm, almost surely in
the samples: for indicator functions on a computational interval `[x_min, x_max]`, `x_min < x_max`,
and every choice of the numbers `K_N ≥ 3`, `Λ_N ≥ 1`, `P_N ≥ 1` and of the initial guesses
`α^{0,N}`, there is a constant `C` such that for every `N ≥ 1`, for almost every realisation of the
sample increments (`sampleLaw`), some final weights `(α^P, β^P)` of the `P_N` Picard updates with
least-squares regression (lines 3400–3464) from `α^{0,N}` have the two sides of (5.5) within
`C/N²` of each other. -/
def lq_true_error_output_ae : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ (K Λ Pc : ℕ → ℕ), (∀ N, 3 ≤ K N) → (∀ N, 1 ≤ Λ N) → (∀ N, 1 ≤ Pc N) →
    ∀ (xmin xmax : ℝ), xmin < xmax → ∀ α0 : ∀ N : ℕ, Fin N → Fin (K N) → ℝ,
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ᵐ dW ∂(sampleLaw T N (Λ N) (Pc N)),
      ∃ α β : Fin (Pc N + 1) → Fin N → Fin (K N) → ℝ,
        IsPicardIteration cα s x0 cx h cg T N (K N) (Λ N) (Pc N)
          (indicatorBasis xmin xmax (K N)) α β dW ∧ α 0 = α0 N ∧
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i =>
        weightField (indicatorBasis xmin xmax (K N)) (α (Fin.last (Pc N)) i)
      let zh : Fin N → ℝ → ℝ := fun i =>
        weightField (indicatorBasis xmin xmax (K N)) (β (Fin.last (Pc N)) i)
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
