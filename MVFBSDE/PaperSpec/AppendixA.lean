/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Statements of Appendix A

The claims of Appendix A of the paper, each a closed proposition written from the printed
statement.
-/

namespace MVFBSDE.PaperSpec

open Finset

/-- Lemma A.1, the discrete Grönwall inequality in summation form: if nonnegative sequences
`y`, `g` and a constant `c ≥ 0` satisfy `y n ≤ c + ∑_{k<n} g k * y k` for every `n`, then
`y k ≤ c * exp (∑_{j<n} g j)` for every `n` and every `k` with `1 ≤ k ≤ n`. -/
def lemma_gronwall : Prop :=
  ∀ (y g : ℕ → ℝ) (c : ℝ), (∀ n, 0 ≤ y n) → (∀ n, 0 ≤ g n) → 0 ≤ c →
    (∀ n, y n ≤ c + ∑ k ∈ range n, g k * y k) →
    ∀ n, ∀ k ∈ Icc 1 n, y k ≤ c * Real.exp (∑ j ∈ range n, g j)

end MVFBSDE.PaperSpec
