/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section3Setting
import MVFBSDEContinuous.Acceptance.PrintedRefutationsSingle

/-!
# Theorem 3.1 with the setting fixed first, refuted on the Wiener space

Theorem 3.1 as printed, without adaptedness, with the probability space, the filtration and the
driver fixed before the constant (`PaperSpec.error_efficient_discrete_exp_setting` and its
`_literal`, `_single` and `_fixed` forms). One space, one filtration, one driver and one
generator serve every grid: the completed Wiener space with its augmented Brownian filtration,
the Brownian motion `S.W` (on the grids, `S.gridW 1 N`), and `levelGen S = hiddenGrowth
S.levelSign`, whose field reads the sign of the current Brownian increment on the grids
`π_{N_K}`, `N_K = 64^K`, from the window `[1 - 2^{-K}, 1 - 2^{-K-1})` on
(`Examples/LevelSign.lean`). It satisfies (H.1)(2) with `L = 3` and the measurability of (H.1),
with the initial value `0`; it is not adapted.

The zero tuple solves (2.1). The tuple `jumpTuple K`, whose second forward component is `0` up to
the first index `j₀` of the window and `1` after, is deterministic, so it lies in `𝒮_{N_K}`, and
its squared error against the zero solution is at most `1`. Its forward residuals are those of
the triple `tripX` of `Section4Printed.lean` shifted by `2 - hx`: the coefficient at `(0, 1)`
reads `2^{-K} |ΔB_j|` at the odd steps of the window, so the residual at `t_{N-1}` is
`2 - hx_{N-1}`, where `hx_{N-1} ≥ 1 + 2^{-K} ∑ |ΔB_{j₀+2i+1}|` has mean square at least
`(2^{K-2} 𝔼|G|)²` (`meanSq_tripX_ge`). So the estimator is unbounded along `K` while the error
stays at most `1`: no `C` serves every grid.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open Bridges

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The jump tuple -/

/-- The second forward component of `jumpTuple K`: `0` up to `j₀`, then `1`. -/
def jx (K i : ℕ) : ℝ := if i ≤ j0 K then 0 else 1

/-- The forward component `(0, jx_i)` of `jumpTuple K`. -/
def jumpX (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 2 := fun i _ => jx K i • e2

/-- The deterministic tuple `X̂ = (0, jx)`, `Ŷ = Ẑ = M̂ = 0` on `π_{N_K}`. -/
abbrev jumpTuple (K : ℕ) : Tuple Ω 2 1 1 (64 ^ K) :=
  Tuple.ofTriple (jumpX K) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))

lemma jumpTuple_inSN (K : ℕ) (W : Fin (64 ^ K + 1) → Ω → Vec 1) :
    InSN P S.filtration 1 (64 ^ K) W (jumpTuple (Ω := Ω) K) := by
  sorry

end MVFBSDE.Acceptance
