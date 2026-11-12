/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The spectral norm of a real matrix

Remark 3.1 of the paper (arXiv v3) lets a constant depend on the spectral norms of `G`, of
`(G^*G)^{-1}G^*` and of `(GG^*)^{-1}G`. `MVFBSDE.specNorm A` is the spectral norm of a real
matrix `A`: the operator norm of the linear map `ℝ^l → ℝ^k` it defines between Euclidean spaces.
-/

noncomputable section

namespace MVFBSDE

/-- The spectral norm of a real `k × l` matrix: the operator norm of the linear map between the
Euclidean spaces `ℝ^l → ℝ^k` that it defines. -/
def specNorm {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

end MVFBSDE
