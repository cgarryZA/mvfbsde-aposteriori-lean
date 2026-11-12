/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Vectors, matrices and triples with their Euclidean structures

The notation paragraph of the paper (arXiv v3, lines 782–795) equips `ℝ^k` with the Euclidean
inner product, the matrices `ℝ^{k×l}` with the trace inner product `⟨z₁, z₂⟩ = tr(z₁^* z₂)`, and
the triples `θ = (x, y, z) ∈ ℝ^n × ℝ^m × ℝ^{m×d}` with the sum of the three inner products.

* `MVFBSDE.Vec k` is `ℝ^k` with the Euclidean structure.
* `MVFBSDE.Mat k l` is `ℝ^{k×l}`, realised as the Euclidean space over the index pairs, so that its
  norm is the Frobenius norm and its inner product the trace inner product
  (`MVFBSDE.Mat.inner_eq_trace`). `Mat.ofMatrix` and `Mat.toMatrix` pass to and from `Matrix`.
* `MVFBSDE.Triple n m d` is `ℝ^n × ℝ^m × ℝ^{m×d}`, realised as the Euclidean space over
  `Fin n ⊕ Fin m ⊕ (Fin m × Fin d)` (a copy of `ℝ^{n+m+md}`), so that
  `|θ|² = |x|² + |y|² + |z|²` (`MVFBSDE.Triple.norm_sq_mk`).

The products the paper writes by juxtaposition are `Mat.mulVec` (`z w` for `z ∈ ℝ^{k×l}`,
`w ∈ ℝ^l`), `Mat.leftMul` (`A z` for a real matrix `A`) and `Mat.outer` (`u w^*`).
-/

noncomputable section

open scoped InnerProductSpace

namespace MVFBSDE

/-- The space `ℝ^k` with its Euclidean inner product and norm. -/
abbrev Vec (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- The space `ℝ^{k×l}` of real `k × l` matrices with the trace inner product
`⟨z₁, z₂⟩ = tr(z₁^* z₂)` and the Frobenius norm, as a Euclidean space over the index pairs. -/
abbrev Mat (k l : ℕ) : Type := EuclideanSpace ℝ (Fin k × Fin l)

/-- The space of triples `(x, y, z) ∈ ℝ^n × ℝ^m × ℝ^{m×d}` with the inner product
`⟨θ₁, θ₂⟩ = ⟨x₁, x₂⟩ + ⟨y₁, y₂⟩ + ⟨z₁, z₂⟩`, as a Euclidean space over
`Fin n ⊕ Fin m ⊕ (Fin m × Fin d)`. -/
abbrev Triple (n m d : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin m ⊕ (Fin m × Fin d))

namespace Mat

variable {k l p : ℕ}

/-- The element of `Mat k l` with the entries of a real `k × l` matrix. -/
def ofMatrix (A : Matrix (Fin k) (Fin l) ℝ) : Mat k l := WithLp.toLp 2 fun q => A q.1 q.2

/-- The real `k × l` matrix with the entries of an element of `Mat k l`. -/
def toMatrix (z : Mat k l) : Matrix (Fin k) (Fin l) ℝ := fun i j => z (i, j)

@[simp] lemma ofMatrix_apply (A : Matrix (Fin k) (Fin l) ℝ) (i : Fin k) (j : Fin l) :
    ofMatrix A (i, j) = A i j := rfl

@[simp] lemma toMatrix_apply (z : Mat k l) (i : Fin k) (j : Fin l) :
    toMatrix z i j = z (i, j) := rfl

@[simp] lemma toMatrix_ofMatrix (A : Matrix (Fin k) (Fin l) ℝ) : toMatrix (ofMatrix A) = A := rfl

@[simp] lemma ofMatrix_toMatrix (z : Mat k l) : ofMatrix (toMatrix z) = z := rfl

/-- The product `z w ∈ ℝ^k` of a matrix `z ∈ ℝ^{k×l}` with a vector `w ∈ ℝ^l`. -/
def mulVec (z : Mat k l) (w : Vec l) : Vec k := WithLp.toLp 2 ((toMatrix z).mulVec w)

@[simp] lemma mulVec_apply (z : Mat k l) (w : Vec l) (i : Fin k) :
    mulVec z w i = ∑ j, z (i, j) * w j := rfl

/-- The product `A z ∈ ℝ^{p×l}` of a real `p × k` matrix `A` with `z ∈ ℝ^{k×l}`. -/
def leftMul (A : Matrix (Fin p) (Fin k) ℝ) (z : Mat k l) : Mat p l := ofMatrix (A * toMatrix z)

/-- The outer product `u w^* ∈ ℝ^{k×l}` of `u ∈ ℝ^k` and `w ∈ ℝ^l`. -/
def outer (u : Vec k) (w : Vec l) : Mat k l := ofMatrix (Matrix.vecMulVec u w)

@[simp] lemma outer_apply (u : Vec k) (w : Vec l) (i : Fin k) (j : Fin l) :
    outer u w (i, j) = u i * w j := rfl

/-- The identity matrix `I_k`. -/
def identity (k : ℕ) : Mat k k := ofMatrix 1

/-- The trace inner product: `⟨z₁, z₂⟩ = tr(z₁^* z₂)`. -/
lemma inner_eq_trace (z₁ z₂ : Mat k l) :
    ⟪z₁, z₂⟫_ℝ = Matrix.trace ((toMatrix z₁).transpose * toMatrix z₂) := by
  simp only [PiLp.inner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, toMatrix_apply, Fintype.sum_prod_type, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The norm of `Mat k l` is the Frobenius norm: `|z|² = ∑ᵢⱼ zᵢⱼ²`. -/
lemma norm_sq_eq (z : Mat k l) : ‖z‖ ^ 2 = ∑ i, ∑ j, z (i, j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp

@[simp] lemma mulVec_zero_left (w : Vec l) : mulVec (0 : Mat k l) w = 0 := by
  ext i; simp

@[simp] lemma outer_zero_left (w : Vec l) : outer (0 : Vec k) w = 0 := by
  ext ⟨i, j⟩; simp

lemma mulVec_add_left (z₁ z₂ : Mat k l) (w : Vec l) :
    mulVec (z₁ + z₂) w = mulVec z₁ w + mulVec z₂ w := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

lemma mulVec_sub_left (z₁ z₂ : Mat k l) (w : Vec l) :
    mulVec (z₁ - z₂) w = mulVec z₁ w - mulVec z₂ w := by
  ext i; simp [sub_mul, Finset.sum_sub_distrib]

/-- `Mat.mulVec` as a continuous bilinear map, the form in which conditional expectations pull
out a factor that is measurable for the conditioning σ-algebra. -/
def mulVecL : Mat k l →L[ℝ] Vec l →L[ℝ] Vec k :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ mulVec mulVec_add_left
        (fun c z w => by ext i; simp [Finset.mul_sum, mul_assoc])
        (fun z w₁ w₂ => by ext i; simp [mul_add, Finset.sum_add_distrib])
        (fun c z w => by ext i; simp [Finset.mul_sum, mul_left_comm]))

@[simp] lemma mulVecL_apply (z : Mat k l) (w : Vec l) : mulVecL z w = mulVec z w := rfl

end Mat

namespace Triple

variable {n m d : ℕ}

/-- The triple `(x, y, z)`. -/
def mk (x : Vec n) (y : Vec m) (z : Mat m d) : Triple n m d :=
  WithLp.toLp 2 (Sum.elim (fun i => x i) (Sum.elim (fun i => y i) fun q => z q))

/-- The first component `x` of a triple `(x, y, z)`. -/
def x (θ : Triple n m d) : Vec n := WithLp.toLp 2 fun i => θ (Sum.inl i)

/-- The second component `y` of a triple `(x, y, z)`. -/
def y (θ : Triple n m d) : Vec m := WithLp.toLp 2 fun i => θ (Sum.inr (Sum.inl i))

/-- The third component `z` of a triple `(x, y, z)`. -/
def z (θ : Triple n m d) : Mat m d := WithLp.toLp 2 fun q => θ (Sum.inr (Sum.inr q))

@[simp] lemma x_mk (x : Vec n) (y : Vec m) (z : Mat m d) : (mk x y z).x = x := rfl

@[simp] lemma y_mk (x : Vec n) (y : Vec m) (z : Mat m d) : (mk x y z).y = y := rfl

@[simp] lemma z_mk (x : Vec n) (y : Vec m) (z : Mat m d) : (mk x y z).z = z := rfl

@[simp] lemma mk_x_y_z (θ : Triple n m d) : mk θ.x θ.y θ.z = θ := by
  ext (i | i | q) <;> rfl

@[simp] lemma mk_zero : mk (0 : Vec n) (0 : Vec m) (0 : Mat m d) = 0 := by
  ext (i | i | q) <;> rfl

lemma mk_sub (x₁ x₂ : Vec n) (y₁ y₂ : Vec m) (z₁ z₂ : Mat m d) :
    mk x₁ y₁ z₁ - mk x₂ y₂ z₂ = mk (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext (i | i | q) <;> rfl

/-- The inner product of triples is the sum of the inner products of the components. -/
lemma inner_mk (x₁ x₂ : Vec n) (y₁ y₂ : Vec m) (z₁ z₂ : Mat m d) :
    ⟪mk x₁ y₁ z₁, mk x₂ y₂ z₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  rw [add_assoc]
  rfl

/-- The norm of triples is the Euclidean product norm: `|θ|² = |x|² + |y|² + |z|²`. -/
lemma norm_sq_mk (x : Vec n) (y : Vec m) (z : Mat m d) :
    ‖mk x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_mk]

/-- `Triple.mk` as a continuous linear map on the product. -/
def mkL : (Vec n × Vec m × Mat m d) →L[ℝ] Triple n m d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => mk p.1 p.2.1 p.2.2
      map_add' := fun p q => by ext (i | i | r) <;> rfl
      map_smul' := fun c p => by ext (i | i | r) <;> rfl }

@[simp] lemma mkL_apply (p : Vec n × Vec m × Mat m d) : mkL p = mk p.1 p.2.1 p.2.2 := rfl

lemma continuous_mk : Continuous fun p : Vec n × Vec m × Mat m d => mk p.1 p.2.1 p.2.2 :=
  mkL.continuous

end Triple

end MVFBSDE
