/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Matrices of the Riccati recursion for the linear system at `λ = 0`

For `G ∈ ℝ^{m×n}` the matrix `K = G G^*` is symmetric positive semidefinite, so
`K = U diag(κ) U^*` with `U` orthogonal and `κ ≥ 0`. Matrices of the form
`D(f) = U diag(f) U^*` commute with each other and with `K`, and multiply entrywise in `f`; the
Riccati recursion of the linear system (2.3) at `λ = 0` keeps its matrices of the form
`P = D(r) G` with `r ≥ 0`, and then `I + c P G^* = D(1 + c r κ)` is invertible for `c ≥ 0`.

* `MVFBSDE.Riccati.D G f` is `U diag(f) U^*`, and `MVFBSDE.Riccati.κ G` the eigenvalues of `K`.
* `MVFBSDE.Riccati.one_add_smul_mul_D_inv`: `(I + c D(r) G G^*) D(1 / (1 + c r κ)) = I`.
* `MVFBSDE.Riccati.one_add_smul_mul_D_step`:
  `(I + c D(r) G G^*) D((r + e) / (1 + c r κ)) G = D(r) G + e G`.
-/

noncomputable section

open Matrix

namespace MVFBSDE.Riccati

variable {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)

lemma posSemidef_mul_transpose : (G * Gᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G

/-- The orthogonal matrix of eigenvectors of `G G^*`. -/
def U : Matrix (Fin m) (Fin m) ℝ := (posSemidef_mul_transpose G).isHermitian.eigenvectorUnitary

/-- The eigenvalues `κ ≥ 0` of `G G^*`. -/
def κ : Fin m → ℝ := (posSemidef_mul_transpose G).isHermitian.eigenvalues

/-- The matrix `U diag(f) U^*`. -/
def D (f : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := U G * diagonal f * star (U G)

lemma κ_nonneg (a : Fin m) : 0 ≤ κ G a :=
  (posSemidef_mul_transpose G).eigenvalues_nonneg a

lemma star_U_mul_U : star (U G) * U G = 1 :=
  Unitary.coe_star_mul_self (posSemidef_mul_transpose G).isHermitian.eigenvectorUnitary

lemma U_mul_star_U : U G * star (U G) = 1 :=
  Unitary.coe_mul_star_self (posSemidef_mul_transpose G).isHermitian.eigenvectorUnitary

lemma mul_transpose_eq_D : G * Gᵀ = D G (κ G) := by
  have h := (posSemidef_mul_transpose G).isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [D, U, κ, RCLike.ofReal_real_eq_id] using h

lemma D_mul (f g : Fin m → ℝ) : D G f * D G g = D G (f * g) := by
  simp only [D]
  rw [show U G * diagonal f * star (U G) * (U G * diagonal g * star (U G))
      = U G * diagonal f * (star (U G) * U G) * diagonal g * star (U G) by
    simp only [Matrix.mul_assoc]]
  rw [star_U_mul_U, Matrix.mul_one, Matrix.mul_assoc (U G), diagonal_mul_diagonal]
  rfl

lemma D_one : D G 1 = 1 := by
  simp only [D]
  rw [show (1 : Fin m → ℝ) = fun _ => 1 from rfl, diagonal_one, Matrix.mul_one, U_mul_star_U]

lemma D_add (f g : Fin m → ℝ) : D G (f + g) = D G f + D G g := by
  simp only [D]
  rw [show f + g = fun i => f i + g i from rfl, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]

lemma D_smul (c : ℝ) (f : Fin m → ℝ) : D G (c • f) = c • D G f := by
  simp only [D]
  rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma one_add_smul_D (c : ℝ) (r : Fin m → ℝ) :
    1 + c • (D G r * G * Gᵀ) = D G (1 + c • (r * κ G)) := by
  rw [D_add, D_one, D_smul, ← D_mul, ← mul_transpose_eq_D, Matrix.mul_assoc]

/-- `(I + c D(r) G G^*) D(1 / (1 + c r κ)) = I` for `c ≥ 0` and `r ≥ 0`. -/
lemma one_add_smul_mul_D_inv {c : ℝ} (hc : 0 ≤ c) {r : Fin m → ℝ} (hr : 0 ≤ r) :
    (1 + c • (D G r * G * Gᵀ)) * D G (fun a => 1 / (1 + c * r a * κ G a)) = 1 := by
  rw [one_add_smul_D, D_mul, ← D_one G]
  congr 1
  funext a
  have h : 0 < 1 + c * r a * κ G a := by
    have := mul_nonneg (mul_nonneg hc (hr a)) (κ_nonneg G a); linarith
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The Riccati step: `(I + c D(r) G G^*) D((r + e) / (1 + c r κ)) G = D(r) G + e G` for
`c ≥ 0` and `r ≥ 0`. -/
lemma one_add_smul_mul_D_step {c : ℝ} (hc : 0 ≤ c) {r : Fin m → ℝ} (hr : 0 ≤ r) (e : ℝ) :
    (1 + c • (D G r * G * Gᵀ)) * (D G (fun a => (r a + e) / (1 + c * r a * κ G a)) * G)
      = D G r * G + e • G := by
  rw [← Matrix.mul_assoc, one_add_smul_D, D_mul]
  have h1 : (1 + c • (r * κ G)) * (fun a => (r a + e) / (1 + c * r a * κ G a)) = r + e • 1 := by
    funext a
    have h : 0 < 1 + c * r a * κ G a := by
      have := mul_nonneg (mul_nonneg hc (hr a)) (κ_nonneg G a); linarith
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [h1, D_add, D_smul, D_one, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]

end MVFBSDE.Riccati
