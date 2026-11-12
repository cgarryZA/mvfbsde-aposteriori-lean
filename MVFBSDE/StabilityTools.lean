/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.AprioriTheorem

/-!
# Tools for the stability estimate of Proposition 2.1

Elementary facts used in the proof of Proposition 2.1 of the paper (arXiv v3; Proposition 2.4
of the journal version).

* Lower bounds `c |x| ≤ |G x|` and `c |y| ≤ |G^* y|`, `c |z| ≤ |G^* z|` for a matrix `G` of
  full rank, according as `G` or `G^*` is injective.
* Discrete Grönwall recursions, forward (`a_{j+1} ≤ R a_j + b_j`) and backward
  (`a_j + e_j ≤ R a_{j+1} + b_j`).
* Young's inequality `|p + τ a|² ≤ (1 + τ/ε)|p|² + τ(ε + τ)|a|²` and its expectation.
* The one-step orthogonal decompositions `𝔼|A + H ΔW_i|² = 𝔼|A|² + τ_N 𝔼|H|²` and
  `𝔼|A + H ΔW_i + μ|² = 𝔼|A|² + τ_N 𝔼|H|² + 𝔼|μ|²` as identities of real integrals.
-/

noncomputable section

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

section Norms

/-- An injective linear map on a finite-dimensional space is bounded below:
`c |x| ≤ |f x|` for some `c > 0`. -/
lemma exists_lower_bound_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F)
    (hf : Function.Injective f) : ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖f x‖ := by
  obtain ⟨K, hK, hA⟩ := (LinearMap.injective_iff_antilipschitz f).1 hf
  have hK' : (0 : ℝ) < K := hK
  refine ⟨1 / K, by positivity, fun x => ?_⟩
  have h := hA.le_mul_norm_sub x 0
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK', mul_comm]
  simpa using h

/-- A real matrix with as many columns as its rank has an injective `mulVec`. -/
lemma Matrix.mulVec_injective_of_rank_eq {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (h : A.rank = l) : Function.Injective A.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
    have : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
    omega
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h2)

/-- `x ↦ A x` on Euclidean spaces is injective when `A` has as many columns as its rank. -/
lemma Matrix.toEuclideanLin_injective_of_rank_eq {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (h : A.rank = l) : Function.Injective (Matrix.toEuclideanLin A) := by
  intro x y hxy
  have h' : A.mulVec (WithLp.ofLp x) = A.mulVec (WithLp.ofLp y) :=
    congrArg WithLp.ofLp hxy
  exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_rank_eq A h h')

/-- `z ↦ A z` on matrices is injective when `A` has as many columns as its rank. -/
lemma Mat.leftMul_injective_of_rank_eq {k l p : ℕ} (A : Matrix (Fin p) (Fin k) ℝ)
    (h : A.rank = k) : Function.Injective (Mat.leftMul (l := l) A) := by
  intro z₁ z₂ hz
  have hm : A * Mat.toMatrix z₁ = A * Mat.toMatrix z₂ := by
    have := congrArg Mat.toMatrix hz
    simpa [Mat.leftMul] using this
  ext ⟨i, j⟩
  have hc : A.mulVec (fun r => z₁ (r, j)) = A.mulVec (fun r => z₂ (r, j)) := by
    funext q
    have := congrFun (congrFun hm q) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (Matrix.mulVec_injective_of_rank_eq A h hc) i

variable {n m : ℕ}

/-- For `G ∈ ℝ^{m×n}` of full rank with `n ≤ m`, `c |x| ≤ |G x|` for some `c > 0`. -/
lemma exists_lower_bound_G (G : Matrix (Fin m) (Fin n) ℝ) (hr : G.rank = min m n)
    (h : n ≤ m) : ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖Matrix.toEuclideanLin G x‖ :=
  exists_lower_bound_of_injective _
    (Matrix.toEuclideanLin_injective_of_rank_eq G (by rw [hr, min_eq_right h]))

/-- For `G ∈ ℝ^{m×n}` of full rank with `m ≤ n`, `c |y| ≤ |G^* y|` and `c |z| ≤ |G^* z|` for
some `c > 0`. -/
lemma exists_lower_bound_Gt (G : Matrix (Fin m) (Fin n) ℝ) (hr : G.rank = min m n)
    (h : m ≤ n) (d : ℕ) : ∃ c > 0, (∀ y, c * ‖y‖ ≤ ‖Matrix.toEuclideanLin G.transpose y‖) ∧
      ∀ z : Mat m d, c * ‖z‖ ≤ ‖Mat.leftMul G.transpose z‖ := by
  have hr' : G.transpose.rank = m := by rw [Matrix.rank_transpose, hr, min_eq_left h]
  obtain ⟨c₁, hc₁, h₁⟩ := exists_lower_bound_of_injective _
    (Matrix.toEuclideanLin_injective_of_rank_eq G.transpose hr')
  obtain ⟨c₂, hc₂, h₂⟩ := exists_lower_bound_of_injective
    (Mat.leftMulL (l := d) G.transpose).toLinearMap
    (Mat.leftMul_injective_of_rank_eq G.transpose hr')
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun y => ?_, fun z => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h₁ y)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (h₂ z)

/-- The column `z_{·j} ∈ ℝ^k` of a matrix `z ∈ ℝ^{k×l}`. -/
def Mat.col {k l : ℕ} (z : Mat k l) (j : Fin l) : Vec k := WithLp.toLp 2 fun r => z (r, j)

/-- `|z|² = ∑_j |z_{·j}|²`. -/
lemma Mat.norm_sq_eq_sum_col {k l : ℕ} (z : Mat k l) : ‖z‖ ^ 2 = ∑ j, ‖Mat.col z j‖ ^ 2 := by
  rw [Mat.norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Mat.col]

/-- `|A z|² = ∑_j |A z_{·j}|²`. -/
lemma Mat.norm_leftMul_sq_eq {k l p : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) (z : Mat k l) :
    ‖Mat.leftMul A z‖ ^ 2 = ∑ j, ‖Matrix.toEuclideanLin A (Mat.col z j)‖ ^ 2 := by
  rw [Mat.norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Mat.leftMul, Mat.col, Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.mulVec,
    dotProduct]

/-- `|A z| ≤ ‖A‖ |z|` on matrices, with the operator norm of `x ↦ A x` on vectors. -/
lemma Mat.norm_leftMul_le {k l p : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) (z : Mat k l) :
    ‖Mat.leftMul A z‖ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ * ‖z‖ := by
  set a := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
  have ha : 0 ≤ a := norm_nonneg _
  have h : ‖Mat.leftMul A z‖ ^ 2 ≤ (a * ‖z‖) ^ 2 := by
    rw [Mat.norm_leftMul_sq_eq, mul_pow, Mat.norm_sq_eq_sum_col, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm (Mat.col z j)
    have h0 : 0 ≤ ‖Matrix.toEuclideanLin A (Mat.col z j)‖ := norm_nonneg _
    calc ‖Matrix.toEuclideanLin A (Mat.col z j)‖ ^ 2 ≤ (a * ‖Mat.col z j‖) ^ 2 :=
          pow_le_pow_left₀ h0 this 2
      _ = a ^ 2 * ‖Mat.col z j‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- A lower bound `c |x| ≤ |A x|` on vectors gives `c |z| ≤ |A z|` on matrices. -/
lemma Mat.lower_bound_leftMul {k l p : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, c * ‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖) (z : Mat k l) :
    c * ‖z‖ ≤ ‖Mat.leftMul A z‖ := by
  have hsq : (c * ‖z‖) ^ 2 ≤ ‖Mat.leftMul A z‖ ^ 2 := by
    rw [Mat.norm_leftMul_sq_eq, mul_pow, Mat.norm_sq_eq_sum_col, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (h (Mat.col z j)) 2
    rwa [mul_pow] at this
  exact (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
    two_ne_zero).1 hsq

end Norms

section Recursions

/-- **Forward discrete Grönwall recursion.** If `a_{j+1} ≤ R a_j + b_j` for `j < N` with
`R ≥ 1`, `b ≥ 0` and `a_0 ≥ 0`, then `a_k ≤ R^N (a_0 + ∑_{j<N} b_j)` for `k ≤ N`. -/
lemma forward_recursion {a b : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R) (hb : ∀ j, 0 ≤ b j)
    (ha0 : 0 ≤ a 0) {N : ℕ} (h : ∀ j < N, a (j + 1) ≤ R * a j + b j) :
    ∀ k ≤ N, a k ≤ R ^ N * (a 0 + ∑ j ∈ range N, b j) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have key : ∀ k ≤ N, a k ≤ R ^ k * (a 0 + ∑ j ∈ range k, b j) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hS : 0 ≤ a 0 + ∑ j ∈ range k, b j :=
        add_nonneg ha0 (sum_nonneg fun j _ => hb j)
      have hRk : 1 ≤ R ^ (k + 1) := one_le_pow₀ hR
      calc a (k + 1) ≤ R * a k + b k := h k (by omega)
        _ ≤ R * (R ^ k * (a 0 + ∑ j ∈ range k, b j)) + R ^ (k + 1) * b k := by
            gcongr
            · exact le_mul_of_one_le_left (hb k) hRk
        _ = R ^ (k + 1) * (a 0 + ∑ j ∈ range (k + 1), b j) := by
            rw [sum_range_succ, pow_succ]; ring
  intro k hk
  have hS : 0 ≤ a 0 + ∑ j ∈ range k, b j := add_nonneg ha0 (sum_nonneg fun j _ => hb j)
  calc a k ≤ R ^ k * (a 0 + ∑ j ∈ range k, b j) := key k hk
    _ ≤ R ^ N * (a 0 + ∑ j ∈ range N, b j) := by
        have h1 : R ^ k ≤ R ^ N := pow_le_pow_right₀ hR hk
        have h2 : ∑ j ∈ range k, b j ≤ ∑ j ∈ range N, b j :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun j _ _ => hb j
        calc R ^ k * (a 0 + ∑ j ∈ range k, b j) ≤ R ^ N * (a 0 + ∑ j ∈ range k, b j) :=
              mul_le_mul_of_nonneg_right h1 hS
          _ ≤ R ^ N * (a 0 + ∑ j ∈ range N, b j) := by gcongr

/-- **Backward discrete Grönwall recursion.** If `a_j + e_j ≤ R a_{j+1} + b_j` for `j < N` with
`R ≥ 1`, `b, e ≥ 0`, then `a_i + ∑_{i ≤ j < N} e_j ≤ R^{N-i} (a_N + ∑_{i ≤ j < N} b_j)`. -/
lemma backward_recursion {a b e : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R) (hb : ∀ j, 0 ≤ b j)
    (he : ∀ j, 0 ≤ e j) {N : ℕ} (h : ∀ j < N, a j + e j ≤ R * a (j + 1) + b j) :
    ∀ i ≤ N, a i + ∑ j ∈ Ico i N, e j ≤ R ^ (N - i) * (a N + ∑ j ∈ Ico i N, b j) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  suffices H : ∀ d i, i + d = N →
      a i + ∑ j ∈ Ico i N, e j ≤ R ^ (N - i) * (a N + ∑ j ∈ Ico i N, b j) by
    intro i hi
    exact H (N - i) i (by omega)
  intro d
  induction d with
  | zero => intro i hi; subst hi; simp
  | succ d ih =>
    intro i hi
    have hiN : i < N := by omega
    have ih' := ih (i + 1) (by omega)
    rw [sum_eq_sum_Ico_succ_bot hiN, sum_eq_sum_Ico_succ_bot hiN]
    have hNi : N - i = (N - (i + 1)) + 1 := by omega
    rw [hNi]
    have hE : 0 ≤ ∑ j ∈ Ico (i + 1) N, e j := sum_nonneg fun j _ => he j
    have hRk : 1 ≤ R ^ (N - (i + 1) + 1) := one_le_pow₀ hR
    calc a i + (e i + ∑ j ∈ Ico (i + 1) N, e j)
        ≤ R * a (i + 1) + b i + R * ∑ j ∈ Ico (i + 1) N, e j := by
          have := h i hiN
          have : ∑ j ∈ Ico (i + 1) N, e j ≤ R * ∑ j ∈ Ico (i + 1) N, e j :=
            le_mul_of_one_le_left hE hR
          linarith
      _ = R * (a (i + 1) + ∑ j ∈ Ico (i + 1) N, e j) + b i := by ring
      _ ≤ R * (R ^ (N - (i + 1)) * (a N + ∑ j ∈ Ico (i + 1) N, b j))
            + R ^ (N - (i + 1) + 1) * b i := by
          gcongr
          exact le_mul_of_one_le_left (hb i) hRk
      _ = R ^ (N - (i + 1) + 1) * (a N + (b i + ∑ j ∈ Ico (i + 1) N, b j)) := by
          rw [pow_succ]; ring

/-- `(1 + κ τ)^N ≤ exp(κ T)` when `N τ = T` and `κ τ ≥ 0`. -/
lemma one_add_pow_le_exp {κ τ T : ℝ} {N : ℕ} (hκτ : 0 ≤ κ * τ) (hNτ : N * τ = T) :
    (1 + κ * τ) ^ N ≤ Real.exp (κ * T) := by
  calc (1 + κ * τ) ^ N ≤ Real.exp (κ * τ) ^ N := by
        gcongr
        linarith [Real.add_one_le_exp (κ * τ)]
    _ = Real.exp (κ * T) := by rw [← Real.exp_nat_mul, ← hNτ]; ring_nf

end Recursions

section Young

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `|p + τ a|² ≤ (1 + τ/ε)|p|² + τ(ε + τ)|a|²` for `ε > 0`, `τ ≥ 0`. -/
lemma norm_add_smul_sq_le (p a : E) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ) :
    ‖p + τ • a‖ ^ 2 ≤ (1 + τ / ε) * ‖p‖ ^ 2 + τ * (ε + τ) * ‖a‖ ^ 2 := by
  have h1 : ‖p + τ • a‖ ≤ ‖p‖ + τ * ‖a‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
  have h2 : ‖p + τ • a‖ ^ 2 ≤ (‖p‖ + τ * ‖a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 2 * τ * ‖p‖ * ‖a‖ ≤ τ / ε * ‖p‖ ^ 2 + τ * ε * ‖a‖ ^ 2 := by
    have hq : 0 ≤ τ / ε * (‖p‖ - ε * ‖a‖) ^ 2 := by positivity
    have e : τ / ε * (‖p‖ - ε * ‖a‖) ^ 2
        = τ / ε * ‖p‖ ^ 2 - 2 * τ * ‖p‖ * ‖a‖ + τ * ε * ‖a‖ ^ 2 := by
      field_simp; ring
    linarith
  nlinarith

omit [NormedSpace ℝ E] in
/-- `|a + b + c|² ≤ 3 (|a|² + |b|² + |c|²)`. -/
lemma norm_add₃_sq_le (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The expectation of `norm_add_smul_sq_le`. -/
lemma integral_norm_add_smul_sq_le {p a : Ω → E} (hp : MemLp p 2 P) (ha : MemLp a 2 P)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ) :
    ∫ ω, ‖p ω + τ • a ω‖ ^ 2 ∂P
      ≤ (1 + τ / ε) * ∫ ω, ‖p ω‖ ^ 2 ∂P + τ * (ε + τ) * ∫ ω, ‖a ω‖ ^ 2 ∂P := by
  have ip := hp.norm.integrable_sq
  have ia := ha.norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ip.const_mul _)
    (ia.const_mul _)]
  exact integral_mono (hp.add (ha.const_smul τ)).norm.integrable_sq
    ((ip.const_mul _).add (ia.const_mul _)) fun ω => norm_add_smul_sq_le _ _ hε hτ

omit [NormedSpace ℝ E] in
/-- The expectation of `norm_add₃_sq_le`. -/
lemma integral_norm_add₃_sq_le {a b c : Ω → E} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hc : MemLp c 2 P) :
    ∫ ω, ‖a ω + b ω + c ω‖ ^ 2 ∂P
      ≤ 3 * (∫ ω, ‖a ω‖ ^ 2 ∂P + ∫ ω, ‖b ω‖ ^ 2 ∂P + ∫ ω, ‖c ω‖ ^ 2 ∂P) := by
  have ia := ha.norm.integrable_sq
  have ib := hb.norm.integrable_sq
  have ic := hc.norm.integrable_sq
  refine (integral_mono ((ha.add hb).add hc).norm.integrable_sq
    (((ia.add ib).add ic).const_mul 3) fun ω => norm_add₃_sq_le (a ω) (b ω) (c ω)).trans_eq ?_
  have e1 := integral_add (ia.add ib) ic
  have e2 := integral_add ia ib
  simp only [Pi.add_apply] at e1 e2 ⊢
  rw [integral_const_mul, e1, e2]

/-- `𝔼|L X|² ≤ ‖L‖² 𝔼|X|²` for a continuous linear map `L`. -/
lemma integral_norm_clm_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {X : Ω → E} (hX : MemLp X 2 P) :
    ∫ ω, ‖L (X ω)‖ ^ 2 ∂P ≤ ‖L‖ ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  rw [← integral_const_mul]
  refine integral_mono (L.comp_memLp' hX).norm.integrable_sq
    (hX.norm.integrable_sq.const_mul _) fun ω => ?_
  have := L.le_opNorm (X ω)
  calc ‖L (X ω)‖ ^ 2 ≤ (‖L‖ * ‖X ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by ring

omit [NormedSpace ℝ E] in
/-- `𝔼|f X|² ≤ K² 𝔼|X|²` for `|f x| ≤ K |x|`. -/
lemma integral_norm_sq_le_of_bound {F : Type*} [NormedAddCommGroup F] (f : E → F) {K : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ K * ‖x‖) {X : Ω → E} (hX : MemLp X 2 P)
    (hfX : MemLp (fun ω => f (X ω)) 2 P) :
    ∫ ω, ‖f (X ω)‖ ^ 2 ∂P ≤ K ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  rw [← integral_const_mul]
  refine integral_mono hfX.norm.integrable_sq (hX.norm.integrable_sq.const_mul _) fun ω => ?_
  calc ‖f (X ω)‖ ^ 2 ≤ (K * ‖X ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf (X ω)) 2
    _ = _ := by ring

/-- `𝔼|c X|² ≤ 𝔼|X|²` for `|c| ≤ 1`. -/
lemma integral_norm_smul_sq_le {X : Ω → E} (hX : MemLp X 2 P) {c : ℝ} (hc : |c| ≤ 1) :
    ∫ ω, ‖c • X ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  refine integral_mono (hX.const_smul c).norm.integrable_sq hX.norm.integrable_sq fun ω => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  have : |c| ^ 2 ≤ 1 := by
    have := abs_nonneg c
    nlinarith
  nlinarith [sq_nonneg ‖X ω‖]

end Young

section OneStep

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
variable {𝓕 : Filtration ℝ m0} {T : ℝ} {N d : ℕ}

/-- **The one-step orthogonal decomposition** with real integrals: for `A ∈ L²(𝓕_{t_i})` and
`H ∈ L²(𝓕_{t_i})`, `𝔼|A + H ΔW_i|² = 𝔼|A|² + τ_N 𝔼|H|²`. -/
lemma integral_norm_add_mulVec_sq [IsFiniteMeasure P] (hT : 0 ≤ T) {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N)
    {A : Ω → Vec k} {H : Ω → Mat k d} (hA : MemL2At P (𝓕 (gridTime T N i)) A)
    (hH : MemL2At P (𝓕 (gridTime T N i)) H) :
    ∫ ω, ‖A ω + Mat.mulVec (H ω) (increment W i ω)‖ ^ 2 ∂P
      = ∫ ω, ‖A ω‖ ^ 2 ∂P + stepSize T N * ∫ ω, ‖H ω‖ ^ 2 ∂P := by
  have h := lintegral_norm_add_mulVec_sq (P := P) (𝓕.le _) hA.1 hH.1 (hW.memLp_increment i)
    (hW.condExp_increment i) (stepSize_nonneg hT N) (hW.condCov i)
  have hHw := memLp_mulVec_increment hT hW i hH.1 hH.2
  have h' : meanSq P (fun ω => A ω + Mat.mulVec (H ω) (increment W i ω))
      = meanSq P A + ENNReal.ofReal (stepSize T N) * meanSq P H := h
  rw [meanSq_eq_ofReal_integral (X := fun ω => A ω + Mat.mulVec (H ω) (increment W i ω))
      (hA.2.add hHw), meanSq_eq_ofReal_integral hA.2,
    meanSq_eq_ofReal_integral hH.2, ← ENNReal.ofReal_mul (stepSize_nonneg hT N),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => by positivity)
      (mul_nonneg (stepSize_nonneg hT N) (integral_nonneg fun _ => by positivity))] at h'
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => by positivity)
    (add_nonneg (integral_nonneg fun _ => by positivity)
      (mul_nonneg (stepSize_nonneg hT N) (integral_nonneg fun _ => by positivity)))).1 h'

/-- **The one-step orthogonal decomposition with an orthogonal martingale increment**: for
`A, H ∈ L²(𝓕_{t_i})` and a square-integrable `μ` with `𝔼_i[μ] = 0` and `𝔼_i[μ ΔW_i^*] = 0`,
`𝔼|A + H ΔW_i + μ|² = 𝔼|A|² + τ_N 𝔼|H|² + 𝔼|μ|²`. -/
lemma integral_norm_add_mulVec_add_sq [IsFiniteMeasure P] (hT : 0 ≤ T) {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N)
    {A : Ω → Vec k} {H : Ω → Mat k d} {μ : Ω → Vec k}
    (hA : MemL2At P (𝓕 (gridTime T N i)) A) (hH : MemL2At P (𝓕 (gridTime T N i)) H)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (gridTime T N i)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (gridTime T N i)] =ᵐ[P] 0) :
    ∫ ω, ‖A ω + Mat.mulVec (H ω) (increment W i ω) + μ ω‖ ^ 2 ∂P
      = ∫ ω, ‖A ω‖ ^ 2 ∂P + stepSize T N * ∫ ω, ‖H ω‖ ^ 2 ∂P + ∫ ω, ‖μ ω‖ ^ 2 ∂P := by
  set V : Ω → Vec k := fun ω => A ω + Mat.mulVec (H ω) (increment W i ω)
  have hHw := memLp_mulVec_increment hT hW i hH.1 hH.2
  have hV : MemLp V 2 P := hA.2.add hHw
  have h1 := integral_inner_step hT hW i hA hA hH hH hμ hμ0 hμW
  have h0 : MemL2At P (𝓕 (gridTime T N i)) (fun _ => (0 : Vec k)) :=
    ⟨stronglyMeasurable_const, MemLp.zero'⟩
  have h0' : MemL2At P (𝓕 (gridTime T N i)) (fun _ => (0 : Mat k d)) :=
    ⟨stronglyMeasurable_const, MemLp.zero'⟩
  have h2 := integral_inner_step hT hW i hA h0 hH h0' hμ hμ0 hμW
  simp only [Mat.mulVec_zero_left, zero_add, inner_zero_right, integral_zero, mul_zero,
    add_zero] at h2
  have e : ∀ ω, ‖V ω + μ ω‖ ^ 2 = ⟪V ω, V ω + μ ω⟫_ℝ + ⟪V ω, μ ω⟫_ℝ + ‖μ ω‖ ^ 2 := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right]
    rw [real_inner_comm (μ ω) (V ω)]
    ring
  have i1 : Integrable (fun ω => ⟪V ω, V ω + μ ω⟫_ℝ) P := integrable_inner_of_memLp hV (hV.add hμ)
  have i2 : Integrable (fun ω => ⟪V ω, μ ω⟫_ℝ) P := integrable_inner_of_memLp hV hμ
  have i3 := hμ.norm.integrable_sq
  change ∫ ω, ‖V ω + μ ω‖ ^ 2 ∂P = _
  have e1 := integral_add (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1 e2
  rw [integral_congr_ae (ae_of_all _ e), e1, e2]
  have h1' : ∫ ω, ⟪V ω, V ω + μ ω⟫_ℝ ∂P
      = ∫ ω, ‖A ω‖ ^ 2 ∂P + stepSize T N * ∫ ω, ‖H ω‖ ^ 2 ∂P := by
    rw [show (fun ω => ⟪V ω, V ω + μ ω⟫_ℝ) = fun ω => ⟪A ω + Mat.mulVec (H ω)
        (increment W i ω), A ω + Mat.mulVec (H ω) (increment W i ω) + μ ω⟫_ℝ from rfl, h1]
    simp only [real_inner_self_eq_norm_sq]
  rw [h1', show (fun ω => ⟪V ω, μ ω⟫_ℝ) = fun ω => ⟪A ω + Mat.mulVec (H ω)
      (increment W i ω), μ ω⟫_ℝ from rfl, h2]
  ring

end OneStep

end MVFBSDE
