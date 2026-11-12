/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.StabilityTheorem
import MVFBSDE.SpectralNorm
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The constant of Proposition 2.1 as a function of norms of `G`

The constants `c1Const` and `c2Const` of the two cases of the proof of Proposition 2.1 depend on
the matrix `G` only through the spectral norms of `G` and of `G^*`, which agree, and through the
lower bound `c` of `|G^* ·|` or of `|G ·|`. For `G` of full rank, `c` may be taken to be the
reciprocal of the spectral norm of `(GG^*)^{-1}G` (when `m ≤ n`) or of `(G^*G)^{-1}G^*` (when
`n ≤ m`). This gives the constant `Stab.unifConst` of Remark 3.1 (Remark 3.3 of the journal
version), a function of `T, α, β₁, β₂, L` and these three norms only.

* `specNorm_transpose`: `‖G^*‖ = ‖G‖`.
* `norm_le_specNorm_pinv_mul`: `|x| ≤ ‖(A^*A)^{-1}A^*‖ |A x|` for `A` with independent columns.
* `Stab.exists_step_unifConst`: the real bound of Proposition 2.1 with the constant
  `Stab.unifConst`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal Matrix.Norms.L2Operator

namespace MVFBSDE

lemma specNorm_eq_norm {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) : specNorm A = ‖A‖ := rfl

lemma specNorm_transpose {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) :
    specNorm A.transpose = specNorm A := by
  rw [specNorm_eq_norm, specNorm_eq_norm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose A

lemma specNorm_nonneg {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) : 0 ≤ specNorm A :=
  norm_nonneg _

lemma norm_toEuclideanLin_le {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) (x : Vec l) :
    ‖Matrix.toEuclideanLin A x‖ ≤ specNorm A * ‖x‖ :=
  (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm x

/-- The `1 × 1` matrix `(κ)`. -/
def scalarMat (κ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => κ

lemma specNorm_scalarMat (κ : ℝ) : specNorm (scalarMat κ) = |κ| := by
  rw [specNorm_eq_norm, scalarMat, Matrix.l2_opNorm_diagonal, ← Real.norm_eq_abs]
  exact pi_norm_const κ

lemma scalarMat_transpose (κ : ℝ) : (scalarMat κ).transpose = scalarMat κ :=
  Matrix.diagonal_transpose _

/-- For `A ∈ ℝ^{p×k}` of rank `k`, `|x| ≤ ‖(A^*A)^{-1}A^*‖ |A x|`. -/
lemma norm_le_specNorm_pinv_mul {p k : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) (h : A.rank = k)
    (x : Vec k) :
    ‖x‖ ≤ specNorm ((A.transpose * A)⁻¹ * A.transpose) * ‖Matrix.toEuclideanLin A x‖ := by
  have hr : (A.transpose * A).rank = k := by rw [Matrix.rank_transpose_mul_self, h]
  have hu : IsUnit (A.transpose * A) :=
    Matrix.mulVec_injective_iff_isUnit.1 (Matrix.mulVec_injective_of_rank_eq _ hr)
  have hd : IsUnit (A.transpose * A).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have e : Matrix.toEuclideanLin ((A.transpose * A)⁻¹ * A.transpose)
      (Matrix.toEuclideanLin A x) = x := by
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  calc ‖x‖ = ‖Matrix.toEuclideanLin ((A.transpose * A)⁻¹ * A.transpose)
        (Matrix.toEuclideanLin A x)‖ := by rw [e]
    _ ≤ _ := norm_toEuclideanLin_le _ _

/-- For `A ∈ ℝ^{p×k}` of rank `k ≥ 1` with `‖(A^*A)^{-1}A^*‖ = κ`, `κ > 0` and
`κ^{-1} |x| ≤ |A x|`. -/
lemma lower_bound_of_pinv {p k : ℕ} (hk : 0 < k) (A : Matrix (Fin p) (Fin k) ℝ)
    (h : A.rank = k) {κ : ℝ} (hκ : specNorm ((A.transpose * A)⁻¹ * A.transpose) = κ) :
    0 < κ ∧ ∀ x, κ⁻¹ * ‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖ := by
  have hb := norm_le_specNorm_pinv_mul A h
  rw [hκ] at hb
  have hκ0 : 0 ≤ κ := hκ ▸ specNorm_nonneg _
  have hpos : 0 < κ := by
    rcases hκ0.lt_or_eq with h' | h'
    · exact h'
    · have := hb (EuclideanSpace.single ⟨0, hk⟩ 1)
      rw [← h', zero_mul, PiLp.norm_single, norm_one] at this
      linarith
  refine ⟨hpos, fun x => ?_⟩
  rw [inv_mul_le_iff₀ hpos]
  exact hb x

namespace Stab

variable {n m n' m' : ℕ}

lemma c1Const_congr {T β₁ β₂ L c : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {G' : Matrix (Fin m') (Fin n') ℝ} (h : specNorm G = specNorm G')
    (h' : specNorm G.transpose = specNorm G'.transpose) :
    c1Const T β₁ β₂ G L c = c1Const T β₁ β₂ G' L c := by
  unfold specNorm at h h'
  simp only [c1Const, c1KW, c1ε₁, c1ε₂, fwdConst, fwdK₀, bwdConst, bwdK₁, h, h']

lemma c2Const_congr {T α β₁ β₂ L c : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {G' : Matrix (Fin m') (Fin n') ℝ} (h : specNorm G = specNorm G')
    (h' : specNorm G.transpose = specNorm G'.transpose) :
    c2Const T α β₁ β₂ G L c = c2Const T α β₁ β₂ G' L c := by
  unfold specNorm at h h'
  simp only [c2Const, c2KQ, c2ε₁, c2ε₃, fwdConst, fwdK₀, bwdConst, bwdK₁, h, h']

/-- The constant of Proposition 2.1 as a function of `T, α, β₁, β₂, L`, the spectral norm `κ` of
`G`, that `κ₁` of `(G^*G)^{-1}G^*` and that `κ₂` of `(GG^*)^{-1}G`: the larger of `1` and the
constants of the two cases, evaluated at the `1 × 1` matrix `(κ)` with `c = κ₂^{-1}` and
`c = κ₁^{-1}`. -/
def unifConst (T α β₁ β₂ L κ κ₁ κ₂ : ℝ) : ℝ :=
  max 1 (max (c1Const T β₁ β₂ (scalarMat κ) L κ₂⁻¹) (c2Const T α β₁ β₂ (scalarMat κ) L κ₁⁻¹))

lemma unifConst_pos (T α β₁ β₂ L κ κ₁ κ₂ : ℝ) : 0 < unifConst T α β₁ β₂ L κ κ₁ κ₂ :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- The real bound of Proposition 2.1 with a constant `C` gives it with any larger constant. -/
lemma bound_mono {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} {N : ℕ} {lam : ℝ} {d : ℕ} {gen gen' : Generator Ω n m d} {s s' : Sources Ω n m d N}
    {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N} {C C' : ℝ} (hC : C ≤ C') (hT0 : 0 ≤ T)
    (h : (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
        ≤ C * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) ∧
      ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
        ≤ C * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) :
    (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
        ≤ C' * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) ∧
      ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
        ≤ C' * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N) := by
  have hτ : 0 ≤ stepSize T N := stepSize_nonneg hT0 N
  have i1 : ∀ {E : Type} [NormedAddCommGroup E] (U : Ω → E), 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P :=
    fun U => integral_nonneg fun ω => by positivity
  have s1 : ∀ {E : Type} [NormedAddCommGroup E] (U : Fin N → Ω → E),
      0 ≤ ∑ i : Fin N, (∫ ω, ‖U i ω‖ ^ 2 ∂P) * stepSize T N := fun U =>
    Finset.sum_nonneg fun i _ => mul_nonneg (i1 _) hτ
  have := i1 (fun ω => ξ₀ ω - ξ₀' ω)
  have := i1 (dg P N lam gen gen' s s' v)
  have := s1 (df P T N lam gen gen' s s' v)
  have := s1 (db P T N lam gen gen' s s' v)
  have := s1 (dσ P T N lam gen gen' s s' v)
  have hD : 0 ≤ ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
      + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
      + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
      + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
      + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N := by
    linarith
  exact ⟨fun k => (h.1 k).trans (mul_le_mul_of_nonneg_right hC hD),
    h.2.trans (mul_le_mul_of_nonneg_right hC hD)⟩

/-- **The constants of Proposition 2.1 through norms of `G`.** For `G, α, β₁, β₂` satisfying the
conditions of (H.1)(1), `‖(G^*G)^{-1}G^*‖ = κ₁` when `n ≤ m` and `‖(GG^*)^{-1}G‖ = κ₂` when
`m ≤ n`, there is a step `τ₀ > 0` such that in every setting `Setting` with `τ_N ≤ τ₀` the real
bound holds with the constant `unifConst T α β₁ β₂ L ‖G‖ κ₁ κ₂`. -/
theorem exists_step_unifConst {T : ℝ} (hT : 0 < T) (hn : 0 < n) (hm : 0 < m)
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ} (L : ℝ) {κ₁ κ₂ : ℝ}
    (hcst : MonotonicityConstants G α β₁ β₂)
    (hκ₁ : n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁)
    (hκ₂ : m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ m0} {d N : ℕ} {W : Fin (N + 1) → Ω → Vec d} {lam : ℝ}
      {gen gen' : Generator Ω n m d} {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n}
      {u v : Tuple Ω n m d N},
      Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v → stepSize T N ≤ τ₀ →
      (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
        ≤ unifConst T α β₁ β₂ L (specNorm G) κ₁ κ₂ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) ∧
      ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
        ≤ unifConst T α β₁ β₂ L (specNorm G) κ₁ κ₂ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N) := by
  set κ := specNorm G
  have hsκ : specNorm G = specNorm (scalarMat κ) := by
    rw [specNorm_scalarMat, abs_of_nonneg (specNorm_nonneg G)]
  have hsκ' : specNorm G.transpose = specNorm (scalarMat κ).transpose := by
    rw [specNorm_transpose, scalarMat_transpose, ← hsκ]
  by_cases h1 : 0 < β₁ ∧ m ≤ n
  · have hr : G.transpose.rank = m := by
      rw [Matrix.rank_transpose, hcst.rank, min_eq_left h1.2]
    have hpinv : specNorm ((G.transpose.transpose * G.transpose)⁻¹ * G.transpose.transpose)
        = κ₂ := by
      simpa only [Matrix.transpose_transpose] using hκ₂ h1.2
    obtain ⟨hκ₂pos, hcy⟩ := lower_bound_of_pinv hm G.transpose hr hpinv
    have hc : 0 < κ₂⁻¹ := inv_pos.2 hκ₂pos
    refine ⟨c1Step T β₁ β₂ G L κ₂⁻¹, c1Step_pos hT.le h1.1 hc, fun S hτ => ?_⟩
    refine bound_mono ?_ hT.le (S.bound_case_one h1.1 hc hcy
      (Mat.lower_bound_leftMul G.transpose hc.le hcy) hτ)
    rw [c1Const_congr hsκ hsκ']
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have hnm : n ≤ m := by
      by_contra h
      rw [not_le] at h
      exact h1 ⟨hcst.beta₁_pos_of_lt h, h.le⟩
    have hαβ : 0 < α ∧ 0 < β₂ := by
      rcases lt_or_eq_of_le hnm with h | h
      · exact ⟨hcst.alpha_pos_of_gt h, hcst.beta₂_pos_of_gt h⟩
      · have hb : β₁ ≤ 0 := by
          by_contra hb
          exact h1 ⟨lt_of_not_ge hb, h.ge⟩
        have := hcst.alpha_add_beta₁_pos
        have := hcst.beta₁_add_beta₂_pos
        constructor <;> linarith
    have hr : G.rank = n := by rw [hcst.rank, min_eq_right hnm]
    obtain ⟨hκ₁pos, hcx⟩ := lower_bound_of_pinv hn G hr (hκ₁ hnm)
    have hc : 0 < κ₁⁻¹ := inv_pos.2 hκ₁pos
    refine ⟨c2Step T α β₁ β₂ G L κ₁⁻¹, c2Step_pos hT.le hαβ.1 hαβ.2 hc, fun S hτ => ?_⟩
    refine bound_mono ?_ hT.le (S.bound_case_two hαβ.1 hαβ.2 hc hcx hτ)
    rw [c2Const_congr hsκ hsκ']
    exact (le_max_right _ _).trans (le_max_right _ _)

end Stab

end MVFBSDE
