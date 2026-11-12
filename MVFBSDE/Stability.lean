/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.CondExp
import MVFBSDE.Moments
import MVFBSDE.Coupling

/-!
# One step of the duality argument on the grid

The expectation of one step of the product `⟨X_{i+1}, Y_{i+1}⟩` when
`X_{i+1} = p + K ΔW_i` and `Y_{i+1} = q + z ΔW_i + ΔM_i` with `p, q, K, z` measurable for
`𝓕_{t_i}` and `M` a square-integrable martingale strongly orthogonal to `W`: the cross terms
have mean zero and `𝔼⟨K ΔW_i, z ΔW_i⟩ = τ_N 𝔼⟨K, z⟩`.

* `MVFBSDE.integral_inner_eq_zero_of_condExp`: `𝔼⟨K, Q⟩ = 0` for `K` measurable for `m` and
  `𝔼[Q | m] = 0`.
* `MVFBSDE.condExp_outer_increment_eq_zero`: `𝔼_i[ΔM_i ΔW_i^*] = 0` for `M` strongly orthogonal
  to `W`.
* `MVFBSDE.integral_inner_step`: the one-step identity
  `𝔼⟨p + K ΔW_i, q + z ΔW_i + ΔM_i⟩ = 𝔼⟨p, q⟩ + τ_N 𝔼⟨K, z⟩`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

namespace Mat

variable {k l : ℕ}

lemma continuous_transpose :
    Continuous fun z : Mat k l => ofMatrix (toMatrix z).transpose := by
  unfold ofMatrix
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun q => ?_
  simp only [Matrix.transpose_apply, toMatrix_apply]
  fun_prop

lemma continuous_leftMul_transpose {p : ℕ} :
    Continuous fun x : Mat k l × Mat k p => leftMul (toMatrix x.1).transpose x.2 := by
  unfold leftMul ofMatrix
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun q => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix_apply]
  fun_prop

/-- `⟨p, z w⟩ = ⟨z^* p, w⟩`. -/
lemma inner_mulVec_right (p : Vec k) (z : Mat k l) (w : Vec l) :
    ⟪p, mulVec z w⟫_ℝ = ⟪mulVec (ofMatrix (toMatrix z).transpose) p, w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec_apply,
    ofMatrix_apply, Matrix.transpose_apply, toMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨K w, μ⟩ = ⟨K, μ w^*⟩`. -/
lemma inner_mulVec_left_eq_inner_outer (K : Mat k l) (μ : Vec k) (w : Vec l) :
    ⟪mulVec K w, μ⟫_ℝ = ⟪K, outer μ w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec_apply,
    outer_apply, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨K w, z w⟩ = ⟨K^* z, w w^*⟩`. -/
lemma inner_mulVec_mulVec (K z : Mat k l) (w : Vec l) :
    ⟪mulVec K w, mulVec z w⟫_ℝ = ⟪leftMul (toMatrix K).transpose z, outer w w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec_apply,
    outer_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, leftMul,
    ofMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, toMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨K, z⟩ = ⟨K^* z, I⟩`. -/
lemma inner_eq_inner_identity (K z : Mat k l) :
    ⟪K, z⟫_ℝ = ⟪leftMul (toMatrix K).transpose z, identity l⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    leftMul, identity, ofMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    toMatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The outer product `(u, w) ↦ u w^*` as a continuous bilinear map. -/
def outerL : Vec k →L[ℝ] Vec l →L[ℝ] Mat k l :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ outer (fun u₁ u₂ w => by ext ⟨i, j⟩; simp [add_mul])
        (fun c u w => by ext ⟨i, j⟩; simp [mul_assoc])
        (fun u w₁ w₂ => by ext ⟨i, j⟩; simp [mul_add])
        (fun c u w => by ext ⟨i, j⟩; simp [mul_left_comm]))

@[simp] lemma outerL_apply (u : Vec k) (w : Vec l) : outerL u w = outer u w := rfl

end Mat

section ZeroMean

variable {m : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A factor measurable for `m` times a random variable with conditional mean zero given `m` has
mean zero: `𝔼⟨K, Q⟩ = 0` when `𝔼[Q | m] = 0` and `⟨K, Q⟩` is integrable. -/
lemma integral_inner_eq_zero_of_condExp [CompleteSpace E] (hm : m ≤ m0) [IsFiniteMeasure P]
    {K Q : Ω → E}
    (hK : AEStronglyMeasurable[m] K P) (hQ : Integrable Q P) (hQm : P[Q | m] =ᵐ[P] 0)
    (hKQ : Integrable (fun ω => ⟪K ω, Q ω⟫_ℝ) P) : ∫ ω, ⟪K ω, Q ω⟫_ℝ ∂P = 0 := by
  have hKQ' : Integrable (fun ω => innerSL ℝ (K ω) (Q ω)) P := by simpa using hKQ
  have h := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hK hKQ' hQ
  have h2 : ∫ ω, innerSL ℝ (K ω) (Q ω) ∂P = 0 := by
    rw [← integral_condExp hm]
    refine (integral_congr_ae h).trans ?_
    refine (integral_congr_ae (hQm.mono fun ω hω => ?_)).trans (integral_zero _ _)
    simp [hω]
  simpa using h2

end ZeroMean

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of two square-integrable random vectors is integrable. -/
lemma integrable_inner_of_memLp {U V : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Integrable (fun ω => ⟪U ω, V ω⟫_ℝ) P := by
  refine (hU.norm.integrable_mul hV.norm).mono' (hU.1.inner hV.1) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- The outer product of two square-integrable random vectors is integrable. -/
lemma integrable_outer_of_memLp {k l : ℕ} {U : Ω → Vec k} {V : Ω → Vec l} (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) : Integrable (fun ω => Mat.outer (U ω) (V ω)) P :=
  (hU.norm.integrable_mul hV.norm).mono'
    (Mat.outerL.continuous₂.comp_aestronglyMeasurable (hU.1.prodMk hV.1))
    (ae_of_all _ fun _ => norm_outer_le _ _)

omit [InnerProductSpace ℝ E] in
/-- A square-integrable random vector has a finite second moment. -/
lemma meanSq_lt_top_of_memLp {U : Ω → E} (hU : MemLp U 2 P) : meanSq P U < ∞ := by
  rw [meanSq_eq_eLpNorm_sq]
  exact ENNReal.pow_lt_top hU.2

omit [InnerProductSpace ℝ E] in
/-- A random vector with a finite second moment is square integrable. -/
lemma memLp_of_meanSq_lt_top {U : Ω → E} (hU : AEStronglyMeasurable U P)
    (h : meanSq P U < ∞) : MemLp U 2 P := by
  refine ⟨hU, ?_⟩
  rw [meanSq_eq_eLpNorm_sq] at h
  exact lt_of_le_of_ne le_top fun h' => by simp [h'] at h

end Integrable

section Grid

variable {𝓕 : Filtration ℝ m0} {T : ℝ} {N d : ℕ}

/-- The increments of a grid martingale have conditional mean zero. -/
lemma IsGridMartingale.condExp_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure P] {U : Fin (N + 1) → Ω → E}
    (hU : IsGridMartingale P 𝓕 T N U) (i : Fin N) :
    P[increment U i | 𝓕 (gridTime T N i)] =ᵐ[P] 0 := by
  have h0 := hU.condExp_succ i
  have h1 : P[U i.castSucc | 𝓕 (gridTime T N i)] = U i.castSucc :=
    condExp_of_stronglyMeasurable (𝓕.le _) (hU.adapted i.castSucc) (hU.integrable _)
  have hsub := condExp_sub (m := 𝓕 (gridTime T N i)) (hU.integrable i.succ)
    (hU.integrable i.castSucc)
  have he : increment U i = U i.succ - U i.castSucc := rfl
  rw [he]
  filter_upwards [hsub, h0] with ω h2 h3
  rw [h2, Pi.sub_apply, h1, h3, Pi.zero_apply, sub_self]

/-- For a square-integrable martingale `M` strongly orthogonal to the driving martingale `W`,
`𝔼_i[ΔM_i ΔW_i^*] = 0`. -/
lemma condExp_outer_increment_eq_zero [IsFiniteMeasure P] {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W)
    {M : Fin (N + 1) → Ω → Vec k} (hML2 : GridAdaptedL2 P 𝓕 T N M)
    (hM : IsGridMartingale P 𝓕 T N M) (hMW : StronglyOrthogonal P 𝓕 T N M W) (i : Fin N) :
    P[fun ω => Mat.outer (increment M i ω) (increment W i ω) | 𝓕 (gridTime T N i)]
      =ᵐ[P] 0 := by
  set m := 𝓕 (gridTime T N i)
  have hm : m ≤ m0 := 𝓕.le _
  have hM' := (hML2 i.succ).2
  have hM0 := (hML2 i.castSucc).2
  have hW' := (hW.adaptedL2 i.succ).2
  have hW0 := (hW.adaptedL2 i.castSucc).2
  have hdM : MemLp (increment M i) 2 P := hM'.sub hM0
  have hdW : MemLp (increment W i) 2 P := hW'.sub hW0
  -- the four pieces
  set F1 : Ω → Mat k d := fun ω => Mat.outer (M i.succ ω) (W i.succ ω)
  set F2 : Ω → Mat k d := fun ω => Mat.outer (M i.castSucc ω) (W i.castSucc ω)
  set F3 : Ω → Mat k d := fun ω => Mat.outer (increment M i ω) (W i.castSucc ω)
  set F4 : Ω → Mat k d := fun ω => Mat.outer (M i.castSucc ω) (increment W i ω)
  have i1 : Integrable F1 P := integrable_outer_of_memLp hM' hW'
  have i2 : Integrable F2 P := integrable_outer_of_memLp hM0 hW0
  have i3 : Integrable F3 P := integrable_outer_of_memLp hdM hW0
  have i4 : Integrable F4 P := integrable_outer_of_memLp hM0 hdW
  have hdec : (fun ω => Mat.outer (increment M i ω) (increment W i ω)) = F1 - F2 - F3 - F4 := by
    funext ω; ext ⟨a, b⟩; simp [F1, F2, F3, F4]; ring
  have c1 : P[F1 | m] =ᵐ[P] F2 := hMW.condExp_succ i
  have c2 : P[F2 | m] = F2 := condExp_of_stronglyMeasurable hm (hMW.adapted i.castSucc) i2
  have c3 : P[F3 | m] =ᵐ[P] 0 := by
    have h := condExp_bilin_of_aestronglyMeasurable_right (m := m) Mat.outerL
      (f := increment M i) (g := W i.castSucc)
      (hW.adaptedL2 i.castSucc).1.aestronglyMeasurable (by simp only [Mat.outerL_apply]; exact i3)
      (hdM.integrable one_le_two)
    simp only [Mat.outerL_apply] at h
    filter_upwards [h, hM.condExp_increment i] with ω h1 h2
    rw [h1, h2]; ext ⟨a, b⟩; simp
  have c4 : P[F4 | m] =ᵐ[P] 0 := by
    have h := condExp_bilin_of_aestronglyMeasurable_left (m := m) Mat.outerL
      (f := M i.castSucc) (g := increment W i)
      (hML2 i.castSucc).1.aestronglyMeasurable (by simp only [Mat.outerL_apply]; exact i4)
      (hdW.integrable one_le_two)
    simp only [Mat.outerL_apply] at h
    filter_upwards [h, hW.condExp_increment i] with ω h1 h2
    rw [h1, h2]; ext ⟨a, b⟩; simp
  rw [hdec]
  filter_upwards [condExp_sub ((i1.sub i2).sub i3) i4 m, condExp_sub (i1.sub i2) i3 m,
    condExp_sub i1 i2 m, c1, c3, c4] with ω e1 e2 e3 h1 h3 h4
  simp only [Pi.sub_apply] at e1 e2 e3 ⊢
  rw [e1, e2, e3, h1, c2, h3, h4]
  simp

/-- `H ΔW_i` is square integrable for a square-integrable `H` measurable for `𝓕_{t_i}`. -/
lemma memLp_mulVec_increment [IsFiniteMeasure P] (hT : 0 ≤ T) {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N)
    {H : Ω → Mat k d} (hH : StronglyMeasurable[𝓕 (gridTime T N i)] H) (hH2 : MemLp H 2 P) :
    MemLp (fun ω => Mat.mulVec (H ω) (increment W i ω)) 2 P := by
  have hw := hW.memLp_increment i
  have hm := continuous_mulVec.comp_aestronglyMeasurable
    ((hH.mono (𝓕.le _)).aestronglyMeasurable.prodMk hw.1)
  have h := lintegral_norm_add_mulVec_sq (P := P) (𝓕.le _) (A := fun _ => (0 : Vec k))
    stronglyMeasurable_const hH hw (hW.condExp_increment i) (stepSize_nonneg hT N) (hW.condCov i)
  simp only [zero_add, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    lintegral_const, zero_mul] at h
  refine memLp_of_meanSq_lt_top hm ?_
  unfold meanSq
  rw [h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (meanSq_lt_top_of_memLp hH2)

/-- **One step of the duality argument.** For `p, q ∈ ℝ^k` and `K, z ∈ ℝ^{k×d}` in
`L²(𝓕_{t_i})` and a square-integrable `μ` with `𝔼_i[μ] = 0` and `𝔼_i[μ ΔW_i^*] = 0`,
`𝔼⟨p + K ΔW_i, q + z ΔW_i + μ⟩ = 𝔼⟨p, q⟩ + τ_N 𝔼⟨K, z⟩`. -/
lemma integral_inner_step [IsFiniteMeasure P] (hT : 0 ≤ T) {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N)
    {p q : Ω → Vec k} {K z : Ω → Mat k d} {μ : Ω → Vec k}
    (hp : MemL2At P (𝓕 (gridTime T N i)) p) (hq : MemL2At P (𝓕 (gridTime T N i)) q)
    (hK : MemL2At P (𝓕 (gridTime T N i)) K) (hz : MemL2At P (𝓕 (gridTime T N i)) z)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (gridTime T N i)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (gridTime T N i)] =ᵐ[P] 0) :
    ∫ ω, ⟪p ω + Mat.mulVec (K ω) (increment W i ω),
        q ω + Mat.mulVec (z ω) (increment W i ω) + μ ω⟫_ℝ ∂P
      = ∫ ω, ⟪p ω, q ω⟫_ℝ ∂P + stepSize T N * ∫ ω, ⟪K ω, z ω⟫_ℝ ∂P := by
  set m := 𝓕 (gridTime T N i)
  set w := increment W i
  set τ := stepSize T N
  have hm : m ≤ m0 := 𝓕.le _
  have hw := hW.memLp_increment i
  have hKw : MemLp (fun ω => Mat.mulVec (K ω) (w ω)) 2 P :=
    memLp_mulVec_increment hT hW i hK.1 hK.2
  have hzw : MemLp (fun ω => Mat.mulVec (z ω) (w ω)) 2 P :=
    memLp_mulVec_increment hT hW i hz.1 hz.2
  set zp : Ω → Vec d := fun ω => Mat.mulVec (Mat.ofMatrix (Mat.toMatrix (z ω)).transpose) (p ω)
  set Kq : Ω → Vec d := fun ω => Mat.mulVec (Mat.ofMatrix (Mat.toMatrix (K ω)).transpose) (q ω)
  set R : Ω → Mat d d := fun ω => Mat.leftMul (Mat.toMatrix (K ω)).transpose (z ω)
  set Q : Ω → Mat d d := fun ω => Mat.outer (w ω) (w ω) - τ • Mat.identity d
  have hzp : StronglyMeasurable[m] zp :=
    continuous_mulVec.comp_stronglyMeasurable
      ((Mat.continuous_transpose.comp_stronglyMeasurable hz.1).prodMk hp.1)
  have hKq : StronglyMeasurable[m] Kq :=
    continuous_mulVec.comp_stronglyMeasurable
      ((Mat.continuous_transpose.comp_stronglyMeasurable hK.1).prodMk hq.1)
  have hR : StronglyMeasurable[m] R :=
    Mat.continuous_leftMul_transpose.comp_stronglyMeasurable (hK.1.prodMk hz.1)
  have hwi : Integrable w P := hw.integrable one_le_two
  have hQi : Integrable Q P :=
    (integrable_outer_of_memLp hw hw).sub (integrable_const _)
  have hQ0 : P[Q | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (m := m) (integrable_outer_of_memLp hw hw)
      (integrable_const (τ • Mat.identity d)), hW.condCov i] with ω h1 h2
    change P[(fun ω => Mat.outer (w ω) (w ω)) - fun _ => τ • Mat.identity d | m] ω = 0
    rw [h1, Pi.sub_apply, h2, condExp_const hm]
    simp [τ]
  -- the pointwise expansion
  have hexp : ∀ ω, ⟪p ω + Mat.mulVec (K ω) (w ω), q ω + Mat.mulVec (z ω) (w ω) + μ ω⟫_ℝ
      = ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ + ⟪p ω, μ ω⟫_ℝ + ⟪Kq ω, w ω⟫_ℝ
        + ⟪R ω, Q ω⟫_ℝ + ⟪K ω, Mat.outer (μ ω) (w ω)⟫_ℝ := by
    intro ω
    have e1 : ⟪p ω, Mat.mulVec (z ω) (w ω)⟫_ℝ = ⟪zp ω, w ω⟫_ℝ :=
      Mat.inner_mulVec_right (p ω) (z ω) (w ω)
    have e2 : ⟪q ω, Mat.mulVec (K ω) (w ω)⟫_ℝ = ⟪Kq ω, w ω⟫_ℝ :=
      Mat.inner_mulVec_right (q ω) (K ω) (w ω)
    have e3 : ⟪Mat.mulVec (K ω) (w ω), Mat.mulVec (z ω) (w ω)⟫_ℝ
        = ⟪R ω, Mat.outer (w ω) (w ω)⟫_ℝ := Mat.inner_mulVec_mulVec (K ω) (z ω) (w ω)
    have e4 : ⟪K ω, z ω⟫_ℝ = ⟪R ω, Mat.identity d⟫_ℝ := Mat.inner_eq_inner_identity (K ω) (z ω)
    have e5 := Mat.inner_mulVec_left_eq_inner_outer (K ω) (μ ω) (w ω)
    simp only [Q, inner_sub_right, inner_smul_right, inner_add_left, inner_add_right]
    rw [real_inner_comm (q ω) (Mat.mulVec (K ω) (w ω))]
    rw [e1, e2, e3, e5, ← e4]
    ring
  -- integrability of each term
  have i0 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ) P := integrable_inner_of_memLp hp.2 hq.2
  have iKz : Integrable (fun ω => ⟪K ω, z ω⟫_ℝ) P := integrable_inner_of_memLp hK.2 hz.2
  have i1 : Integrable (fun ω => ⟪zp ω, w ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hp.2 hzw).congr
      (ae_of_all _ fun ω => Mat.inner_mulVec_right (p ω) (z ω) (w ω))
  have i2 : Integrable (fun ω => ⟪p ω, μ ω⟫_ℝ) P := integrable_inner_of_memLp hp.2 hμ
  have i3 : Integrable (fun ω => ⟪Kq ω, w ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hq.2 hKw).congr
      (ae_of_all _ fun ω => Mat.inner_mulVec_right (q ω) (K ω) (w ω))
  have i4 : Integrable (fun ω => ⟪R ω, Q ω⟫_ℝ) P :=
    ((integrable_inner_of_memLp hKw hzw).sub (iKz.const_mul τ)).congr
      (ae_of_all _ fun ω => by
        simp only [Q, inner_sub_right, inner_smul_right, Pi.sub_apply]
        rw [Mat.inner_mulVec_mulVec, ← Mat.inner_eq_inner_identity])
  have i5 : Integrable (fun ω => ⟪K ω, Mat.outer (μ ω) (w ω)⟫_ℝ) P :=
    (integrable_inner_of_memLp hKw hμ).congr
      (ae_of_all _ fun ω => Mat.inner_mulVec_left_eq_inner_outer (K ω) (μ ω) (w ω))
  -- the terms of mean zero
  have z1 : ∫ ω, ⟪zp ω, w ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hzp.aestronglyMeasurable hwi
      (hW.condExp_increment i) i1
  have z2 : ∫ ω, ⟪p ω, μ ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hp.1.aestronglyMeasurable
      (hμ.integrable one_le_two) hμ0 i2
  have z3 : ∫ ω, ⟪Kq ω, w ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hKq.aestronglyMeasurable hwi
      (hW.condExp_increment i) i3
  have z4 : ∫ ω, ⟪R ω, Q ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hR.aestronglyMeasurable hQi hQ0 i4
  have z5 : ∫ ω, ⟪K ω, Mat.outer (μ ω) (w ω)⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hK.1.aestronglyMeasurable
      (integrable_outer_of_memLp hμ hw) hμW i5
  have j1 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ) P := i0.add (iKz.const_mul τ)
  have j2 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ) P := j1.add i1
  have j3 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ
      + ⟪p ω, μ ω⟫_ℝ) P := j2.add i2
  have j4 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ
      + ⟪p ω, μ ω⟫_ℝ + ⟪Kq ω, w ω⟫_ℝ) P := j3.add i3
  have j5 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ
      + ⟪p ω, μ ω⟫_ℝ + ⟪Kq ω, w ω⟫_ℝ + ⟪R ω, Q ω⟫_ℝ) P := j4.add i4
  simp_rw [hexp]
  rw [integral_add j5 i5, integral_add j4 i4, integral_add j3 i3, integral_add j2 i2,
    integral_add j1 i1, integral_add i0 (iKz.const_mul τ), integral_const_mul, z1, z2, z3, z4,
    z5]
  ring

end Grid

end MVFBSDE
