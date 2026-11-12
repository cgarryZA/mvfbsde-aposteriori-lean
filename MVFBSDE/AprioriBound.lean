/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Stability
import MVFBSDE.AprioriEstimate

/-!
# The energy estimate behind Lemma A.2

The steps of the proof of Lemma A.2 of the paper (arXiv v3, lines 4302–4729) for two solutions
of the family (2.3) with adapted coefficients.

* `MVFBSDE.integral_inner_G_step`: the expectation of one step of `⟨G δX, δY⟩`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

namespace Mat

variable {k l p : ℕ}

/-- `z ↦ A z` as a continuous linear map. -/
def leftMulL (A : Matrix (Fin p) (Fin k) ℝ) : Mat k l →L[ℝ] Mat p l :=
  LinearMap.toContinuousLinearMap
    { toFun := leftMul A
      map_add' := fun z₁ z₂ => by
        ext ⟨i, j⟩; simp [leftMul, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        ext ⟨i, j⟩; simp [leftMul, Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }

@[simp] lemma leftMulL_apply (A : Matrix (Fin p) (Fin k) ℝ) (z : Mat k l) :
    leftMulL A z = leftMul A z := rfl

end Mat

section Identities

variable {n m d : ℕ}

/-- `⟨G a, y⟩ = ⟨a, G^* y⟩`. -/
lemma inner_toEuclideanLin_left (G : Matrix (Fin m) (Fin n) ℝ) (a : Vec n) (y : Vec m) :
    ⟪Matrix.toEuclideanLin G a, y⟫_ℝ = ⟪a, Matrix.toEuclideanLin G.transpose y⟫_ℝ := by
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, map_sum, conj_trivial, Finset.mul_sum, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `G (B w) = (G B) w`. -/
lemma toEuclideanLin_mulVec (G : Matrix (Fin m) (Fin n) ℝ) (B : Mat n d) (w : Vec d) :
    Matrix.toEuclideanLin G (Mat.mulVec B w) = Mat.mulVec (Mat.leftMul G B) w := by
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Mat.mulVec_apply,
    Finset.mul_sum, Mat.leftMul, Mat.ofMatrix_apply, Matrix.mul_apply, Mat.toMatrix_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨G B, z⟩ = ⟨B, G^* z⟩`. -/
lemma inner_leftMul_left (G : Matrix (Fin m) (Fin n) ℝ) (B : Mat n d) (z : Mat m d) :
    ⟪Mat.leftMul G B, z⟫_ℝ = ⟪B, Mat.leftMul G.transpose z⟫_ℝ := by
  simp only [Mat.leftMul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Mat.ofMatrix_apply, Matrix.mul_apply, Mat.toMatrix_apply,
    Finset.mul_sum, Matrix.transpose_apply, Finset.sum_mul]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Young's inequality `⟨a, b⟩ ≤ ε |b|² + |a|² / (4ε)`. -/
lemma inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E)
    {ε : ℝ} (hε : 0 < ε) : ⟪a, b⟫_ℝ ≤ ε * ‖b‖ ^ 2 + 1 / (4 * ε) * ‖a‖ ^ 2 := by
  have h1 := real_inner_le_norm a b
  have h2 : ‖a‖ * ‖b‖ ≤ ε * ‖b‖ ^ 2 + 1 / (4 * ε) * ‖a‖ ^ 2 := by
    have h3 : 0 ≤ (2 * ε * ‖b‖ - ‖a‖) ^ 2 / (4 * ε) := by positivity
    have h4 : (2 * ε * ‖b‖ - ‖a‖) ^ 2 / (4 * ε)
        = ε * ‖b‖ ^ 2 + 1 / (4 * ε) * ‖a‖ ^ 2 - ‖a‖ * ‖b‖ := by
      field_simp
      ring
    linarith
  linarith

/-- The pointwise bound of one step: Young's inequality on the cross terms with the data and on
the product of the two drifts. -/
lemma step_integrand_le (G : Matrix (Fin m) (Fin n) ℝ) {normG : ℝ}
    (hn : 0 ≤ normG) (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ normG * ‖v‖) {τ ε₂ ε₃ : ℝ}
    (hτ : 0 ≤ τ)
    (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (x : Vec n) (y : Vec m) (z : Mat m d) (δb db : Vec n)
    (δσ dσ : Mat n d) (δf df : Vec m) :
    ⟪δb + db, Matrix.toEuclideanLin G.transpose y⟫_ℝ - ⟪Matrix.toEuclideanLin G x, δf + df⟫_ℝ
      + ⟪δσ + dσ, Mat.leftMul G.transpose z⟫_ℝ
      - τ * ⟪Matrix.toEuclideanLin G (δb + db), δf + df⟫_ℝ
    ≤ (⟪δb, Matrix.toEuclideanLin G.transpose y⟫_ℝ + ⟪δσ, Mat.leftMul G.transpose z⟫_ℝ
        + ⟪-δf, Matrix.toEuclideanLin G x⟫_ℝ)
      + (ε₂ * ‖Matrix.toEuclideanLin G x‖ ^ 2
        + ε₃ * (‖Matrix.toEuclideanLin G.transpose y‖ ^ 2 + ‖Mat.leftMul G.transpose z‖ ^ 2)
        + (1 / (4 * ε₂) + τ) * ‖df‖ ^ 2 + (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db‖ ^ 2
        + 1 / (4 * ε₃) * ‖dσ‖ ^ 2)
      + τ * (normG ^ 2 * ‖δb‖ ^ 2 + ‖δf‖ ^ 2) := by
  have y1 := inner_le_young db (Matrix.toEuclideanLin G.transpose y) hε₃
  have y2 := inner_le_young (-df) (Matrix.toEuclideanLin G x) hε₂
  have y3 := inner_le_young dσ (Mat.leftMul G.transpose z) hε₃
  rw [norm_neg] at y2
  -- the product of the drifts
  have hprod : -⟪Matrix.toEuclideanLin G (δb + db), δf + df⟫_ℝ
      ≤ normG ^ 2 * ‖δb‖ ^ 2 + normG ^ 2 * ‖db‖ ^ 2 + ‖δf‖ ^ 2 + ‖df‖ ^ 2 := by
    have h1 : -⟪Matrix.toEuclideanLin G (δb + db), δf + df⟫_ℝ
        ≤ ‖Matrix.toEuclideanLin G (δb + db)‖ * ‖δf + df‖ := by
      have := abs_real_inner_le_norm (Matrix.toEuclideanLin G (δb + db)) (δf + df)
      linarith [neg_abs_le ⟪Matrix.toEuclideanLin G (δb + db), δf + df⟫_ℝ]
    have h2 := hG (δb + db)
    have h3 := norm_add_le δb db
    have h4 := norm_add_le δf df
    have h5 : ‖Matrix.toEuclideanLin G (δb + db)‖ * ‖δf + df‖
        ≤ normG * (‖δb‖ + ‖db‖) * (‖δf‖ + ‖df‖) :=
      mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h3 hn)) h4 (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg (normG * (‖δb‖ + ‖db‖) - (‖δf‖ + ‖df‖)), sq_nonneg (‖δb‖ - ‖db‖),
      sq_nonneg (‖δf‖ - ‖df‖), sq_nonneg normG, mul_nonneg hn hn]
  have hτp := mul_le_mul_of_nonneg_left hprod hτ
  have e1 : ⟪-df, Matrix.toEuclideanLin G x⟫_ℝ = -⟪Matrix.toEuclideanLin G x, df⟫_ℝ := by
    rw [inner_neg_left, real_inner_comm]
  have e2 : ⟪-δf, Matrix.toEuclideanLin G x⟫_ℝ = -⟪Matrix.toEuclideanLin G x, δf⟫_ℝ := by
    rw [inner_neg_left, real_inner_comm]
  rw [e1] at y2
  rw [e2]
  simp only [inner_add_left, inner_add_right] at hτp ⊢
  nlinarith [y1, y2, y3, hτp]

end Identities

section L2

variable {m : MeasurableSpace Ω} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma MemL2At.clm {X : Ω → E} (h : MemL2At P m X) (L : E →L[ℝ] F) :
    MemL2At P m fun ω => L (X ω) :=
  ⟨L.continuous.comp_stronglyMeasurable h.1, L.comp_memLp' h.2⟩

omit [NormedSpace ℝ E] in
lemma MemL2At.add {X Y : Ω → E} (hX : MemL2At P m X) (hY : MemL2At P m Y) :
    MemL2At P m fun ω => X ω + Y ω :=
  ⟨hX.1.add hY.1, hX.2.add hY.2⟩

omit [NormedSpace ℝ E] in
lemma MemL2At.sub {X Y : Ω → E} (hX : MemL2At P m X) (hY : MemL2At P m Y) :
    MemL2At P m fun ω => X ω - Y ω :=
  ⟨hX.1.sub hY.1, hX.2.sub hY.2⟩

lemma MemL2At.const_smul {X : Ω → E} (hX : MemL2At P m X) (c : ℝ) :
    MemL2At P m fun ω => c • X ω :=
  ⟨hX.1.const_smul c, hX.2.const_smul c⟩

omit [NormedSpace ℝ E] in
lemma MemL2At.neg {X : Ω → E} (hX : MemL2At P m X) : MemL2At P m fun ω => -X ω :=
  ⟨hX.1.neg, hX.2.neg⟩

end L2

section Step

variable {𝓕 : Filtration ℝ m0} {T : ℝ} {N n m d : ℕ}

/-- **The expectation of one step of `⟨G δX, δY⟩`.** If `X' = X + τ_N A + B ΔW_i` and
`Y' = Y - τ_N F + Z ΔW_i + μ` with `X, A, B, Y, F, Z` in `L²(𝓕_{t_i})` and `μ` as in
`integral_inner_step`, then `𝔼⟨G X', Y'⟩ = 𝔼⟨G X, Y⟩
+ τ_N 𝔼[⟨A, G^* Y⟩ - ⟨G X, F⟩ + ⟨B, G^* Z⟩ - τ_N ⟨G A, F⟩]`. -/
lemma integral_inner_G_step [IsFiniteMeasure P] (hT : 0 ≤ T)
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N)
    (G : Matrix (Fin m) (Fin n) ℝ) {X X' A : Ω → Vec n} {B : Ω → Mat n d}
    {Y Y' F : Ω → Vec m} {Z : Ω → Mat m d} {μ : Ω → Vec m}
    (hX : MemL2At P (𝓕 (gridTime T N i)) X) (hA : MemL2At P (𝓕 (gridTime T N i)) A)
    (hB : MemL2At P (𝓕 (gridTime T N i)) B) (hY : MemL2At P (𝓕 (gridTime T N i)) Y)
    (hF : MemL2At P (𝓕 (gridTime T N i)) F) (hZ : MemL2At P (𝓕 (gridTime T N i)) Z)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (gridTime T N i)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (gridTime T N i)] =ᵐ[P] 0)
    (hX' : ∀ᵐ ω ∂P, X' ω = X ω + stepSize T N • A ω + Mat.mulVec (B ω) (increment W i ω))
    (hY' : ∀ᵐ ω ∂P,
      Y' ω = Y ω - stepSize T N • F ω + Mat.mulVec (Z ω) (increment W i ω) + μ ω) :
    ∫ ω, ⟪Matrix.toEuclideanLin G (X' ω), Y' ω⟫_ℝ ∂P
      = ∫ ω, ⟪Matrix.toEuclideanLin G (X ω), Y ω⟫_ℝ ∂P
        + stepSize T N * ∫ ω, (⟪A ω, Matrix.toEuclideanLin G.transpose (Y ω)⟫_ℝ
          - ⟪Matrix.toEuclideanLin G (X ω), F ω⟫_ℝ
          + ⟪B ω, Mat.leftMul G.transpose (Z ω)⟫_ℝ
          - stepSize T N * ⟪Matrix.toEuclideanLin G (A ω), F ω⟫_ℝ) ∂P := by
  set τ := stepSize T N
  set w := increment W i
  set Lg : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  have hLg : ∀ v, Lg v = Matrix.toEuclideanLin G v := fun _ => rfl
  set p : Ω → Vec m := fun ω => Lg (X ω) + τ • Lg (A ω)
  set K : Ω → Mat m d := fun ω => Mat.leftMulL G (B ω)
  set q : Ω → Vec m := fun ω => Y ω - τ • F ω
  have hp : MemL2At P (𝓕 (gridTime T N i)) p := (hX.clm Lg).add ((hA.clm Lg).const_smul τ)
  have hK : MemL2At P (𝓕 (gridTime T N i)) K := hB.clm (Mat.leftMulL G)
  have hq : MemL2At P (𝓕 (gridTime T N i)) q := hY.sub (hF.const_smul τ)
  have hstep := integral_inner_step hT hW i hp hq hK hZ hμ hμ0 hμW
  have hae : (fun ω => ⟪Matrix.toEuclideanLin G (X' ω), Y' ω⟫_ℝ) =ᵐ[P]
      fun ω => ⟪p ω + Mat.mulVec (K ω) (w ω), q ω + Mat.mulVec (Z ω) (w ω) + μ ω⟫_ℝ := by
    filter_upwards [hX', hY'] with ω h1 h2
    rw [h1, h2]
    simp only [p, K, q, hLg, Mat.leftMulL_apply, map_add, map_smul, toEuclideanLin_mulVec]
  rw [integral_congr_ae hae, hstep]
  -- the pointwise identity
  have hpt : ∀ ω, ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, Z ω⟫_ℝ
      = ⟪Matrix.toEuclideanLin G (X ω), Y ω⟫_ℝ
        + τ * (⟪A ω, Matrix.toEuclideanLin G.transpose (Y ω)⟫_ℝ
          - ⟪Matrix.toEuclideanLin G (X ω), F ω⟫_ℝ
          + ⟪B ω, Mat.leftMul G.transpose (Z ω)⟫_ℝ
          - τ * ⟪Matrix.toEuclideanLin G (A ω), F ω⟫_ℝ) := by
    intro ω
    simp only [p, K, q, hLg, Mat.leftMulL_apply, inner_add_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [inner_leftMul_left, inner_toEuclideanLin_left G (A ω)]
    ring
  have i1 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ) P := integrable_inner_of_memLp hp.2 hq.2
  have i2 : Integrable (fun ω => ⟪K ω, Z ω⟫_ℝ) P := integrable_inner_of_memLp hK.2 hZ.2
  have i3 : Integrable (fun ω => ⟪Matrix.toEuclideanLin G (X ω), Y ω⟫_ℝ) P :=
    integrable_inner_of_memLp (hX.clm Lg).2 hY.2
  have i12 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, Z ω⟫_ℝ) P := i1.add (i2.const_mul τ)
  have i4 : Integrable (fun ω => τ * (⟪A ω, Matrix.toEuclideanLin G.transpose (Y ω)⟫_ℝ
          - ⟪Matrix.toEuclideanLin G (X ω), F ω⟫_ℝ
          + ⟪B ω, Mat.leftMul G.transpose (Z ω)⟫_ℝ
          - τ * ⟪Matrix.toEuclideanLin G (A ω), F ω⟫_ℝ)) P :=
    (i12.sub i3).congr (ae_of_all _ fun ω => by simp only [Pi.sub_apply, hpt ω]; ring)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 (i2.const_mul τ),
    ← integral_add i3 i4]
  exact integral_congr_ae (ae_of_all _ hpt)

end Step

section Monotone

variable {n m d : ℕ}

/-- **Monotonicity along the family (2.3).** For a generator with (H.1)(1) and `λ₀ ∈ [0, 1]`,
the coefficients `b^λ₀, σ^λ₀, f^λ₀` of (2.3) at two square-integrable triples satisfy
`𝔼[⟨δb^λ₀, G^* δY⟩ + ⟨δσ^λ₀, G^* δZ⟩ + ⟨-δf^λ₀, G δX⟩]
≤ -𝔼[β₂ |G δX|² + β₁ (|G^* δY|² + |G^* δZ|²)]`. -/
lemma integral_lambda_monotone {T : ℝ} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ} (hmono : MonotonicityH1 P T gen G α β₁ β₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {lam : ℝ} (hlam : 0 ≤ lam)
    {X₁ X₂ : Ω → Vec n} {Y₁ Y₂ : Ω → Vec m} {Z₁ Z₂ : Ω → Mat m d}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P)
    (hb : MemLp (fun ω => gen.b ω t (Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω))
        (law P fun ω => Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω))
      - gen.b ω t (Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω))
        (law P fun ω => Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω))) 2 P)
    (hσ : MemLp (fun ω => gen.σ ω t (Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω))
        (law P fun ω => Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω))
      - gen.σ ω t (Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω))
        (law P fun ω => Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω))) 2 P)
    (hf : MemLp (fun ω => gen.f ω t (Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω))
        (law P fun ω => Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω))
      - gen.f ω t (Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω))
        (law P fun ω => Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω))) 2 P) :
    let Θ₁ := fun ω => Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω)
    let Θ₂ := fun ω => Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω)
    let gx := fun ω => Matrix.toEuclideanLin G (X₁ ω - X₂ ω)
    let gy := fun ω => Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)
    let gz := fun ω => Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)
    ∫ ω, (⟪(1 - lam) • β₁ • -gy ω
          + lam • (gen.b ω t (Θ₁ ω) (law P Θ₁) - gen.b ω t (Θ₂ ω) (law P Θ₂)), gy ω⟫_ℝ
        + ⟪(1 - lam) • β₁ • -gz ω
          + lam • (gen.σ ω t (Θ₁ ω) (law P Θ₁) - gen.σ ω t (Θ₂ ω) (law P Θ₂)), gz ω⟫_ℝ
        + ⟪-((1 - lam) • β₂ • gx ω
          + lam • (gen.f ω t (Θ₁ ω) (law P Θ₁) - gen.f ω t (Θ₂ ω) (law P Θ₂))), gx ω⟫_ℝ) ∂P
      ≤ -∫ ω, (β₂ * ‖gx ω‖ ^ 2 + β₁ * (‖gy ω‖ ^ 2 + ‖gz ω‖ ^ 2)) ∂P := by
  intro Θ₁ Θ₂ gx gy gz
  have h := hmono.coeff t ht X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂
  simp only at h
  set Lx : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  set Ly : Vec m →L[ℝ] Vec n :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)
  have hgx : MemLp gx 2 P := Lx.comp_memLp' (hX₁.sub hX₂)
  have hgy : MemLp gy 2 P := Ly.comp_memLp' (hY₁.sub hY₂)
  have hgz : MemLp gz 2 P := (Mat.leftMulL G.transpose).comp_memLp' (hZ₁.sub hZ₂)
  -- the pieces
  set Jb := fun ω => ⟪gen.b ω t (Θ₁ ω) (law P Θ₁) - gen.b ω t (Θ₂ ω) (law P Θ₂), gy ω⟫_ℝ
  set Jσ := fun ω => ⟪gen.σ ω t (Θ₁ ω) (law P Θ₁) - gen.σ ω t (Θ₂ ω) (law P Θ₂), gz ω⟫_ℝ
  set Jf := fun ω => ⟪-gen.f ω t (Θ₁ ω) (law P Θ₁) + gen.f ω t (Θ₂ ω) (law P Θ₂), gx ω⟫_ℝ
  have iJb : Integrable Jb P := integrable_inner_of_memLp hb hgy
  have iJσ : Integrable Jσ P := integrable_inner_of_memLp hσ hgz
  have iJf : Integrable Jf P := (integrable_inner_of_memLp hf.neg hgx).congr
    (ae_of_all _ fun ω => by simp only [Jf, Pi.neg_apply]; congr 1; abel)
  have ix : Integrable (fun ω => ‖gx ω‖ ^ 2) P := hgx.norm.integrable_sq
  have iy : Integrable (fun ω => ‖gy ω‖ ^ 2) P := hgy.norm.integrable_sq
  have iz : Integrable (fun ω => ‖gz ω‖ ^ 2) P := hgz.norm.integrable_sq
  have hpt : ∀ ω, ⟪(1 - lam) • β₁ • -gy ω
          + lam • (gen.b ω t (Θ₁ ω) (law P Θ₁) - gen.b ω t (Θ₂ ω) (law P Θ₂)), gy ω⟫_ℝ
        + ⟪(1 - lam) • β₁ • -gz ω
          + lam • (gen.σ ω t (Θ₁ ω) (law P Θ₁) - gen.σ ω t (Θ₂ ω) (law P Θ₂)), gz ω⟫_ℝ
        + ⟪-((1 - lam) • β₂ • gx ω
          + lam • (gen.f ω t (Θ₁ ω) (law P Θ₁) - gen.f ω t (Θ₂ ω) (law P Θ₂))), gx ω⟫_ℝ
      = -(1 - lam) * (β₂ * ‖gx ω‖ ^ 2 + β₁ * (‖gy ω‖ ^ 2 + ‖gz ω‖ ^ 2))
        + lam * (Jb ω + Jσ ω + Jf ω) := by
    intro ω
    have e : -(gen.f ω t (Θ₁ ω) (law P Θ₁) - gen.f ω t (Θ₂ ω) (law P Θ₂))
        = -gen.f ω t (Θ₁ ω) (law P Θ₁) + gen.f ω t (Θ₂ ω) (law P Θ₂) := by abel
    simp only [Jb, Jσ, Jf, neg_add, ← smul_neg, inner_add_left, inner_smul_left, inner_neg_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, e]
    ring
  have iL : Integrable (fun ω => β₂ * ‖gx ω‖ ^ 2 + β₁ * (‖gy ω‖ ^ 2 + ‖gz ω‖ ^ 2)) P :=
    (ix.const_mul β₂).add ((iy.add iz).const_mul β₁)
  have hL : ∫ ω, (β₂ * ‖gx ω‖ ^ 2 + β₁ * (‖gy ω‖ ^ 2 + ‖gz ω‖ ^ 2)) ∂P
      = β₂ * ∫ ω, ‖gx ω‖ ^ 2 ∂P + β₁ * (∫ ω, ‖gy ω‖ ^ 2 ∂P + ∫ ω, ‖gz ω‖ ^ 2 ∂P) := by
    have e1 := integral_add (ix.const_mul β₂) ((iy.add iz).const_mul β₁)
    simp only [Pi.add_apply] at e1
    rw [e1, integral_const_mul, integral_const_mul, integral_add iy iz]
  have hJ : ∫ ω, (Jb ω + Jσ ω + Jf ω) ∂P = ∫ ω, Jb ω ∂P + ∫ ω, Jσ ω ∂P + ∫ ω, Jf ω ∂P := by
    have e1 := integral_add (iJb.add iJσ) iJf
    simp only [Pi.add_apply] at e1
    rw [e1, integral_add iJb iJσ]
  have hmon : ∫ ω, (Jb ω + Jσ ω + Jf ω) ∂P
      ≤ -∫ ω, (β₂ * ‖gx ω‖ ^ 2 + β₁ * (‖gy ω‖ ^ 2 + ‖gz ω‖ ^ 2)) ∂P := by
    rw [hJ, hL]
    linarith
  have e1 := integral_add (iL.const_mul (-(1 - lam))) (((iJb.add iJσ).add iJf).const_mul lam)
  simp only [Pi.add_apply] at e1
  rw [integral_congr_ae (ae_of_all _ hpt), e1, integral_const_mul, integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hmon hlam]

end Monotone

section Lipschitz

variable {n m d : ℕ}

/-- For a coefficient that is Lipschitz in the state and the law (in `𝒲₂`) with constant `L`,
the difference at two square-integrable random variables is square integrable, with
`𝔼|φ(X₁, ℙ_{X₁}) - φ(X₂, ℙ_{X₂})|² ≤ 4 L² 𝔼|X₁ - X₂|²`. -/
lemma lipschitz_diff_bound [IsProbabilityMeasure P] {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] {L : ℝ} {φ : Ω → E → Measure E → F}
    (hφ : ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω)) {X₁ X₂ : Ω → E} (h₁ : MemLp X₁ 2 P)
    (h₂ : MemLp X₂ 2 P)
    (hm : AEStronglyMeasurable (fun ω => φ ω (X₁ ω) (law P X₁) - φ ω (X₂ ω) (law P X₂)) P) :
    MemLp (fun ω => φ ω (X₁ ω) (law P X₁) - φ ω (X₂ ω) (law P X₂)) 2 P ∧
      ∫ ω, ‖φ ω (X₁ ω) (law P X₁) - φ ω (X₂ ω) (law P X₂)‖ ^ 2 ∂P
        ≤ 4 * L ^ 2 * ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P := by
  have h := meanSq_sub_le_of_isLipschitzW2 hφ h₁ h₂
  have hfin : meanSq P (fun ω => φ ω (X₁ ω) (law P X₁) - φ ω (X₂ ω) (law P X₂)) < ∞ :=
    h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (meanSq_lt_top_of_memLp (h₁.sub h₂)))
  have hmem := memLp_of_meanSq_lt_top hm hfin
  refine ⟨hmem, ?_⟩
  rw [meanSq_eq_ofReal_integral hmem,
    meanSq_eq_ofReal_integral (X := fun ω => X₁ ω - X₂ ω) (h₁.sub h₂),
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **The bound on the drifts' differences** (the last display of the proof of Lemma A.2): with
`δb^λ = (1-λ)β₁(-G^*δY) + λ δb` and `δf^λ = (1-λ)β₂ G δX + λ δf`,
`𝔼[‖G‖² |δb^λ|² + |δf^λ|²] ≤ C₀ 𝔼[|δX|² + |δY|² + |δZ|²]` when `𝔼|δb|²` and `𝔼|δf|²` are at most
`4 L² 𝔼[|δX|² + |δY|² + |δZ|²]`. -/
lemma integral_drift_sq_le (G : Matrix (Fin m) (Fin n) ℝ) {normG normGt β₁ β₂ L lam : ℝ}
    (hGx : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ normG * ‖v‖)
    (hGt : ∀ v, ‖Matrix.toEuclideanLin G.transpose v‖ ≤ normGt * ‖v‖)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {x Δb : Ω → Vec n} {y Δf : Ω → Vec m} {z : Ω → Mat m d}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hz : MemLp z 2 P) (hb : MemLp Δb 2 P)
    (hf : MemLp Δf 2 P)
    (hbL : ∫ ω, ‖Δb ω‖ ^ 2 ∂P ≤ 4 * L ^ 2 * ∫ ω, (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) ∂P)
    (hfL : ∫ ω, ‖Δf ω‖ ^ 2 ∂P ≤ 4 * L ^ 2 * ∫ ω, (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) ∂P) :
    ∫ ω, (normG ^ 2 * ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)
        + lam • Δb ω‖ ^ 2
        + ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω‖ ^ 2) ∂P
      ≤ (normG ^ 2 * (2 * β₁ ^ 2 * normGt ^ 2 + 8 * L ^ 2) + 2 * β₂ ^ 2 * normG ^ 2 + 8 * L ^ 2)
        * ∫ ω, (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) ∂P := by
  obtain ⟨hl0, hl1⟩ := hlam
  set D := fun ω => ‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2
  have ix := hx.norm.integrable_sq
  have iy := hy.norm.integrable_sq
  have iz := hz.norm.integrable_sq
  have ib := hb.norm.integrable_sq
  have iff := hf.norm.integrable_sq
  have iD : Integrable D P := (ix.add iy).add iz
  -- the pointwise bound
  have hpt : ∀ ω, normG ^ 2 * ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)
        + lam • Δb ω‖ ^ 2
        + ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω‖ ^ 2
      ≤ 2 * β₁ ^ 2 * normG ^ 2 * normGt ^ 2 * ‖y ω‖ ^ 2 + 2 * normG ^ 2 * ‖Δb ω‖ ^ 2
        + (2 * β₂ ^ 2 * normG ^ 2 * ‖x ω‖ ^ 2 + 2 * ‖Δf ω‖ ^ 2) := by
    intro ω
    have hsq : ∀ {E : Type} [NormedAddCommGroup E] (a b : E),
        ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
      nlinarith [norm_add_le a b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
    have h1 := hsq ((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)) (lam • Δb ω)
    have h2 := hsq ((1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω)) (lam • Δf ω)
    have l1 : ‖lam‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hl0]; exact hl1
    have l2 : ‖1 - lam‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    have n1 : ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
        ≤ β₁ ^ 2 * normGt ^ 2 * ‖y ω‖ ^ 2 := by
      rw [norm_smul, norm_smul, norm_neg]
      have := hGt (y ω)
      have h0 : 0 ≤ ‖Matrix.toEuclideanLin G.transpose (y ω)‖ := norm_nonneg _
      calc (‖1 - lam‖ * (‖β₁‖ * ‖Matrix.toEuclideanLin G.transpose (y ω)‖)) ^ 2
          ≤ (1 * (‖β₁‖ * (normGt * ‖y ω‖))) ^ 2 := by gcongr
        _ = β₁ ^ 2 * normGt ^ 2 * ‖y ω‖ ^ 2 := by
            rw [Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have n2 : ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω)‖ ^ 2
        ≤ β₂ ^ 2 * normG ^ 2 * ‖x ω‖ ^ 2 := by
      rw [norm_smul, norm_smul]
      have := hGx (x ω)
      have h0 : 0 ≤ ‖Matrix.toEuclideanLin G (x ω)‖ := norm_nonneg _
      calc (‖1 - lam‖ * (‖β₂‖ * ‖Matrix.toEuclideanLin G (x ω)‖)) ^ 2
          ≤ (1 * (‖β₂‖ * (normG * ‖x ω‖))) ^ 2 := by gcongr
        _ = β₂ ^ 2 * normG ^ 2 * ‖x ω‖ ^ 2 := by
            rw [Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have n3 : ‖lam • Δb ω‖ ^ 2 ≤ ‖Δb ω‖ ^ 2 := by
      rw [norm_smul]
      calc (‖lam‖ * ‖Δb ω‖) ^ 2 ≤ (1 * ‖Δb ω‖) ^ 2 := by gcongr
        _ = _ := by ring
    have n4 : ‖lam • Δf ω‖ ^ 2 ≤ ‖Δf ω‖ ^ 2 := by
      rw [norm_smul]
      calc (‖lam‖ * ‖Δf ω‖) ^ 2 ≤ (1 * ‖Δf ω‖) ^ 2 := by gcongr
        _ = _ := by ring
    have g0 : 0 ≤ normG ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 g0, mul_le_mul_of_nonneg_left n1 g0,
      mul_le_mul_of_nonneg_left n3 g0]
  have iR : Integrable (fun ω => 2 * β₁ ^ 2 * normG ^ 2 * normGt ^ 2 * ‖y ω‖ ^ 2
      + 2 * normG ^ 2 * ‖Δb ω‖ ^ 2 + (2 * β₂ ^ 2 * normG ^ 2 * ‖x ω‖ ^ 2 + 2 * ‖Δf ω‖ ^ 2)) P :=
    ((iy.const_mul _).add (ib.const_mul _)).add ((ix.const_mul _).add (iff.const_mul _))
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) iR
    (ae_of_all _ hpt)).trans ?_
  have e1 := integral_add ((iy.const_mul (2 * β₁ ^ 2 * normG ^ 2 * normGt ^ 2)).add
    (ib.const_mul (2 * normG ^ 2))) ((ix.const_mul (2 * β₂ ^ 2 * normG ^ 2)).add
    (iff.const_mul 2))
  have e2 := integral_add (iy.const_mul (2 * β₁ ^ 2 * normG ^ 2 * normGt ^ 2))
    (ib.const_mul (2 * normG ^ 2))
  have e3 := integral_add (ix.const_mul (2 * β₂ ^ 2 * normG ^ 2)) (iff.const_mul 2)
  simp only [Pi.add_apply] at e1 e2 e3
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have hyD : ∫ ω, ‖y ω‖ ^ 2 ∂P ≤ ∫ ω, D ω ∂P :=
    integral_mono iy iD fun ω => by simp only [D]; nlinarith [sq_nonneg ‖x ω‖, sq_nonneg ‖z ω‖]
  have hxD : ∫ ω, ‖x ω‖ ^ 2 ∂P ≤ ∫ ω, D ω ∂P :=
    integral_mono ix iD fun ω => by simp only [D]; nlinarith [sq_nonneg ‖y ω‖, sq_nonneg ‖z ω‖]
  have c1 : 0 ≤ 2 * β₁ ^ 2 * normG ^ 2 * normGt ^ 2 := by positivity
  have c2 : 0 ≤ 2 * β₂ ^ 2 * normG ^ 2 := by positivity
  have c3 : 0 ≤ 2 * normG ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hyD c1, mul_le_mul_of_nonneg_left hxD c2,
    mul_le_mul_of_nonneg_left hbL c3, hfL]

end Lipschitz

section StepBound

variable {𝓕 : Filtration ℝ m0} {T : ℝ} {N n m d : ℕ}

/-- **The bound of one step of `⟨G δX, δY⟩`.** For the differences `x, y, z` of two solutions
of (2.3) at `t_i`, with `δb^λ = (1-λ)β₁(-G^* y) + λ Δb`, `δσ^λ = (1-λ)β₁(-G^* z) + λ Δσ`,
`δf^λ = (1-λ)β₂ G x + λ Δf` and the data differences `db, dσ, df`, the increment of
`𝔼⟨G δX, δY⟩` over one step is at most
`τ_N (-𝔼[β₂|Gx|² + β₁(|G^*y|² + |G^*z|²)] + 𝔼[the data terms] + τ_N C₀ 𝔼[|x|² + |y|² + |z|²])`,
given the monotonicity and the drift bounds. -/
lemma step_bound [IsFiniteMeasure P] (hT : 0 ≤ T)
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N)
    (G : Matrix (Fin m) (Fin n) ℝ) {normG : ℝ} (hn : 0 ≤ normG)
    (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ normG * ‖v‖) {β₁ β₂ lam ε₂ ε₃ C₀ : ℝ}
    (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    {x x' Δb db : Ω → Vec n} {Δσ dσ : Ω → Mat n d} {y y' Δf df μ : Ω → Vec m}
    {z : Ω → Mat m d}
    (hx : MemL2At P (𝓕 (gridTime T N i)) x) (hy : MemL2At P (𝓕 (gridTime T N i)) y)
    (hz : MemL2At P (𝓕 (gridTime T N i)) z) (hΔb : MemL2At P (𝓕 (gridTime T N i)) Δb)
    (hΔσ : MemL2At P (𝓕 (gridTime T N i)) Δσ) (hΔf : MemL2At P (𝓕 (gridTime T N i)) Δf)
    (hdb : MemL2At P (𝓕 (gridTime T N i)) db) (hdσ : MemL2At P (𝓕 (gridTime T N i)) dσ)
    (hdf : MemL2At P (𝓕 (gridTime T N i)) df)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (gridTime T N i)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (gridTime T N i)] =ᵐ[P] 0)
    (hx' : ∀ᵐ ω ∂P, x' ω = x ω
      + stepSize T N • (((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)
        + lam • Δb ω) + db ω)
      + Mat.mulVec (((1 - lam) • β₁ • -Mat.leftMul G.transpose (z ω) + lam • Δσ ω) + dσ ω)
        (increment W i ω))
    (hy' : ∀ᵐ ω ∂P, y' ω = y ω
      - stepSize T N • (((1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω) + df ω)
      + Mat.mulVec (z ω) (increment W i ω) + μ ω)
    (hmono : ∫ ω, (⟪(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω) + lam • Δb ω,
          Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
        + ⟪(1 - lam) • β₁ • -Mat.leftMul G.transpose (z ω) + lam • Δσ ω,
          Mat.leftMul G.transpose (z ω)⟫_ℝ
        + ⟪-((1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω),
          Matrix.toEuclideanLin G (x ω)⟫_ℝ) ∂P
      ≤ -∫ ω, (β₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + β₁ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)) ∂P)
    (hdrift : ∫ ω, (normG ^ 2 * ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)
        + lam • Δb ω‖ ^ 2
        + ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω‖ ^ 2) ∂P
      ≤ C₀ * ∫ ω, (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) ∂P) :
    ∫ ω, ⟪Matrix.toEuclideanLin G (x' ω), y' ω⟫_ℝ ∂P
        - ∫ ω, ⟪Matrix.toEuclideanLin G (x ω), y ω⟫_ℝ ∂P
      ≤ stepSize T N * (-∫ ω, (β₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + β₁ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)) ∂P
        + ∫ ω, (ε₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + ε₃ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)
          + (1 / (4 * ε₂) + stepSize T N) * ‖df ω‖ ^ 2
          + (1 / (4 * ε₃) + stepSize T N * normG ^ 2) * ‖db ω‖ ^ 2
          + 1 / (4 * ε₃) * ‖dσ ω‖ ^ 2) ∂P
        + stepSize T N * (C₀ * ∫ ω, (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) ∂P)) := by
  set τ := stepSize T N
  have hτ : 0 ≤ τ := stepSize_nonneg hT N
  set m' := 𝓕 (gridTime T N i)
  set Lx : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  set Ly : Vec m →L[ℝ] Vec n :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)
  set Lz : Mat m d →L[ℝ] Mat n d := Mat.leftMulL G.transpose
  have hgx : MemL2At P m' fun ω => Matrix.toEuclideanLin G (x ω) := hx.clm Lx
  have hgy : MemL2At P m' fun ω => Matrix.toEuclideanLin G.transpose (y ω) := hy.clm Ly
  have hgz : MemL2At P m' fun ω => Mat.leftMul G.transpose (z ω) := hz.clm Lz
  set δb := fun ω => (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω) + lam • Δb ω
  set δσ := fun ω => (1 - lam) • β₁ • -Mat.leftMul G.transpose (z ω) + lam • Δσ ω
  set δf := fun ω => (1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω
  have hδb : MemL2At P m' δb := (hgy.neg.const_smul β₁ |>.const_smul (1 - lam)).add
    (hΔb.const_smul lam)
  have hδσ : MemL2At P m' δσ := (hgz.neg.const_smul β₁ |>.const_smul (1 - lam)).add
    (hΔσ.const_smul lam)
  have hδf : MemL2At P m' δf := ((hgx.const_smul β₂).const_smul (1 - lam)).add
    (hΔf.const_smul lam)
  have hA : MemL2At P m' fun ω => δb ω + db ω := hδb.add hdb
  have hB : MemL2At P m' fun ω => δσ ω + dσ ω := hδσ.add hdσ
  have hF : MemL2At P m' fun ω => δf ω + df ω := hδf.add hdf
  have hstep := integral_inner_G_step hT hW i G hx hA hB hy hF hz hμ hμ0 hμW hx' hy'
  rw [hstep, add_sub_cancel_left]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  -- the pointwise bound and integrability
  have hpt := fun ω => step_integrand_le G hn hG hτ hε₂ hε₃ (x ω) (y ω) (z ω) (δb ω) (db ω)
    (δσ ω) (dσ ω) (δf ω) (df ω)
  have iΦ : Integrable (fun ω => ⟪δb ω + db ω, Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
      - ⟪Matrix.toEuclideanLin G (x ω), δf ω + df ω⟫_ℝ
      + ⟪δσ ω + dσ ω, Mat.leftMul G.transpose (z ω)⟫_ℝ
      - τ * ⟪Matrix.toEuclideanLin G (δb ω + db ω), δf ω + df ω⟫_ℝ) P :=
    (((integrable_inner_of_memLp hA.2 hgy.2).sub (integrable_inner_of_memLp hgx.2 hF.2)).add
      (integrable_inner_of_memLp hB.2 hgz.2)).sub
      ((integrable_inner_of_memLp (hA.clm Lx).2 hF.2).const_mul τ)
  have iM : Integrable (fun ω => ⟪δb ω, Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
      + ⟪δσ ω, Mat.leftMul G.transpose (z ω)⟫_ℝ
      + ⟪-δf ω, Matrix.toEuclideanLin G (x ω)⟫_ℝ) P :=
    ((integrable_inner_of_memLp hδb.2 hgy.2).add (integrable_inner_of_memLp hδσ.2 hgz.2)).add
      (integrable_inner_of_memLp hδf.neg.2 hgx.2)
  have iR : Integrable (fun ω => ε₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + ε₃ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)
          + (1 / (4 * ε₂) + τ) * ‖df ω‖ ^ 2
          + (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db ω‖ ^ 2
          + 1 / (4 * ε₃) * ‖dσ ω‖ ^ 2) P :=
    (((((hgx.2.norm.integrable_sq).const_mul ε₂).add (((hgy.2.norm.integrable_sq).add
      (hgz.2.norm.integrable_sq)).const_mul ε₃)).add ((hdf.2.norm.integrable_sq).const_mul _)).add
      ((hdb.2.norm.integrable_sq).const_mul _)).add ((hdσ.2.norm.integrable_sq).const_mul _)
  have iD : Integrable (fun ω => normG ^ 2 * ‖δb ω‖ ^ 2 + ‖δf ω‖ ^ 2) P :=
    ((hδb.2.norm.integrable_sq).const_mul _).add (hδf.2.norm.integrable_sq)
  have hsum := integral_mono iΦ ((iM.add iR).add (iD.const_mul τ)) hpt
  have e1 := integral_add (iM.add iR) (iD.const_mul τ)
  have e2 := integral_add iM iR
  simp only [Pi.add_apply] at e1 e2 hsum
  rw [e1, e2, integral_const_mul] at hsum
  have hmono' : ∫ ω, (⟪δb ω, Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
      + ⟪δσ ω, Mat.leftMul G.transpose (z ω)⟫_ℝ
      + ⟪-δf ω, Matrix.toEuclideanLin G (x ω)⟫_ℝ) ∂P ≤ _ := hmono
  nlinarith [mul_le_mul_of_nonneg_left hdrift hτ]

end StepBound

end MVFBSDE
