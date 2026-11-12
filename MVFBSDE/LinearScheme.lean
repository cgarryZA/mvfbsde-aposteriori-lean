/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.OrthDecomp
import MVFBSDE.RiccatiMatrix

/-!
# A solution of the linear system (2.3) at `λ = 0`

The construction behind Lemma 2.3 of the paper (arXiv v3, lines 1309–1318 and 5211–5418): for
`β₁, β₂ ≥ 0` the system (2.3) with `λ = 0`,
`ΔX_i = (-β₁ G^* Y_i + φ_i) τ + (-β₁ G^* Z_i + ψ_i) ΔW_i`,
`ΔY_i = -(β₂ G X_i + γ_i) τ + Z_i ΔW_i + ΔM_i`, `X_0 = ξ₀`, `Y_N = G X_N + η`,
is solved by the ansatz `Y_i = P_i X_i + p_i`. The matrices `P_i ∈ ℝ^{m×n}` solve the Riccati
recursion `(I + τβ₁ P_{i+1} G^*) P_i = P_{i+1} + τβ₂ G`, `P_N = G`; they are of the form
`P_i = U diag(r_i) U^* G` with `r_i ≥ 0` (`MVFBSDE.Riccati`). The processes `p` are defined
backwards by `(I + τβ₁ P_{i+1} G^*) p_i = 𝔼_i[p_{i+1}] + τ (P_{i+1} φ_i + γ_i)`, `p_N = η`; the
one-step orthogonal decomposition `p_{i+1} = 𝔼_i[p_{i+1}] + q_i ΔW_i + ΔM_i` gives `q` and the
martingale `M`, and `(I + β₁ P_{i+1} G^*) Z_i = P_{i+1} ψ_i + q_i`. Then `X` is defined forwards.

* `MVFBSDE.LinearScheme.sol`: the tuple `(X, Y, Z, M)`.
* `MVFBSDE.LinearScheme.sol_inSN`, `MVFBSDE.LinearScheme.sol_solvesLambda`: it lies in `𝒮_N`
  and solves (2.3) with `λ = 0`.

The construction does not use that `G` has full rank.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

section Linear

variable {k l p : ℕ}

local notation "L" => Matrix.toEuclideanLin

lemma toEuclideanLin_mul_apply (A : Matrix (Fin k) (Fin l) ℝ) (B : Matrix (Fin l) (Fin p) ℝ)
    (v : Vec p) : L (A * B) v = L A (L B v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

lemma toEuclideanLin_one_apply (v : Vec k) : L (1 : Matrix (Fin k) (Fin k) ℝ) v = v := by
  ext i; simp

lemma toEuclideanLin_add_apply (A B : Matrix (Fin k) (Fin l) ℝ) (v : Vec l) :
    L (A + B) v = L A v + L B v := by
  rw [map_add]; rfl

lemma toEuclideanLin_smul_apply (c : ℝ) (A : Matrix (Fin k) (Fin l) ℝ) (v : Vec l) :
    L (c • A) v = c • L A v := by
  rw [map_smul]; rfl

lemma Mat.leftMul_mul {q : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) (B : Matrix (Fin l) (Fin p) ℝ)
    (z : Mat p q) : Mat.leftMul (A * B) z = Mat.leftMul A (Mat.leftMul B z) := by
  simp [Mat.leftMul, Matrix.mul_assoc]

lemma Mat.leftMul_one {q : ℕ} (z : Mat k q) : Mat.leftMul (1 : Matrix (Fin k) (Fin k) ℝ) z = z := by
  simp [Mat.leftMul]

lemma Mat.leftMul_add {q : ℕ} (A B : Matrix (Fin k) (Fin l) ℝ) (z : Mat l q) :
    Mat.leftMul (A + B) z = Mat.leftMul A z + Mat.leftMul B z := by
  ext ⟨i, j⟩; simp [Mat.leftMul, Matrix.add_mul]

lemma Mat.leftMul_smul {q : ℕ} (c : ℝ) (A : Matrix (Fin k) (Fin l) ℝ) (z : Mat l q) :
    Mat.leftMul (c • A) z = c • Mat.leftMul A z := by
  ext ⟨i, j⟩; simp [Mat.leftMul, Matrix.smul_mul]

end Linear

/-- The algebra of one backward step of the ansatz `Y = P X + p`. -/
lemma backward_step_identity {n m d : ℕ} (G P' Pm : Matrix (Fin m) (Fin n) ℝ)
    (Ainv Binv : Matrix (Fin m) (Fin m) ℝ) (τ β₁ β₂ : ℝ)
    (hA : (1 + (τ * β₁) • (P' * G.transpose)) * Pm = P' + (τ * β₂) • G)
    (hAi : (1 + (τ * β₁) • (P' * G.transpose)) * Ainv = 1)
    (hBi : (1 + β₁ • (P' * G.transpose)) * Binv = 1)
    (X φ : Vec n) (a γ R : Vec m) (ψ : Mat n d) (q : Mat m d) (w : Vec d) (Y : Vec m)
    (Z : Mat m d)
    (hY : Y = Matrix.toEuclideanLin Pm X
      + Matrix.toEuclideanLin Ainv (a + τ • (Matrix.toEuclideanLin P' φ + γ)))
    (hZ : Z = Mat.leftMul Binv (Mat.leftMul P' ψ + q)) :
    Matrix.toEuclideanLin P' (X + τ • (β₁ • -Matrix.toEuclideanLin G.transpose Y + φ)
        + Mat.mulVec (β₁ • -Mat.leftMul G.transpose Z + ψ) w) + (a + Mat.mulVec q w + R) - Y
      = -(τ • (β₂ • Matrix.toEuclideanLin G X + γ)) + Mat.mulVec Z w + R := by
  set Φ : Mat m d →L[ℝ] Vec m := (Mat.mulVecL (k := m) (l := d)).flip w
  have hΦ : ∀ z : Mat m d, Mat.mulVec z w = Φ z := fun z => rfl
  -- the drift relation
  have hi : Y + (τ * β₁) • Matrix.toEuclideanLin P' (Matrix.toEuclideanLin G.transpose Y)
      = Matrix.toEuclideanLin P' X + (τ * β₂) • Matrix.toEuclideanLin G X
        + (a + τ • (Matrix.toEuclideanLin P' φ + γ)) := by
    have e1 := congrArg (fun M => Matrix.toEuclideanLin M X) hA
    have e2 := congrArg (fun M => Matrix.toEuclideanLin M
      (a + τ • (Matrix.toEuclideanLin P' φ + γ))) hAi
    simp only [toEuclideanLin_mul_apply, toEuclideanLin_add_apply, toEuclideanLin_one_apply,
      toEuclideanLin_smul_apply] at e1 e2
    rw [hY]
    generalize Matrix.toEuclideanLin Ainv (a + τ • (Matrix.toEuclideanLin P' φ + γ)) = b at e2 ⊢
    rw [map_add (Matrix.toEuclideanLin G.transpose), map_add (Matrix.toEuclideanLin P'),
      smul_add]
    linear_combination (norm := module) e1 + e2
  -- the diffusion relation
  have hii : Φ Z + β₁ • Φ (Mat.leftMul P' (Mat.leftMul G.transpose Z))
      = Φ (Mat.leftMul P' ψ) + Φ q := by
    have e := congrArg (fun M => Mat.leftMul M (Mat.leftMul P' ψ + q)) hBi
    simp only [Mat.leftMul_mul, Mat.leftMul_add, Mat.leftMul_one, Mat.leftMul_smul] at e
    rw [← hZ] at e
    rw [← map_add, ← e, ← map_smul, ← map_add]
  have hPw : Matrix.toEuclideanLin P' (Mat.mulVec (β₁ • -Mat.leftMul G.transpose Z + ψ) w)
      = -(β₁ • Φ (Mat.leftMul P' (Mat.leftMul G.transpose Z))) + Φ (Mat.leftMul P' ψ) := by
    rw [toEuclideanLin_mulVec, hΦ]
    have : Mat.leftMul P' (β₁ • -Mat.leftMul G.transpose Z + ψ)
        = -(β₁ • Mat.leftMul P' (Mat.leftMul G.transpose Z)) + Mat.leftMul P' ψ := by
      have h := (Mat.leftMulL (l := d) P').map_add (β₁ • -Mat.leftMul G.transpose Z) ψ
      simp only [Mat.leftMulL_apply, map_smul, map_neg] at h
      rw [h, smul_neg]
    rw [this, map_add, map_neg, map_smul]
  have hPx : Matrix.toEuclideanLin P' (X + τ • (β₁ • -Matrix.toEuclideanLin G.transpose Y + φ)
        + Mat.mulVec (β₁ • -Mat.leftMul G.transpose Z + ψ) w)
      = Matrix.toEuclideanLin P' X
        + τ • (β₁ • -Matrix.toEuclideanLin P' (Matrix.toEuclideanLin G.transpose Y)
          + Matrix.toEuclideanLin P' φ)
        + Matrix.toEuclideanLin P' (Mat.mulVec (β₁ • -Mat.leftMul G.transpose Z + ψ) w) := by
    simp only [map_add, map_smul, map_neg]
  rw [hPx, hPw, hΦ q, hΦ Z]
  linear_combination (norm := module) -hi - hii

namespace LinearScheme

variable (P) (𝓕 : Filtration ℝ m0) (T : ℝ) {n m d : ℕ} (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
  (β₁ β₂ : ℝ) (ξ₀ : Ω → Vec n) (s : Sources Ω n m d N) (W : Fin (N + 1) → Ω → Vec d)

/-- The weights `r_i` of the Riccati matrices `P_i = U diag(r_i) U^* G`: `r_N = 1` and
`r_i = (r_{i+1} + τβ₂) / (1 + τβ₁ r_{i+1} κ)`. -/
def rr : Fin (N + 1) → Fin m → ℝ :=
  Fin.reverseInduction (fun _ => 1) fun _ r' a =>
    (r' a + stepSize T N * β₂) / (1 + stepSize T N * β₁ * r' a * Riccati.κ G a)

/-- The Riccati matrices `P_i ∈ ℝ^{m×n}`. -/
def Pm (i : Fin (N + 1)) : Matrix (Fin m) (Fin n) ℝ := Riccati.D G (rr T N G β₁ β₂ i) * G

/-- The inverse of `I + τβ₁ P_{i+1} G^*`. -/
def Ainv (i : Fin N) : Matrix (Fin m) (Fin m) ℝ :=
  Riccati.D G fun a => 1 / (1 + stepSize T N * β₁ * rr T N G β₁ β₂ i.succ a * Riccati.κ G a)

/-- The inverse of `I + β₁ P_{i+1} G^*`. -/
def Binv (i : Fin N) : Matrix (Fin m) (Fin m) ℝ :=
  Riccati.D G fun a => 1 / (1 + β₁ * rr T N G β₁ β₂ i.succ a * Riccati.κ G a)

/-- The processes `p`: `p_N = η` and
`p_i = (I + τβ₁ P_{i+1} G^*)⁻¹ (𝔼_i[p_{i+1}] + τ (P_{i+1} φ_i + γ_i))`. -/
def pp : Fin (N + 1) → Ω → Vec m :=
  Fin.reverseInduction s.η fun i p' ω =>
    Matrix.toEuclideanLin (Ainv T N G β₁ β₂ i) (P[p' | 𝓕 (gridTime T N i)] ω
      + stepSize T N • (Matrix.toEuclideanLin (Pm T N G β₁ β₂ i.succ) (s.φ i ω) + s.γ i ω))

/-- The `Z`-part `q_i` of `p_{i+1}` against `ΔW_i`. -/
def qq (i : Fin N) : Ω → Mat m d :=
  zPart P (𝓕 (gridTime T N i)) (stepSize T N) (pp P 𝓕 T N G β₁ β₂ s i.succ) (increment W i)

/-- The orthogonal remainder `ΔM_i` of `p_{i+1}`. -/
def RR (i : Fin N) : Ω → Vec m :=
  orthPart P (𝓕 (gridTime T N i)) (stepSize T N) (pp P 𝓕 T N G β₁ β₂ s i.succ) (increment W i)

/-- `Z_i = (I + β₁ P_{i+1} G^*)⁻¹ (P_{i+1} ψ_i + q_i)`. -/
def Zs (i : Fin N) : Ω → Mat m d := fun ω =>
  Mat.leftMul (Binv T N G β₁ β₂ i)
    (Mat.leftMul (Pm T N G β₁ β₂ i.succ) (s.ψ i ω) + qq P 𝓕 T N G β₁ β₂ s W i ω)

/-- The forward component, defined by the forward equation of (2.3) at `λ = 0` with
`Y_i = P_i X_i + p_i`. -/
def Xs : Fin (N + 1) → Ω → Vec n :=
  Fin.induction ξ₀ fun i X ω => X ω
    + stepSize T N • (β₁ • -Matrix.toEuclideanLin G.transpose
        (Matrix.toEuclideanLin (Pm T N G β₁ β₂ i.castSucc) (X ω)
          + pp P 𝓕 T N G β₁ β₂ s i.castSucc ω)
      + s.φ i ω)
    + Mat.mulVec (β₁ • -Mat.leftMul G.transpose (Zs P 𝓕 T N G β₁ β₂ s W i ω) + s.ψ i ω)
      (increment W i ω)

/-- `Y_i = P_i X_i + p_i`. -/
def Ys (i : Fin (N + 1)) : Ω → Vec m := fun ω =>
  Matrix.toEuclideanLin (Pm T N G β₁ β₂ i) (Xs P 𝓕 T N G β₁ β₂ ξ₀ s W i ω)
    + pp P 𝓕 T N G β₁ β₂ s i ω

/-- The martingale `M_k = ∑_{j < k} ΔM_j`. -/
def Ms : Fin (N + 1) → Ω → Vec m :=
  Fin.induction (fun _ => 0) fun i M ω => M ω + RR P 𝓕 T N G β₁ β₂ s W i ω

/-- The solution `(X, Y, Z, M)` of (2.3) at `λ = 0`. -/
def sol : Tuple Ω n m d N :=
  ⟨Xs P 𝓕 T N G β₁ β₂ ξ₀ s W, Ys P 𝓕 T N G β₁ β₂ ξ₀ s W, Zs P 𝓕 T N G β₁ β₂ s W,
    Ms P 𝓕 T N G β₁ β₂ s W⟩

variable {P 𝓕 T N G β₁ β₂ ξ₀ s W}

lemma rr_castSucc (i : Fin N) : rr T N G β₁ β₂ i.castSucc = fun a =>
    (rr T N G β₁ β₂ i.succ a + stepSize T N * β₂)
      / (1 + stepSize T N * β₁ * rr T N G β₁ β₂ i.succ a * Riccati.κ G a) := by
  simp [rr]

lemma rr_nonneg (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    0 ≤ rr T N G β₁ β₂ i := by
  induction i using Fin.reverseInduction with
  | last => intro a; simp [rr]
  | cast i ih =>
    intro a
    rw [rr_castSucc]
    have hτ := stepSize_nonneg hT N
    have h1 : 0 ≤ rr T N G β₁ β₂ i.succ a := ih a
    have h2 := Riccati.κ_nonneg G a
    positivity

lemma Pm_castSucc (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) :
    (1 + (stepSize T N * β₁) • (Pm T N G β₁ β₂ i.succ * G.transpose)) * Pm T N G β₁ β₂ i.castSucc
      = Pm T N G β₁ β₂ i.succ + (stepSize T N * β₂) • G := by
  simp only [Pm]
  rw [rr_castSucc]
  exact Riccati.one_add_smul_mul_D_step G
    (mul_nonneg (stepSize_nonneg hT N) hβ₁) (rr_nonneg hT hβ₁ hβ₂ _) _

lemma Ainv_spec (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) :
    (1 + (stepSize T N * β₁) • (Pm T N G β₁ β₂ i.succ * G.transpose)) * Ainv T N G β₁ β₂ i
      = 1 :=
  Riccati.one_add_smul_mul_D_inv G (mul_nonneg (stepSize_nonneg hT N) hβ₁)
    (rr_nonneg hT hβ₁ hβ₂ _)

lemma Binv_spec (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) :
    (1 + β₁ • (Pm T N G β₁ β₂ i.succ * G.transpose)) * Binv T N G β₁ β₂ i = 1 :=
  Riccati.one_add_smul_mul_D_inv G hβ₁ (rr_nonneg hT hβ₁ hβ₂ _)

lemma pp_last : pp P 𝓕 T N G β₁ β₂ s (Fin.last N) = s.η := by simp [pp]

lemma pp_castSucc (i : Fin N) : pp P 𝓕 T N G β₁ β₂ s i.castSucc = fun ω =>
    Matrix.toEuclideanLin (Ainv T N G β₁ β₂ i)
      (P[pp P 𝓕 T N G β₁ β₂ s i.succ | 𝓕 (gridTime T N i)] ω
        + stepSize T N • (Matrix.toEuclideanLin (Pm T N G β₁ β₂ i.succ) (s.φ i ω) + s.γ i ω)) := by
  simp [pp]

lemma Xs_zero : Xs P 𝓕 T N G β₁ β₂ ξ₀ s W 0 = ξ₀ := by simp [Xs]

lemma Xs_succ (i : Fin N) : Xs P 𝓕 T N G β₁ β₂ ξ₀ s W i.succ = fun ω =>
    Xs P 𝓕 T N G β₁ β₂ ξ₀ s W i.castSucc ω
    + stepSize T N • (β₁ • -Matrix.toEuclideanLin G.transpose
        (Ys P 𝓕 T N G β₁ β₂ ξ₀ s W i.castSucc ω) + s.φ i ω)
    + Mat.mulVec (β₁ • -Mat.leftMul G.transpose (Zs P 𝓕 T N G β₁ β₂ s W i ω) + s.ψ i ω)
      (increment W i ω) := by
  simp [Xs, Ys]

lemma Ms_zero : Ms P 𝓕 T N G β₁ β₂ s W 0 = fun _ => 0 := by simp [Ms]

lemma Ms_succ (i : Fin N) : Ms P 𝓕 T N G β₁ β₂ s W i.succ = fun ω =>
    Ms P 𝓕 T N G β₁ β₂ s W i.castSucc ω + RR P 𝓕 T N G β₁ β₂ s W i ω := by
  simp [Ms]

end LinearScheme

section L2Helpers

variable {m' : MeasurableSpace Ω} {k l : ℕ}

lemma MemL2At.toEuclideanLin {X : Ω → Vec l} (h : MemL2At P m' X)
    (A : Matrix (Fin k) (Fin l) ℝ) : MemL2At P m' fun ω => Matrix.toEuclideanLin A (X ω) := by
  simpa using h.clm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))

lemma MemL2At.leftMul {q : ℕ} {Z : Ω → Mat l q} (h : MemL2At P m' Z)
    (A : Matrix (Fin k) (Fin l) ℝ) : MemL2At P m' fun ω => Mat.leftMul A (Z ω) :=
  h.clm (Mat.leftMulL A)

lemma MemL2At.mono' {m'' : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E] {X : Ω → E}
    (h : MemL2At P m' X) (hle : m' ≤ m'') : MemL2At P m'' X :=
  ⟨h.1.mono hle, h.2⟩

lemma memL2At_condExp {X : Ω → Vec k} (h : MemLp X 2 P) : MemL2At P m' (P[X | m']) :=
  ⟨stronglyMeasurable_condExp, h.condExp one_le_two⟩

end L2Helpers

lemma gridTime_last {T : ℝ} {N : ℕ} (hN : 1 ≤ N) : gridTime T N (Fin.last N : ℕ) = T := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [gridTime, stepSize, Fin.val_last]
  field_simp

namespace LinearScheme

variable {𝓕 : Filtration ℝ m0} {T : ℝ} {n m d N : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
  {β₁ β₂ : ℝ} {ξ₀ : Ω → Vec n} {s : Sources Ω n m d N} {W : Fin (N + 1) → Ω → Vec d}

lemma Pm_last : Pm T N G β₁ β₂ (Fin.last N) = G := by
  simp only [Pm, rr, Fin.reverseInduction_last]
  rw [show (fun _ : Fin m => (1 : ℝ)) = 1 from rfl, Riccati.D_one, Matrix.one_mul]

lemma stepSize_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) : 0 < stepSize T N :=
  div_pos hT (by exact_mod_cast (show 0 < N by omega))

variable [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
lemma pp_memL2 (hN : 1 ≤ N) (hs : s.Admissible P 𝓕 T N) (i : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N i)) (pp P 𝓕 T N G β₁ β₂ s i) := by
  induction i using Fin.reverseInduction with
  | last => rw [pp_last, gridTime_last hN]; exact hs.η
  | cast i ih =>
    rw [pp_castSucc, Fin.val_castSucc]
    exact ((memL2At_condExp ih.2).add
      ((((hs.φ i).toEuclideanLin _).add (hs.γ i)).const_smul _)).toEuclideanLin _

section Step

variable (hT : 0 < T) (hN : 1 ≤ N) (hW : IsDrivingMartingale P 𝓕 T N W)
  (hs : s.Admissible P 𝓕 T N)
include hT hN hW hs

omit [IsFiniteMeasure P] hT hW in
lemma pp_succ_memLp (i : Fin N) : MemLp (pp P 𝓕 T N G β₁ β₂ s i.succ) 2 P :=
  (pp_memL2 hN hs i.succ).2

lemma qq_memL2 (i : Fin N) :
    MemL2At P (𝓕 (gridTime T N i)) (qq P 𝓕 T N G β₁ β₂ s W i) :=
  ⟨stronglyMeasurable_zPart _ _ _,
    memLp_zPart (𝓕.le _) (pp_succ_memLp hN hs i) (hW.memLp_increment i)
      (hW.condExp_increment i) (stepSize_pos hT hN) (hW.condCov i)⟩

lemma RR_memL2 (i : Fin N) :
    MemL2At P (𝓕 (gridTime T N (i + 1))) (RR P 𝓕 T N G β₁ β₂ s W i) := by
  refine ⟨stronglyMeasurable_orthPart (filtration_gridTime_mono hT.le (Nat.le_succ i)) ?_
    (hW.stronglyMeasurable_increment hT.le i) _,
    memLp_orthPart (𝓕.le _) (pp_succ_memLp hN hs i) (hW.memLp_increment i)
      (hW.condExp_increment i) (stepSize_pos hT hN) (hW.condCov i)⟩
  have h := (pp_memL2 (G := G) (β₁ := β₁) (β₂ := β₂) hN hs i.succ).1
  rwa [Fin.val_succ] at h

lemma condExp_RR (i : Fin N) :
    P[RR P 𝓕 T N G β₁ β₂ s W i | 𝓕 (gridTime T N i)] =ᵐ[P] 0 :=
  condExp_orthPart (𝓕.le _) (pp_succ_memLp hN hs i) (hW.memLp_increment i)
    (hW.condExp_increment i) (stepSize_pos hT hN) (hW.condCov i)

lemma condExp_outer_RR (i : Fin N) :
    P[fun ω => Mat.outer (RR P 𝓕 T N G β₁ β₂ s W i ω) (increment W i ω) |
      𝓕 (gridTime T N i)] =ᵐ[P] 0 :=
  condExp_outer_orthPart (𝓕.le _) (pp_succ_memLp hN hs i) (hW.memLp_increment i)
    (hW.condExp_increment i) (stepSize_pos hT hN) (hW.condCov i)

lemma Zs_memL2 (i : Fin N) :
    MemL2At P (𝓕 (gridTime T N i)) (Zs P 𝓕 T N G β₁ β₂ s W i) :=
  (((hs.ψ i).leftMul _).add (qq_memL2 hT hN hW hs i)).leftMul _

omit hN hs in
lemma mulVec_increment_memL2 {k : ℕ} (i : Fin N) {H : Ω → Mat k d}
    (hH : MemL2At P (𝓕 (gridTime T N i)) H) :
    MemL2At P (𝓕 (gridTime T N (i + 1))) fun ω => Mat.mulVec (H ω) (increment W i ω) :=
  ⟨continuous_mulVec.comp_stronglyMeasurable
      ((hH.1.mono (filtration_gridTime_mono hT.le (Nat.le_succ i))).prodMk
        (hW.stronglyMeasurable_increment hT.le i)),
    memLp_mulVec_increment hT.le hW i hH.1 hH.2⟩

lemma Xs_memL2 (hξ : MemL2At P (𝓕 0) ξ₀) (i : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N i)) (Xs P 𝓕 T N G β₁ β₂ ξ₀ s W i) := by
  induction i using Fin.induction with
  | zero => rw [Xs_zero]; simpa [gridTime] using hξ
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    have hY : MemL2At P (𝓕 (gridTime T N i)) (Ys P 𝓕 T N G β₁ β₂ ξ₀ s W i.castSucc) := by
      have h := pp_memL2 (G := G) (β₁ := β₁) (β₂ := β₂) hN hs i.castSucc
      rw [Fin.val_castSucc] at h
      exact (ih.toEuclideanLin _).add h
    have hle := filtration_gridTime_mono (𝓕 := 𝓕) (N := N) hT.le (Nat.le_succ i)
    rw [Xs_succ, Fin.val_succ]
    exact ((ih.mono' hle).add
      ((((hY.toEuclideanLin _).neg.const_smul β₁).add (hs.φ i)).const_smul _ |>.mono' hle)).add
      (mulVec_increment_memL2 hT hW i
        ((((Zs_memL2 hT hN hW hs i).leftMul _).neg.const_smul β₁).add (hs.ψ i)))

lemma Ys_memL2 (hξ : MemL2At P (𝓕 0) ξ₀) (i : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N i)) (Ys P 𝓕 T N G β₁ β₂ ξ₀ s W i) :=
  ((Xs_memL2 hT hN hW hs hξ i).toEuclideanLin _).add (pp_memL2 hN hs i)

lemma Ms_memL2 (i : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N i)) (Ms P 𝓕 T N G β₁ β₂ s W i) := by
  induction i using Fin.induction with
  | zero => rw [Ms_zero]; exact ⟨stronglyMeasurable_const, MemLp.zero'⟩
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    rw [Ms_succ, Fin.val_succ]
    exact (ih.mono' (filtration_gridTime_mono hT.le (Nat.le_succ i))).add (RR_memL2 hT hN hW hs i)

lemma Ms_martingale : IsGridMartingale P 𝓕 T N (Ms P 𝓕 T N G β₁ β₂ s W) := by
  refine ⟨fun i => (Ms_memL2 hT hN hW hs i).1,
    fun i => (Ms_memL2 hT hN hW hs i).2.integrable one_le_two, fun i => ?_⟩
  have hM := Ms_memL2 (G := G) (β₁ := β₁) (β₂ := β₂) hT hN hW hs i.castSucc
  rw [Fin.val_castSucc] at hM
  have hR := RR_memL2 (G := G) (β₁ := β₁) (β₂ := β₂) hT hN hW hs i
  rw [Ms_succ]
  have hMi := hM.2.integrable one_le_two
  have h1 : P[Ms P 𝓕 T N G β₁ β₂ s W i.castSucc | 𝓕 (gridTime T N i)]
      = Ms P 𝓕 T N G β₁ β₂ s W i.castSucc :=
    condExp_of_stronglyMeasurable (𝓕.le _) hM.1 hMi
  filter_upwards [condExp_add hMi (hR.2.integrable one_le_two) (𝓕 (gridTime T N i)),
    condExp_RR hT hN hW hs i] with ω e1 e2
  change P[Ms P 𝓕 T N G β₁ β₂ s W i.castSucc + RR P 𝓕 T N G β₁ β₂ s W i | _] ω = _
  rw [e1, Pi.add_apply, h1, e2, Pi.zero_apply, add_zero]

lemma Ms_orthogonal : StronglyOrthogonal P 𝓕 T N (Ms P 𝓕 T N G β₁ β₂ s W) W := by
  have hML := Ms_memL2 (G := G) (β₁ := β₁) (β₂ := β₂) hT hN hW hs
  refine ⟨fun i => Mat.outerL.continuous₂.comp_stronglyMeasurable
      ((hML i).1.prodMk (hW.adaptedL2 i).1),
    fun i => integrable_outer_of_memLp (hML i).2 (hW.adaptedL2 i).2, fun i => ?_⟩
  set mσ := 𝓕 (gridTime T N i)
  have hm : mσ ≤ m0 := 𝓕.le _
  have hM := hML i.castSucc
  rw [Fin.val_castSucc] at hM
  have hW0 := hW.adaptedL2 i.castSucc
  rw [Fin.val_castSucc] at hW0
  have hR := RR_memL2 (G := G) (β₁ := β₁) (β₂ := β₂) hT hN hW hs i
  have hdW := hW.memLp_increment i
  set M := Ms P 𝓕 T N G β₁ β₂ s W i.castSucc
  set R := RR P 𝓕 T N G β₁ β₂ s W i
  set F1 : Ω → Mat m d := fun ω => Mat.outer (M ω) (W i.castSucc ω)
  set F2 : Ω → Mat m d := fun ω => Mat.outer (M ω) (increment W i ω)
  set F3 : Ω → Mat m d := fun ω => Mat.outer (R ω) (W i.castSucc ω)
  set F4 : Ω → Mat m d := fun ω => Mat.outer (R ω) (increment W i ω)
  have i1 : Integrable F1 P := integrable_outer_of_memLp hM.2 hW0.2
  have i2 : Integrable F2 P := integrable_outer_of_memLp hM.2 hdW
  have i3 : Integrable F3 P := integrable_outer_of_memLp hR.2 hW0.2
  have i4 : Integrable F4 P := integrable_outer_of_memLp hR.2 hdW
  have hdec : (fun ω => Mat.outer (Ms P 𝓕 T N G β₁ β₂ s W i.succ ω) (W i.succ ω))
      = F1 + F2 + F3 + F4 := by
    funext ω; rw [Ms_succ]; ext ⟨a, b⟩; simp [F1, F2, F3, F4, M, R]; ring
  have c1 : P[F1 | mσ] = F1 :=
    condExp_of_stronglyMeasurable hm (Mat.outerL.continuous₂.comp_stronglyMeasurable
      (hM.1.prodMk hW0.1)) i1
  have c2 : P[F2 | mσ] =ᵐ[P] 0 := by
    have h := condExp_bilin_of_stronglyMeasurable_left (m := mσ) Mat.outerL
      (f := M) (g := increment W i) hM.1 (by simpa only [Mat.outerL_apply] using i2)
      (hdW.integrable one_le_two)
    simp only [Mat.outerL_apply] at h
    filter_upwards [h, hW.condExp_increment i] with ω h1 h2
    rw [h1, h2]; ext ⟨a, b⟩; simp
  have c3 : P[F3 | mσ] =ᵐ[P] 0 := by
    have h := condExp_bilin_of_stronglyMeasurable_right (m := mσ) Mat.outerL
      (f := R) (g := W i.castSucc) hW0.1 (by simpa only [Mat.outerL_apply] using i3)
      (hR.2.integrable one_le_two)
    simp only [Mat.outerL_apply] at h
    filter_upwards [h, condExp_RR hT hN hW hs i] with ω h1 h2
    rw [h1, h2]; ext ⟨a, b⟩; simp
  have c4 : P[F4 | mσ] =ᵐ[P] 0 := condExp_outer_RR hT hN hW hs i
  rw [hdec]
  filter_upwards [condExp_add ((i1.add i2).add i3) i4 mσ, condExp_add (i1.add i2) i3 mσ,
    condExp_add i1 i2 mσ, c2, c3, c4] with ω e1 e2 e3 h2 h3 h4
  simp only [Pi.add_apply] at e1 e2 e3 ⊢
  rw [e1, e2, e3, c1, h2, h3, h4]
  simp [F1, M]

lemma sol_inSN (hξ : MemL2At P (𝓕 0) ξ₀) :
    InSN P 𝓕 T N W (sol P 𝓕 T N G β₁ β₂ ξ₀ s W) :=
  ⟨Xs_memL2 hT hN hW hs hξ, Ys_memL2 hT hN hW hs hξ, Zs_memL2 hT hN hW hs,
    Ms_memL2 hT hN hW hs, by simp [sol, Ms_zero]; rfl, Ms_martingale hT hN hW hs,
    Ms_orthogonal hT hN hW hs⟩

end Step

omit [IsFiniteMeasure P] in
lemma sol_solvesLambda (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (gen : Generator Ω n m d) :
    SolvesLambda P T N G β₁ β₂ 0 ξ₀ gen s W (sol P 𝓕 T N G β₁ β₂ ξ₀ s W) := by
  refine ⟨fun i => ae_of_all _ fun ω => ?_, fun i => ae_of_all _ fun ω => ?_, ?_, ?_⟩
  · simp only [sol, sub_zero, one_smul, zero_smul, add_zero]
    rw [increment_apply (Xs P 𝓕 T N G β₁ β₂ ξ₀ s W), congrFun (Xs_succ i) ω, add_assoc,
      add_sub_cancel_left]
  · simp only [sol, sub_zero, one_smul, zero_smul, add_zero]
    rw [increment_apply (Ys P 𝓕 T N G β₁ β₂ ξ₀ s W), increment_apply (Ms P 𝓕 T N G β₁ β₂ s W)]
    have hX := congrFun (Xs_succ (P := P) (𝓕 := 𝓕) (T := T) (G := G) (β₁ := β₁) (β₂ := β₂)
      (ξ₀ := ξ₀) (s := s) (W := W) i) ω
    have hdec := eq_condExp_add_zPart_add_orthPart (P := P) (m := 𝓕 (gridTime T N i))
      (stepSize T N) (pp P 𝓕 T N G β₁ β₂ s i.succ) (increment W i) ω
    have e1 : Ys P 𝓕 T N G β₁ β₂ ξ₀ s W i.succ ω
        = Matrix.toEuclideanLin (Pm T N G β₁ β₂ i.succ) (Xs P 𝓕 T N G β₁ β₂ ξ₀ s W i.succ ω)
          + pp P 𝓕 T N G β₁ β₂ s i.succ ω := rfl
    have hY : Ys P 𝓕 T N G β₁ β₂ ξ₀ s W i.castSucc ω
        = Matrix.toEuclideanLin (Pm T N G β₁ β₂ i.castSucc)
            (Xs P 𝓕 T N G β₁ β₂ ξ₀ s W i.castSucc ω)
          + Matrix.toEuclideanLin (Ainv T N G β₁ β₂ i)
            (P[pp P 𝓕 T N G β₁ β₂ s i.succ | 𝓕 (gridTime T N i)] ω + stepSize T N •
              (Matrix.toEuclideanLin (Pm T N G β₁ β₂ i.succ) (s.φ i ω) + s.γ i ω)) := by
      simp only [Ys, pp_castSucc]
    have key := backward_step_identity G (Pm T N G β₁ β₂ i.succ) (Pm T N G β₁ β₂ i.castSucc)
      (Ainv T N G β₁ β₂ i) (Binv T N G β₁ β₂ i) (stepSize T N) β₁ β₂
      (Pm_castSucc hT hβ₁ hβ₂ i) (Ainv_spec hT hβ₁ hβ₂ i) (Binv_spec hT hβ₁ hβ₂ i)
      (Xs P 𝓕 T N G β₁ β₂ ξ₀ s W i.castSucc ω) (s.φ i ω)
      (P[pp P 𝓕 T N G β₁ β₂ s i.succ | 𝓕 (gridTime T N i)] ω) (s.γ i ω)
      (RR P 𝓕 T N G β₁ β₂ s W i ω) (s.ψ i ω) (qq P 𝓕 T N G β₁ β₂ s W i ω) (increment W i ω)
      _ (Zs P 𝓕 T N G β₁ β₂ s W i ω) hY rfl
    rw [e1, hX, hdec, Ms_succ]
    simp only [add_sub_cancel_left]
    exact key
  · simp [sol, Xs_zero]
  · refine ae_of_all _ fun ω => ?_
    simp only [sol, sub_zero, one_smul, zero_smul, add_zero]
    change Matrix.toEuclideanLin (Pm T N G β₁ β₂ (Fin.last N)) _ + pp P 𝓕 T N G β₁ β₂ s _ ω = _
    rw [Pm_last, pp_last]

end LinearScheme

end MVFBSDE
