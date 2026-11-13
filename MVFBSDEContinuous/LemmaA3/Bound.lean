/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.LemmaA3.Forward

/-!
# The discrete form of Lemma A.3

For a tuple `û ∈ 𝒮_N` with `X̂_0 = ξ₀` and a solution `u` of (2.1), with adapted coefficients:
`α 𝔼|GδX_N|² + ∑_{i<N} 𝔼[β₂|GδX_i|² + β₁(|G^*δY_i|² + |G^*δZ_i|²)] τ_N` (with `δ = û - u`) is at
most `∑_{i<N} 𝔼[ε₁(|δY_i|² + |δZ_i|²) + ε₂|δX_i|²] τ_N + C auxEstimator(û)
+ C τ_N^{1/2} ∑_{i<N} 𝔼|δΘ_i|² τ_N`, with `C = discConst` a function of `T, L, G, α, β₁, β₂, ε₁,
ε₂` only (`discrete_bound`).

The route: Lemma A.2 (`apriori_est`) compares `u` with the auxiliary processes `ū` of `û`; the
left side for `δ = û - u` is at most twice that for `u - ū` plus multiples of the distances
`û - ū` (`lhs_le`). For `α > 0` the term `ε₂ 𝔼|G(X_N - X̄_N)|²` of Lemma A.2 is absorbed by its
left side; for `α = 0` and `τ_N ≤ 1` it is bounded by the forward estimate (`fwd_est`); for
`α = 0` and `τ_N > 1` the left side is at most a multiple of `τ_N^{1/2} ∑ 𝔼|δΘ_i|² τ_N`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.LemmaA3

open Reliability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

lemma two_mul_ofReal_le {a b c : ℝ} (ha : 0 ≤ a) (h : 2 * a * b ≤ c) :
    2 * ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul
    (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- The absorption of `ε 𝔼|·|²` for `ε ≤ m/2`: from `m a + S ≤ ε a + R` with `a < ∞`,
`a ≤ (2/m) R` and `S ≤ R`. -/
lemma absorb {a S R : ℝ≥0∞} {m e : ℝ} (hm : 0 < m) (he : e ≤ m / 2) (ha : a ≠ ⊤)
    (h : ENNReal.ofReal m * a + S ≤ ENNReal.ofReal e * a + R) :
    a ≤ ENNReal.ofReal (2 / m) * R ∧ S ≤ R := by
  have hm2 : ENNReal.ofReal m = ENNReal.ofReal (m / 2) + ENNReal.ofReal (m / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have h' : ENNReal.ofReal (m / 2) * a + S + ENNReal.ofReal (m / 2) * a
      ≤ R + ENNReal.ofReal (m / 2) * a :=
    calc _ = ENNReal.ofReal m * a + S := by rw [hm2]; ring
      _ ≤ ENNReal.ofReal e * a + R := h
      _ ≤ ENNReal.ofReal (m / 2) * a + R := by gcongr
      _ = _ := add_comm _ _
  have h'' := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)).1 h'
  refine ⟨?_, le_add_self.trans h''⟩
  calc a = ENNReal.ofReal (2 / m) * (ENNReal.ofReal (m / 2) * a) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        field_simp
        simp
    _ ≤ _ := by gcongr; exact le_self_add.trans h''

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d} {gen : Generator Ω n m d} {ξ₀ : Ω → Vec n}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}

/-- **The left side for `δ = û - u` against that for `u - ū`.** -/
theorem lhs_le (hT : 0 < T) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (hN : 1 ≤ N) (hW : IsDrivingMartingale P 𝓕 T N W)
    {û : Tuple Ω n m d N} (u : Tuple Ω n m d N) (hû : InSN P 𝓕 T N W û) :
    ENNReal.ofReal α * meanSq P (fun ω => Matrix.toEuclideanLin G
        (û.X (Fin.last N) ω - u.X (Fin.last N) ω))
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (û.X i.castSucc ω - u.X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (û.Y i.castSucc ω - u.Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (û.Z i ω - u.Z i ω)‖ₑ ^ 2) ∂P)
          * ENNReal.ofReal (stepSize T N)
    ≤ ENNReal.ofReal α * (2 * (ENNReal.ofReal (gg G) * auxEstimator P T N ξ₀ gen W û)
        + 2 * meanSq P (fun ω => Matrix.toEuclideanLin G
          (u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω)))
      + (2 * ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (u.X i.castSucc ω - (û.auxiliary P T N gen W).X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (u.Y i.castSucc ω - (û.auxiliary P T N gen W).Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (u.Z i ω - (û.auxiliary P T N gen W).Z i ω)‖ₑ ^ 2) ∂P)
          * ENNReal.ofReal (stepSize T N)
        + ENNReal.ofReal (2 * (β₁ + β₂) * gg G) * (2 * auxEstimator P T N ξ₀ gen W û)
          * ENNReal.ofReal T) := by
  set v := û.auxiliary P T N gen W with hvdef
  set E := auxEstimator P T N ξ₀ gen W û with hEdef
  set τ := stepSize T N with hτdef
  set K2 := ENNReal.ofReal (2 * (β₁ + β₂) * gg G) with hK2
  obtain ⟨hdX, hdY, -⟩ := aux_bounds (ξ₀ := ξ₀) hT hN had hH.lipschitz hH.integrable.coeff hW hû
  have hv : InSN P 𝓕 T N W v := auxiliary_inSN hT hN had hH.lipschitz hH.integrable.coeff hW hû
  have hcst := hH.monotone.constants
  have hβ₁ := hcst.beta₁_nonneg
  have hβ₂ := hcst.beta₂_nonneg
  have hgg := gg_pos G
  have hk1 : 2 * ENNReal.ofReal β₂ * ENNReal.ofReal (gg G) ≤ K2 :=
    two_mul_ofReal_le hβ₂ (by nlinarith)
  have hk2 : 2 * ENNReal.ofReal β₁ * ENNReal.ofReal (gg G) ≤ K2 :=
    two_mul_ofReal_le hβ₁ (by nlinarith)
  -- linearity
  have lx : ∀ k ω, Matrix.toEuclideanLin G (û.X k ω - u.X k ω)
      = Matrix.toEuclideanLin G (û.X k ω - v.X k ω)
        - Matrix.toEuclideanLin G (u.X k ω - v.X k ω) := fun k ω => by
    rw [← map_sub]; congr 1; abel
  have ly : ∀ k ω, Matrix.toEuclideanLin G.transpose (û.Y k ω - u.Y k ω)
      = Matrix.toEuclideanLin G.transpose (û.Y k ω - v.Y k ω)
        - Matrix.toEuclideanLin G.transpose (u.Y k ω - v.Y k ω) := fun k ω => by
    rw [← map_sub]; congr 1; abel
  have lz : ∀ k ω, ‖Mat.leftMul G.transpose (û.Z k ω - u.Z k ω)‖ₑ
      = ‖Mat.leftMul G.transpose (u.Z k ω - v.Z k ω)‖ₑ := fun k ω => by
    change ‖Mat.leftMulL G.transpose (û.Z k ω - u.Z k ω)‖ₑ
      = ‖Mat.leftMulL G.transpose (u.Z k ω - û.Z k ω)‖ₑ
    rw [← neg_sub, map_neg, enorm_neg]
  -- the last term
  have hlast : meanSq P (fun ω => Matrix.toEuclideanLin G
        (û.X (Fin.last N) ω - u.X (Fin.last N) ω))
      ≤ 2 * (ENNReal.ofReal (gg G) * E) + 2 * meanSq P (fun ω => Matrix.toEuclideanLin G
          (u.X (Fin.last N) ω - v.X (Fin.last N) ω)) := by
    simp only [lx]
    refine (meanSq_sub_le ?_).trans ?_
    · exact ((LinearMap.continuous_of_finiteDimensional _).comp_aestronglyMeasurable
        (((hû.X _).2.1).sub ((hv.X _).2.1)))
    · gcongr
      exact (meanSq_le_of_enorm (enorm_Gx_sq_le G) _).trans (by gcongr; exact hdX _)
  -- the sum
  have hsum : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (û.X i.castSucc ω - u.X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (û.Y i.castSucc ω - u.Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (û.Z i ω - u.Z i ω)‖ₑ ^ 2) ∂P
      ≤ 2 * ∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (u.X i.castSucc ω - v.X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ₑ ^ 2) ∂P
        + K2 * esq P T N gen W û i := by
    intro i
    have hex : AEMeasurable (fun ω => ‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2) P :=
      aem_sq (((hû.X _).2.1).sub ((hv.X _).2.1))
    have hm : AEMeasurable (fun ω => K2 * (‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
        + ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2)) P :=
      (hex.add
        (aem_sq (((hû.Y _).2.1).sub ((hv.Y _).2.1)))).const_mul _
    calc _ ≤ ∫⁻ ω, 2 * (ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (u.X i.castSucc ω - v.X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ₑ ^ 2))
          + K2 * (‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
            + ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [lx, ly, lz]
          have hx := (enorm_sub_sq_le
            (Matrix.toEuclideanLin G (û.X i.castSucc ω - v.X i.castSucc ω))
            (Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω))).trans
            (add_le_add_left (mul_le_mul_right (enorm_Gx_sq_le G _) 2) _)
          have hy := (enorm_sub_sq_le
            (Matrix.toEuclideanLin G.transpose (û.Y i.castSucc ω - v.Y i.castSucc ω))
            (Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω))).trans
            (add_le_add_left (mul_le_mul_right (enorm_Gty_sq_le G _) 2) _)
          set A := ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ₑ ^ 2
          set B := ‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ₑ ^ 2
          set Cz := ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ₑ ^ 2
          set ex := ‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
          set ey := ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2
          calc _ ≤ ENNReal.ofReal β₂ * (2 * (ENNReal.ofReal (gg G) * ex) + 2 * A)
                + ENNReal.ofReal β₁ * ((2 * (ENNReal.ofReal (gg G) * ey) + 2 * B) + 2 * Cz) := by
                gcongr
                exact le_mul_of_one_le_left' (by norm_num)
            _ = 2 * (ENNReal.ofReal β₂ * A + ENNReal.ofReal β₁ * (B + Cz))
                + (2 * ENNReal.ofReal β₂ * ENNReal.ofReal (gg G)) * ex
                + (2 * ENNReal.ofReal β₁ * ENNReal.ofReal (gg G)) * ey := by ring
            _ ≤ 2 * (ENNReal.ofReal β₂ * A + ENNReal.ofReal β₁ * (B + Cz))
                + K2 * ex + K2 * ey := by gcongr
            _ = _ := by ring
      _ = _ := by
          rw [lintegral_add_right' _ hm, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' hex]
          rfl
  have hesq : ∀ i, esq P T N gen W û i ≤ 2 * E := fun i => by
    rw [two_mul]; exact add_le_add (hdX _) (hdY _)
  refine add_le_add (mul_le_mul_right hlast _) ?_
  calc _ ≤ ∑ i : Fin N, (2 * ∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (u.X i.castSucc ω - v.X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ₑ ^ 2) ∂P
        + K2 * (2 * E)) * ENNReal.ofReal τ := by
        gcongr with i
        exact (hsum i).trans (by gcongr; exact hesq i)
    _ = _ := by
        rw [sum_add2_mul, sum_const_mul_stepSize hN, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring


/-- `4α / min{1, α} + 2`, the factor by which the absorption multiplies the right side. -/
def muA (α : ℝ) : ℝ := 4 * α / min 1 α + 2

/-- The weight `η` with which Lemma A.2 is applied. -/
def etaA (G : Matrix (Fin m) (Fin n) ℝ) (α ε₁ ε₂ : ℝ) : ℝ :=
  min ε₁ ε₂ / (10 * muA α * gg G)

/-- The weight `ε₂` with which Lemma A.2 is applied. -/
def epsA (T L : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ ε₁ ε₂ : ℝ) : ℝ :=
  if 0 < α then min (min 1 α / 2) (etaA G α ε₁ ε₂)
  else etaA G α ε₁ ε₂ / (gg G * Stab.fwdConst T β₁ G L)

/-- The constant of the discrete form of Lemma A.3. -/
def discConst (T L : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ ε₁ ε₂ : ℝ) : ℝ≥0∞ :=
  let η := etaA G α ε₁ ε₂
  let e := epsA T L G α β₁ ε₁ ε₂
  let K2 := ENNReal.ofReal (2 * (β₁ + β₂) * gg G)
  let cG := 9 + 2 * ENNReal.ofReal (4 * L ^ 2) + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2)
  (ENNReal.ofReal (muA α) * estConst T L G β₁ β₂ η e
      + ENNReal.ofReal α * 2 * ENNReal.ofReal (gg G) + K2 * 2 * ENNReal.ofReal T)
    + (2 * estConst T L G β₁ β₂ η e + 2 * ENNReal.ofReal η * (4 * ENNReal.ofReal T + cG)
      + K2 * 2 * ENNReal.ofReal T)
    + ENNReal.ofReal (muA α) * ENNReal.ofReal (aprioriConstant G β₁ β₂ L)
      * (2 * ENNReal.ofReal (Real.sqrt T))
    + ENNReal.ofReal ((β₁ + β₂) * gg G)

lemma discConst_ne_top (T L : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ ε₁ ε₂ : ℝ) :
    discConst T L G α β₁ β₂ ε₁ ε₂ ≠ ⊤ := by
  have := estConst_ne_top T L G β₁ β₂ (etaA G α ε₁ ε₂) (epsA T L G α β₁ ε₁ ε₂)
  unfold discConst
  simp [ENNReal.mul_eq_top, ENNReal.add_eq_top, this]


lemma muA_nonneg {α : ℝ} (hα : 0 ≤ α) : 2 ≤ muA α := by
  unfold muA
  have : 0 ≤ 4 * α / min 1 α := div_nonneg (by linarith) (le_min zero_le_one hα)
  linarith

lemma muA_zero : muA 0 = 2 := by simp [muA]

lemma etaA_pos {α ε₁ ε₂ : ℝ} (hα : 0 ≤ α) (h₁ : 0 < ε₁) (h₂ : 0 < ε₂)
    (G : Matrix (Fin m) (Fin n) ℝ) : 0 < etaA G α ε₁ ε₂ := by
  unfold etaA
  have := muA_nonneg hα
  have := gg_pos G
  exact div_pos (lt_min h₁ h₂) (by positivity)

lemma one_le_fwdConst {T : ℝ} (hT : 0 < T) (β₁ L : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    1 ≤ Stab.fwdConst T β₁ G L := by
  unfold Stab.fwdConst
  have hK := Stab.fwdK₀_nonneg β₁ G L
  have h1 : 1 ≤ Real.exp ((1 + 3 * Stab.fwdK₀ β₁ G L) * T) := Real.one_le_exp (by positivity)
  nlinarith

end MVFBSDE.LemmaA3
