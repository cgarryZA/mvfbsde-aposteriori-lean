/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.LemmaA3.Core

/-!
# Lemma A.2 for a tuple and a solution of the scheme, against the estimator

`apriori_est` bounds the right side of `apriori_aux` by the `ε`-term in `δX_N`, multiples of
`τ_N 𝔼|δY_0|²` and `∑_i dsq_i τ_N`, a multiple of the four terms `auxEstimator` of the estimator
(3.1), and `τ_N^{1/2} ∑_i dsq_i τ_N`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.LemmaA3

open Reliability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

lemma sum_add3_mul (A B C : Fin N → ℝ≥0∞) (t : ℝ≥0∞) :
    ∑ i, (A i + B i + C i) * t = ∑ i, A i * t + ∑ i, B i * t + ∑ i, C i * t := by
  simp only [add_mul, Finset.sum_add_distrib]

lemma sum_add2_mul (A B : Fin N → ℝ≥0∞) (t : ℝ≥0∞) :
    ∑ i, (A i + B i) * t = ∑ i, A i * t + ∑ i, B i * t := by
  simp only [add_mul, Finset.sum_add_distrib]

lemma natCast_mul_stepSize {T : ℝ} (hN : 1 ≤ N) :
    (N : ℝ≥0∞) * ENNReal.ofReal (stepSize T N) = ENNReal.ofReal T := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [stepSize]
  field_simp

/-- `∑_{i<N} c τ_N = c T`. -/
lemma sum_const_mul_stepSize {T : ℝ} (hN : 1 ≤ N) (c : ℝ≥0∞) :
    ∑ _i : Fin N, c * ENNReal.ofReal (stepSize T N) = c * ENNReal.ofReal T := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← natCast_mul_stepSize
    (T := T) hN]
  ring

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d} {gen : Generator Ω n m d} {ξ₀ : Ω → Vec n}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}

/-- The constant of the estimator term in `apriori_est`. -/
def estConst (T L : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ η ε : ℝ) : ℝ≥0∞ :=
  4 * ENNReal.ofReal (η * gg G) * ENNReal.ofReal T
    + ENNReal.ofReal (1 / (4 * ε) + T * (1 + gN G ^ 2))
      * (9 + 2 * ENNReal.ofReal (4 * L ^ 2) + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2))
    + 4 * ENNReal.ofReal (aprioriConstant G β₁ β₂ L) * ENNReal.ofReal T * ENNReal.ofReal T

lemma estConst_ne_top (T L : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ η ε : ℝ) :
    estConst T L G β₁ β₂ η ε ≠ ⊤ := by
  unfold estConst
  simp [ENNReal.mul_eq_top, ENNReal.add_eq_top]

/-- **Lemma A.2 between a solution of (2.1) and the auxiliary processes, against the
estimator.** -/
theorem apriori_est (hT : 0 < T) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (hN : 1 ≤ N) (hW : IsDrivingMartingale P 𝓕 T N W)
    {û u : Tuple Ω n m d N} (hû : InSN P 𝓕 T N W û) (hu : IsSolution P 𝓕 T N ξ₀ gen W u)
    (hξ : meanSq P (fun ω => ξ₀ ω - û.X 0 ω) = 0) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hεη : ε ≤ η) :
    ENNReal.ofReal (min 1 α) * meanSq P (fun ω => Matrix.toEuclideanLin G
        (u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω))
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (u.X i.castSucc ω - (û.auxiliary P T N gen W).X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (u.Y i.castSucc ω - (û.auxiliary P T N gen W).Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (u.Z i ω - (û.auxiliary P T N gen W).Z i ω)‖ₑ ^ 2) ∂P)
          * ENNReal.ofReal (stepSize T N)
    ≤ ENNReal.ofReal ε * meanSq P (fun ω => Matrix.toEuclideanLin G
        (u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω))
      + ENNReal.ofReal (η * gg G) * (ENNReal.ofReal (stepSize T N)
          * meanSq P (fun ω => û.Y 0 ω - u.Y 0 ω))
      + 2 * ENNReal.ofReal (η * gg G) * ∑ i : Fin N, dsq P û u i * ENNReal.ofReal (stepSize T N)
      + estConst T L G β₁ β₂ η ε * auxEstimator P T N ξ₀ gen W û
      + ENNReal.ofReal (aprioriConstant G β₁ β₂ L) * (2 * ENNReal.ofReal (Real.sqrt T))
        * ENNReal.ofReal (Real.sqrt (stepSize T N))
        * ∑ i : Fin N, dsq P û u i * ENNReal.ofReal (stepSize T N) := by
  refine (apriori_aux hT hH had hN hW hû hu hξ hη hε hεη).trans ?_
  obtain ⟨hdX, hdY, hgap⟩ := aux_bounds (ξ₀ := ξ₀) hT hN had hH.lipschitz hH.integrable.coeff hW hû
  set E := auxEstimator P T N ξ₀ gen W û with hE
  set τ := stepSize T N with hτdef
  have hτ : 0 < τ := div_pos hT (by exact_mod_cast hN)
  have hτT : τ ≤ T := div_le_self hT.le (by exact_mod_cast hN)
  set c := ENNReal.ofReal (η * gg G) with hc
  set cD := ENNReal.ofReal (1 / (4 * ε) + T * (1 + gN G ^ 2)) with hcD
  set CA := ENNReal.ofReal (aprioriConstant G β₁ β₂ L) with hCA
  set cG := 9 + 2 * ENNReal.ofReal (4 * L ^ 2) + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2)
    with hcG
  have hesq : ∀ i, esq P T N gen W û i ≤ 2 * E := fun i => by
    rw [two_mul]; exact add_le_add (hdX _) (hdY _)
  rw [sum_add3_mul, sum_add2_mul]
  have hB : ∑ i, 2 * c * esq P T N gen W û i * ENNReal.ofReal τ ≤ 4 * c * ENNReal.ofReal T * E :=
    calc _ ≤ ∑ _i : Fin N, (2 * c * (2 * E)) * ENNReal.ofReal τ := by
          gcongr with i; exact hesq i
      _ = _ := by rw [sum_const_mul_stepSize hN]; ring
  have hC : cD * meanSq P (dgA P T N gen W û)
      + ∑ i, cD * (meanSq P (dfA P T N gen W û i) + meanSq P (dbA P T N gen W û i)
        + meanSq P (dσA P T N gen W û i)) * ENNReal.ofReal τ ≤ cD * cG * E := by
    calc _ = cD * (meanSq P (dgA P T N gen W û)
          + ∑ i, (meanSq P (dfA P T N gen W û i) * ENNReal.ofReal τ
            + meanSq P (dbA P T N gen W û i) * ENNReal.ofReal τ
            + meanSq P (dσA P T N gen W û i) * ENNReal.ofReal τ)) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ cD * auxGap P T N ξ₀ gen W û := by
          gcongr
          unfold auxGap
          rw [add_assoc]
          exact le_add_self
      _ ≤ cD * (cG * E) := by gcongr
      _ = _ := by ring
  have hττ : ENNReal.ofReal (τ ^ 2) = ENNReal.ofReal τ * ENNReal.ofReal τ := by
    rw [sq, ENNReal.ofReal_mul hτ.le]
  have hsq : ENNReal.ofReal τ ≤ ENNReal.ofReal (Real.sqrt T) * ENNReal.ofReal (Real.sqrt τ) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
      _ ≤ Real.sqrt T * Real.sqrt τ := by gcongr
  have hA' : ∑ i, 2 * dsq P û u i * ENNReal.ofReal (τ ^ 2)
      ≤ 2 * ENNReal.ofReal (Real.sqrt T) * ENNReal.ofReal (Real.sqrt τ)
        * ∑ i, dsq P û u i * ENNReal.ofReal τ := by
    calc _ = ∑ i, 2 * ENNReal.ofReal τ * (dsq P û u i * ENNReal.ofReal τ) :=
          Finset.sum_congr rfl fun i _ => by rw [hττ]; ring
      _ ≤ ∑ i, 2 * (ENNReal.ofReal (Real.sqrt T) * ENNReal.ofReal (Real.sqrt τ))
          * (dsq P û u i * ENNReal.ofReal τ) := by gcongr
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hB' : ∑ i, 2 * esq P T N gen W û i * ENNReal.ofReal (τ ^ 2)
      ≤ 4 * ENNReal.ofReal T * ENNReal.ofReal T * E := by
    calc _ ≤ ∑ _i : Fin N, (2 * (2 * E) * ENNReal.ofReal τ) * ENNReal.ofReal τ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hττ, ← mul_assoc]
          exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (hesq i) _) _) _
      _ = 2 * (2 * E) * ENNReal.ofReal τ * ENNReal.ofReal T := by
          rw [sum_const_mul_stepSize hN]
      _ ≤ 2 * (2 * E) * ENNReal.ofReal T * ENNReal.ofReal T := by
          gcongr
      _ = _ := by ring
  have hA : ∑ i, 2 * c * dsq P û u i * ENNReal.ofReal τ
      = 2 * c * ∑ i, dsq P û u i * ENNReal.ofReal τ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  calc _ = ENNReal.ofReal ε * meanSq P (fun ω => Matrix.toEuclideanLin G
        (u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω))
      + c * (ENNReal.ofReal τ * meanSq P (fun ω => û.Y 0 ω - u.Y 0 ω))
      + ∑ i, 2 * c * dsq P û u i * ENNReal.ofReal τ
      + ∑ i, 2 * c * esq P T N gen W û i * ENNReal.ofReal τ
      + (cD * meanSq P (dgA P T N gen W û)
        + ∑ i, cD * (meanSq P (dfA P T N gen W û i) + meanSq P (dbA P T N gen W û i)
          + meanSq P (dσA P T N gen W û i)) * ENNReal.ofReal τ)
      + CA * ∑ i, 2 * dsq P û u i * ENNReal.ofReal (τ ^ 2)
      + CA * ∑ i, 2 * esq P T N gen W û i * ENNReal.ofReal (τ ^ 2) := by ring
    _ ≤ ENNReal.ofReal ε * meanSq P (fun ω => Matrix.toEuclideanLin G
        (u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω))
      + c * (ENNReal.ofReal τ * meanSq P (fun ω => û.Y 0 ω - u.Y 0 ω))
      + 2 * c * ∑ i, dsq P û u i * ENNReal.ofReal τ
      + 4 * c * ENNReal.ofReal T * E
      + cD * cG * E
      + CA * (2 * ENNReal.ofReal (Real.sqrt T) * ENNReal.ofReal (Real.sqrt τ)
        * ∑ i, dsq P û u i * ENNReal.ofReal τ)
      + CA * (4 * ENNReal.ofReal T * ENNReal.ofReal T * E) := by
        rw [hA]
        gcongr
    _ = _ := by unfold estConst; ring

end MVFBSDE.LemmaA3
