/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.AppendixA
import MVFBSDEContinuous.Acceptance.PrintedRefutations

/-!
# Lemma A.2 as printed, refuted on the Wiener space

Lemma A.2 bounds the difference of two solutions of (2.3) with a constant `C` chosen from
`G, β₁, β₂, L` alone, before the space, the generators, the grid and the parameters
`ε₁, ε₂, ε₃`. With one generator, zero sources and one initial value, every difference term of
the right side vanishes; for `β₁ = β₂ = 1/2`, `ε₂ = ε₃ = 1/4`, a small `ε₁` and `C τ_N ≤ 1/4`
the estimate reads `𝔼|δX_N|² + Q/2 ≤ 𝔼|δX_N|²/2 + Q/2` with
`Q = ∑_i 𝔼(|δX_i|² + |δY_i|²) τ_N`, which forces `δX_N = 0`.

On the completed Wiener space, for the generator `futureCoupling S`, which satisfies (H.1) and
is not adapted (`printed_refutations_setting`), the scheme (2.1) driven by the sign walk on every
prime grid `π_p`, `p ≥ 64`, has two solutions with the initial value `0` whose values at `t_p`
differ: the zero tuple and `designTuple p`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type}

/-- The identity matrix acts as the identity on `ℝ^k`. -/
lemma toEuclideanLin_one_apply {k : ℕ} (v : Vec k) :
    Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) v = v := by
  simp

/-- The components of the zero tuple vanish. -/
@[simp] lemma tuple_zero_X {n m d N : ℕ} (i : Fin (N + 1)) (ω : Ω) :
    (0 : Tuple Ω n m d N).X i ω = 0 := rfl

@[simp] lemma tuple_zero_Y {n m d N : ℕ} (i : Fin (N + 1)) (ω : Ω) :
    (0 : Tuple Ω n m d N).Y i ω = 0 := rfl

@[simp] lemma tuple_zero_Z {n m d N : ℕ} (i : Fin N) (ω : Ω) :
    (0 : Tuple Ω n m d N).Z i ω = 0 := rfl

/-- `A 0 = 0` for the left product of matrices. -/
lemma leftMul_zero' {k l q : ℕ} (A : Matrix (Fin q) (Fin k) ℝ) :
    Mat.leftMul A (0 : Mat k l) = 0 := by
  ext ⟨i, j⟩
  simp [Mat.leftMul, Matrix.mul_apply]

/-- The mean square of a constant under a probability measure is its squared norm. -/
lemma meanSq_const' [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Type}
    [NormedAddCommGroup E] (a : E) :
    (meanSq P fun _ : Ω => a) = ‖a‖ₑ ^ 2 := by
  simp [meanSq]

/-- `|a e₁|² = a²` in `ℝ¹`. -/
lemma enorm_smul_single (a : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]

/-- Lemma A.2 as printed fails on the completed Wiener space with its augmented filtration. For
the generator `futureCoupling S`, which satisfies (H.1) with `G = I_1`, `α = 1`,
`β₁ = β₂ = 1/2`, `L = 2`, take both generators equal, zero sources, the initial value `0`, the
sign walk on a prime grid `π_p` with `p ≥ 64` and `C τ_p ≤ 1/4`, and the two solutions
`designTuple p` and `0` of (2.1) at `λ₀ = 1`: with `ε₂ = ε₃ = 1/4` and `ε₁` small the estimate
would force `X_p = 0` for `designTuple p`. -/
theorem lemma_stab_a_priori_exp_uniform_admissible :
    ¬ PaperSpec.lemma_stab_a_priori_exp_uniform := by
  intro h
  obtain ⟨C, hC, hall⟩ := h 1 1 1 (1 / 2) (1 / 2) 2
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureCoupling_assumptionH1
  obtain ⟨p, hp₀, hp⟩ := Nat.exists_infinite_primes (⌈4 * C⌉₊ + 64)
  have h64 : 64 ≤ p := by omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  set xN := designX p p
  set y0 := designY p 0
  have hxN : 0 < xN := designX_last_pos h64
  set ε₁ : ℝ := xN ^ 2 / (4 * (y0 ^ 2 + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have key := hall Ω _ P S.filtration 1 one_pos 1 S.futureCoupling S.futureCoupling 0 0 1 H
    H.measurable H.integrable.coeff p hp1 1 ⟨zero_le_one, le_rfl⟩ 0 0
    (Sources.zero_admissible _ _ _ _) (Sources.zero_admissible _ _ _ _) memL2At_zero
    memL2At_zero (S.signWalk p) (S.isDrivingMartingale_signWalk hp1) (designTuple p) 0
    (designTuple_inSN P _ p _)
    (solvesLambda_one_of_solvesScheme 1 _ _ (S.designTuple_solves_futureCoupling hp h64))
    (zero_inSN _ _ _ _ _)
    (solvesLambda_one_of_solvesScheme 1 _ _ (zero_solvesScheme_coupling P p _))
    ε₁ (1 / 4) (1 / 4) hε₁ (by norm_num) (by norm_num)
  set τ := stepSize 1 p
  have hτ : 0 < τ := div_pos one_pos (by exact_mod_cast hp.pos)
  have hCτ : C * τ ≤ 1 / 4 := by
    have hpC : 4 * C ≤ p := by
      have := Nat.le_ceil (4 * C)
      have : ((⌈4 * C⌉₊ + 64 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp₀
      push_cast at this
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    simp only [τ, stepSize]
    rw [mul_one_div, div_le_iff₀ hp0]
    linarith
  unfold StabAprioriEstimate at key
  simp only [designTuple, Tuple.Θ, toEuclideanLin_one_apply, Matrix.transpose_one] at key
  simp only [tuple_zero_X, tuple_zero_Y, tuple_zero_Z, sub_zero, sub_self, smul_zero,
    add_zero, leftMul_zero', enorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, meanSq_const', enorm_smul_single,
    lintegral_const, measure_univ, mul_one] at key
  set Lr : ℝ := min 1 1 * designX p ↑(Fin.last p) ^ 2
    + ∑ x : Fin p, (1 / 2 * designX p ↑x.castSucc ^ 2 + 1 / 2 * designY p ↑x.castSucc ^ 2)
      * stepSize 1 p
  set Rr : ℝ := ε₁ * designY p ↑(0 : Fin (p + 1)) ^ 2 + 1 / 4 * designX p ↑(Fin.last p) ^ 2
    + ∑ x : Fin p, (1 / 4 * designX p ↑x.castSucc ^ 2 + 1 / 4 * designY p ↑x.castSucc ^ 2)
      * stepSize 1 p
    + C * ∑ x : Fin p, (designX p ↑x.castSucc ^ 2 + designY p ↑x.castSucc ^ 2)
      * stepSize 1 p ^ 2
  replace key : ENNReal.ofReal Lr ≤ ENNReal.ofReal Rr := by
    convert key using 1 <;>
    simp (disch := first | positivity | (intro i _; positivity)) only [Lr, Rr,
      ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_sum_of_nonneg]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  set Q : ℝ := ∑ x : Fin p, (designX p ↑x.castSucc ^ 2 + designY p ↑x.castSucc ^ 2)
    * stepSize 1 p
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => by positivity
  have h1 : ∑ x : Fin p, (1 / 2 * designX p ↑x.castSucc ^ 2 + 1 / 2 * designY p ↑x.castSucc ^ 2)
      * stepSize 1 p = 1 / 2 * Q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ x : Fin p, (1 / 4 * designX p ↑x.castSucc ^ 2 + 1 / 4 * designY p ↑x.castSucc ^ 2)
      * stepSize 1 p = 1 / 4 * Q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ x : Fin p, (designX p ↑x.castSucc ^ 2 + designY p ↑x.castSucc ^ 2)
      * stepSize 1 p ^ 2 = τ * Q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hlast : designX p ↑(Fin.last p) = xN := by simp [xN]
  have hy0 : designY p ↑(0 : Fin (p + 1)) = y0 := by simp [y0]
  simp only [Lr, Rr, h1, h2, h3, hlast, hy0, min_self, one_mul] at key
  have hε : ε₁ * y0 ^ 2 ≤ xN ^ 2 / 4 := by
    simp only [ε₁]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg y0, sq_nonneg xN, mul_nonneg (sq_nonneg xN) (sq_nonneg y0)]
  have hCQ : C * (τ * Q) ≤ 1 / 4 * Q := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCτ hQ
  nlinarith [sq_pos_of_pos hxN]

end MVFBSDE.Acceptance
