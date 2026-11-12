/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.Solutions
import MVFBSDE.Efficiency

/-!
# A generator that reads the coin of the current step

On the coin space, in dimensions `n = m = d = 1`, the generator `peekGenerator` has `b = f = g = 0`
and the diffusion coefficient `σ(ω, t, θ, μ) = x · coinSign t ω`, where `x` is the first
component of `θ`. At a grid time `t_i` the coin of index `t_i` is the one that drives the step
`ΔW_i` of the coin walk, and it is not measurable for `coinFiltration t_i`: the coefficient
looks into the future of the filtration. It is measurable and Lipschitz with constant `1`
(Assumption (H.1)(2)), and it is not adapted.

* `peekGenerator` is the generator.
* `peekTuple N` is the constant tuple `X = 1`, `Y = 0`, `Z = 0`, `M = 0`; it lies in `𝒮_N`.
* The zero tuple solves (2.1) for `peekGenerator` with initial value `0`
  (`zero_isSolution_peekGenerator`).
* `estimator_peekTuple_ge` is `ℰ_π(peekTuple N) ≥ N` for `T = 1`, and
  `errorSq_peekTuple_zero_le` is `Err(peekTuple N, 0) ≤ 1`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

/-- The generator with `b = f = g = 0` and `σ(ω, t, θ, μ) = θ_x · coinSign t ω` in dimension
one. -/
def peekGenerator : Generator CoinSpace 1 1 1 where
  b _ _ _ _ := 0
  σ ω t θ _ := (θ (Sum.inl 0) * coinSign t ω) • Mat.identity 1
  f _ _ _ _ := 0
  g _ _ _ := 0

lemma measurable_coinSign_pi (s : ℝ) : Measurable (coinSign s) :=
  (measurable_coinSign s).mono (coinSigma_le s) le_rfl

/-- `peekGenerator` is measurable. -/
lemma peekGenerator_isMeasurable (T : ℝ) :
    peekGenerator.IsMeasurable (m0 := MeasurableSpace.pi) T where
  b _ _ _ _ := measurable_const
  σ t _ _ _ := by
    refine Measurable.smul_const (Measurable.mul ?_ ((measurable_coinSign_pi t).comp
      measurable_fst)) _
    exact ((EuclideanSpace.proj (Sum.inl 0 : Fin 1 ⊕ Fin 1 ⊕ (Fin 1 × Fin 1))
      : Triple 1 1 1 →L[ℝ] ℝ).continuous.measurable.comp measurable_snd)
  f _ _ _ _ := measurable_const
  g _ _ := measurable_const

lemma norm_identity_one : ‖Mat.identity 1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Mat.norm_sq_eq]
  simp [Mat.identity]

/-- `peekGenerator` satisfies (H.1)(2) with `L = 1`. -/
lemma peekGenerator_lipschitz (P : Measure CoinSpace) (T : ℝ) :
    LipschitzH1 P T peekGenerator 1 := by
  have h0 : ∀ {E F : Type} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup F],
      IsLipschitzW2 1 (fun (_ : E) (_ : Measure E) => (0 : F)) := by
    intro E F _ _ _ θ₁ θ₂ μ₁ _ μ₂ _
    simp only [sub_self, norm_zero, one_mul]
    positivity
  refine ⟨zero_le_one, ae_of_all _ fun ω => ⟨fun t _ => ⟨h0, ?_, h0⟩, h0⟩⟩
  intro θ₁ θ₂ μ₁ _ μ₂ _
  change ‖(θ₁ (Sum.inl 0) * coinSign t ω) • Mat.identity 1
    - (θ₂ (Sum.inl 0) * coinSign t ω) • Mat.identity 1‖ ≤ _
  rw [← sub_smul, norm_smul, norm_identity_one, mul_one, ← sub_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_coinSign, mul_one, one_mul]
  have h := PiLp.norm_apply_le (θ₁ - θ₂) (Sum.inl 0)
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at h
  exact h.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- The constant tuple `X = 1`, `Y = 0`, `Z = 0`, `M = 0` on `π_N`. -/
def peekTuple (N : ℕ) : Tuple CoinSpace 1 1 1 N where
  X _ _ := EuclideanSpace.single 0 1
  Y _ _ := 0
  Z _ _ := 0
  M _ _ := 0

lemma peekTuple_inSN (T : ℝ) (N : ℕ) (W : Fin (N + 1) → CoinSpace → Vec 1) :
    InSN coinMeasure coinFiltration T N W (peekTuple N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) coinMeasure coinFiltration T N W
  exact ⟨fun _ => memL2At_const _, h0.Y, h0.Z, h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩

section ZeroTuple

variable {Ω : Type*} {n m d N : ℕ}

@[simp] lemma Tuple.zero_X (i : Fin (N + 1)) (ω : Ω) : (0 : Tuple Ω n m d N).X i ω = 0 := rfl
@[simp] lemma Tuple.zero_Y (i : Fin (N + 1)) (ω : Ω) : (0 : Tuple Ω n m d N).Y i ω = 0 := rfl
@[simp] lemma Tuple.zero_Z (i : Fin N) (ω : Ω) : (0 : Tuple Ω n m d N).Z i ω = 0 := rfl
@[simp] lemma Tuple.zero_M (i : Fin (N + 1)) (ω : Ω) : (0 : Tuple Ω n m d N).M i ω = 0 := rfl
@[simp] lemma Tuple.zero_Θ (i : Fin N) (ω : Ω) : (0 : Tuple Ω n m d N).Θ i ω = 0 := by
  simp [Tuple.Θ]

end ZeroTuple

/-- The zero tuple solves (2.1) for `peekGenerator` with initial value `0`. -/
lemma zero_isSolution_peekGenerator {T : ℝ} (N : ℕ) (W : Fin (N + 1) → CoinSpace → Vec 1) :
    IsSolution coinMeasure coinFiltration T N 0 peekGenerator W 0 := by
  refine ⟨zero_inSN _ _ _ _ _, ⟨fun i => ae_of_all _ fun ω => ?_, fun i => ae_of_all _ fun ω => ?_,
    ae_of_all _ fun ω => rfl, ae_of_all _ fun ω => rfl⟩⟩
  · simp [peekGenerator]
  · simp [peekGenerator]

/-- At `T = 1` the estimator of `peekTuple N` is at least `N`: its forward term at the last
index is `N² τ_N = N`. -/
lemma estimator_peekTuple_ge {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal N ≤ estimator coinMeasure 1 N 0 peekGenerator (coinWalk 1 N) (peekTuple N) := by
  set i₀ : Fin N := ⟨N - 1, by omega⟩
  set e : Vec 1 := EuclideanSpace.single 0 1
  have hτ : 0 ≤ stepSize 1 N := stepSize_nonneg zero_le_one N
  have hIic : Finset.Iic i₀ = Finset.univ := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    rw [Fin.le_iff_val_le_val]; simp only [i₀]; omega
  have hterm : ∀ j : Fin N, ∀ ω,
      stepSize 1 N • peekGenerator.b ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
          (law coinMeasure ((peekTuple N).Θ j))
        + Mat.mulVec (peekGenerator.σ ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
          (law coinMeasure ((peekTuple N).Θ j))) (increment (coinWalk 1 N) j ω)
        = Real.sqrt (stepSize 1 N) • e := by
    intro j ω
    rw [increment_coinWalk]
    ext k; fin_cases k
    have h1 := coinSign_sq (gridTime 1 N j) ω
    simp [peekGenerator, Tuple.Θ, peekTuple, Triple.mk, Mat.identity, e]
    linear_combination (Real.sqrt (stepSize 1 N)) * h1
  have hfun : (fun ω => (peekTuple N).X i₀.succ ω - (peekTuple N).X 0 ω
      - ∑ j ∈ Finset.Iic i₀,
          (stepSize 1 N • peekGenerator.b ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
              (law coinMeasure ((peekTuple N).Θ j))
            + Mat.mulVec (peekGenerator.σ ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
              (law coinMeasure ((peekTuple N).Θ j))) (increment (coinWalk 1 N) j ω)))
      = fun _ => -((N : ℝ) * Real.sqrt (stepSize 1 N)) • e := by
    funext ω
    simp only [hterm, hIic, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [peekTuple, sub_self, zero_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, neg_smul]
  have hnorm : ‖-((N : ℝ) * Real.sqrt (stepSize 1 N)) • e‖ ^ 2 = N := by
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hτ]
    simp only [e, PiLp.norm_single, norm_one, one_pow, mul_one, stepSize]
    field_simp
  have hX : meanSq coinMeasure (fun ω => (peekTuple N).X i₀.succ ω - (peekTuple N).X 0 ω
      - ∑ j ∈ Finset.Iic i₀,
          (stepSize 1 N • peekGenerator.b ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
              (law coinMeasure ((peekTuple N).Θ j))
            + Mat.mulVec (peekGenerator.σ ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
              (law coinMeasure ((peekTuple N).Θ j))) (increment (coinWalk 1 N) j ω)))
      = ENNReal.ofReal N := by
    rw [hfun]
    unfold meanSq
    rw [lintegral_const, measure_univ, mul_one, enorm_sq_eq_ofReal, hnorm]
  rw [← hX]
  unfold estimator
  refine le_trans ?_ (le_self_add)
  refine le_trans ?_ (le_add_self)
  exact le_iSup (fun i : Fin N => meanSq coinMeasure fun ω => (peekTuple N).X i.succ ω
      - (peekTuple N).X 0 ω - ∑ j ∈ Finset.Iic i,
          (stepSize 1 N • peekGenerator.b ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
              (law coinMeasure ((peekTuple N).Θ j))
            + Mat.mulVec (peekGenerator.σ ω (gridTime 1 N j) ((peekTuple N).Θ j ω)
              (law coinMeasure ((peekTuple N).Θ j))) (increment (coinWalk 1 N) j ω))) i₀

/-- The squared error of `peekTuple N` against the zero tuple is at most `1`. -/
lemma errorSq_peekTuple_zero_le (T : ℝ) (N : ℕ) :
    errorSq coinMeasure T N (peekTuple N) 0 ≤ 1 := by
  have he : ‖(EuclideanSpace.single 0 1 : Vec 1)‖ₑ ^ 2 = 1 := by
    rw [enorm_sq_eq_ofReal, PiLp.norm_single]; simp
  unfold errorSq
  refine le_of_eq ?_
  simp [meanSq, peekTuple, he]

end MVFBSDE
