/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.TwoCoin

/-!
# A drift that reads a coin after the horizon

On the coin space, in dimensions `n = m = d = 1`, the generator `futureGenerator` is the linear
generator with the drift changed to `b(ω, t, x, y, z, μ) = -y + coinSign 2 ω · x`. For `T = 1`
the coin of index `2` is independent of every σ-algebra `coinFiltration t` with `t ≤ 2`, so the
drift is not adapted; it vanishes at `x = y = 0`, so (H.1)(3) holds. It satisfies
`AssumptionH1` with `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2` and `L = 2`
(`futureGenerator_assumptionH1`).

* `not_aeEq_coinSign_two`: `coinSign 2` is almost surely equal to no function measurable for
  `coinFiltration t` with `t ≤ 2`.
* `futureGenerator_no_solution`: with the initial value `x = 1`, the scheme (2.1) has no
  solution in `𝒮_N`, for every `N ≥ 1` and every driving martingale.

The coin filtration is neither right-continuous nor complete, which the paper assumes: this
example lies in the class of the Lean definitions, which is wider than the paper's.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

/-- `coinSign 2` is almost surely equal to no function that is measurable for
`coinFiltration t`, `t ≤ 2`: the coin of index `2` is independent of that σ-algebra and not
almost surely constant. -/
lemma not_aeEq_coinSign_two {t : ℝ} (ht : t ≤ 2) {F : CoinSpace → ℝ}
    (hF : Measurable[coinFiltration t] F) : ¬ coinSign 2 =ᵐ[coinMeasure] F := by
  intro hae
  set A : Set CoinSpace := {ω | ω 2 = true}
  set B : Set CoinSpace := {ω | 0 < F ω}
  have hA : MeasurableSet[coinSigma 2] A :=
    ⟨{true}, measurableSet_singleton _, rfl⟩
  have hB : MeasurableSet[coinFiltration 2] B :=
    coinFiltration.mono ht _ (measurableSet_lt measurable_const hF)
  have hAB : A =ᵐ[coinMeasure] B := hae.mono fun ω hω => by
    change (ω 2 = true) = (0 < F ω)
    rw [← hω]
    unfold coinSign
    cases ω 2 <;> simp
  have hind := (Indep_iff _ _ _).1 (indep_coinSigma_coinFiltration 2) A B hA hB
  have hAm : coinMeasure A = 2⁻¹ := coinMeasure_coin_eq 2 true
  have hinter : coinMeasure (A ∩ B) = coinMeasure A := by
    refine measure_congr ?_
    have := (ae_eq_refl A).inter hAB.symm
    simpa using this
  rw [hinter, ← measure_congr hAB, hAm] at hind
  have h := congrArg ENNReal.toReal hind
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at h
  norm_num at h

/-- The constant initial value `1` in dimension one. -/
def oneInit : CoinSpace → Vec 1 := fun _ => EuclideanSpace.single 0 1

/-- The generator in dimension one with `b = -y + coinSign 2 · x`, `σ = -z`, `f = x`, `g = x`:
`signDriftGenerator` with the sign of the coin of index `2`. -/
abbrev futureGenerator : Generator CoinSpace 1 1 1 := signDriftGenerator (coinSign 2)

lemma futureGenerator_assumptionH1 (T : ℝ) :
    AssumptionH1 coinMeasure coinFiltration T oneInit futureGenerator 1 1 (1 / 2) (1 / 2) 2 :=
  signDriftGenerator_assumptionH1 (measurable_coinSign_pi 2) (abs_coinSign 2) coinMeasure
    coinFiltration T (memL2At_const _)

/-- The first coordinate of a vector of `ℝ^1` is a measurable function of a strongly measurable
random vector. -/
lemma measurable_coord_of_stronglyMeasurable {m : MeasurableSpace CoinSpace} {U : CoinSpace → Vec 1}
    (hU : StronglyMeasurable[m] U) : Measurable[m] fun ω => U ω 0 :=
  ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
    hU).measurable

lemma gridTime_one_le_two {N : ℕ} (hN : 1 ≤ N) : gridTime 1 N 1 ≤ 2 := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [gridTime, stepSize, Nat.cast_one, one_mul]
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma stepSize_one_pos {N : ℕ} (hN : 1 ≤ N) : 0 < stepSize 1 N :=
  div_pos one_pos (by exact_mod_cast hN)

/-- With the initial value `1`, the scheme (2.1) for `futureGenerator` has no solution in `𝒮_N`,
for every `N ≥ 1` and every driving martingale: the first step of the forward equation would
make `coinSign 2` measurable for `𝓕_{t_1}`. -/
theorem futureGenerator_no_solution {N : ℕ} (hN : 1 ≤ N) {W : Fin (N + 1) → CoinSpace → Vec 1}
    (hW : IsDrivingMartingale coinMeasure coinFiltration 1 N W) (u : Tuple CoinSpace 1 1 1 N) :
    ¬ IsSolution coinMeasure coinFiltration 1 N oneInit futureGenerator W u := by
  rintro ⟨hu, hs⟩
  set i₀ : Fin N := ⟨0, by omega⟩
  have hc : i₀.castSucc = 0 := Fin.ext rfl
  have hs1 : (i₀.succ : ℕ) = 1 := rfl
  set t₁ := gridTime 1 N 1
  set τ := stepSize 1 N
  have hτ : 0 < τ := stepSize_one_pos hN
  have h0 : gridTime 1 N 0 ≤ t₁ := by
    simp only [t₁, gridTime]; gcongr; norm_num
  have m0 : ∀ {E : Type} [NormedAddCommGroup E] {U : CoinSpace → E},
      StronglyMeasurable[coinFiltration (gridTime 1 N 0)] U →
        StronglyMeasurable[coinFiltration t₁] U := fun h => h.mono (coinFiltration.mono h0)
  have hX1 : StronglyMeasurable[coinFiltration t₁] (u.X i₀.succ) := by
    have := (hu.X i₀.succ).1; rwa [hs1] at this
  have hX0 : StronglyMeasurable[coinFiltration t₁] (u.X i₀.castSucc) := by
    have := (hu.X i₀.castSucc).1; rw [hc] at this ⊢; rw [Fin.val_zero] at this
    exact m0 this
  have hY0 : StronglyMeasurable[coinFiltration t₁] (u.Y i₀.castSucc) := by
    have := (hu.Y i₀.castSucc).1; rw [hc] at this ⊢; rw [Fin.val_zero] at this
    exact m0 this
  have hZ0 : StronglyMeasurable[coinFiltration t₁] (u.Z i₀) := m0 (hu.Z i₀).1
  have hW1 : StronglyMeasurable[coinFiltration t₁] (W i₀.succ) := by
    have := (hW.adaptedL2 i₀.succ).1; rwa [hs1] at this
  have hW0 : StronglyMeasurable[coinFiltration t₁] (W i₀.castSucc) := by
    have := (hW.adaptedL2 i₀.castSucc).1; rw [hc] at this ⊢; rw [Fin.val_zero] at this
    exact m0 this
  have hMV : StronglyMeasurable[coinFiltration t₁]
      (fun ω => Mat.mulVec (u.Z i₀ ω) (W i₀.succ ω - W i₀.castSucc ω)) :=
    Mat.mulVecL.continuous₂.comp_stronglyMeasurable (hZ0.prodMk (hW1.sub hW0))
  set F : CoinSpace → ℝ := fun ω => (u.X i₀.succ ω 0 - u.X i₀.castSucc ω 0 + τ * u.Y i₀.castSucc ω 0
    + Mat.mulVec (u.Z i₀ ω) (W i₀.succ ω - W i₀.castSucc ω) 0) / τ
  have hF : Measurable[coinFiltration t₁] F :=
    ((((measurable_coord_of_stronglyMeasurable hX1).sub
      (measurable_coord_of_stronglyMeasurable hX0)).add
      (measurable_const.mul (measurable_coord_of_stronglyMeasurable hY0))).add
      (measurable_coord_of_stronglyMeasurable hMV)).div_const _
  refine not_aeEq_coinSign_two (gridTime_one_le_two hN) hF ?_
  filter_upwards [hs.forward i₀, hs.initial] with ω hfw hin
  have hx0 : u.X i₀.castSucc ω 0 = 1 := by rw [hc, hin]; simp [oneInit]
  have h := congrArg (fun v : Vec 1 => v 0) hfw
  simp only [increment_apply, futureGenerator, signDriftGenerator, Tuple.Θ, Triple.x_mk,
    Triple.y_mk, Triple.z_mk,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h
  have hneg : Mat.mulVec (-u.Z i₀ ω) (W i₀.succ ω - W i₀.castSucc ω) 0
      = -Mat.mulVec (u.Z i₀ ω) (W i₀.succ ω - W i₀.castSucc ω) 0 := by
    simp [Mat.mulVec_apply, Finset.sum_neg_distrib]
  rw [hneg, hx0] at h
  simp only [F]
  field_simp
  linear_combination -h + hx0


end MVFBSDE
