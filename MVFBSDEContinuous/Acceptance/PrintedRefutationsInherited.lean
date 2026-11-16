/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Inherited
import MVFBSDE.Acceptance.Section2Stability
import MVFBSDEContinuous.Acceptance.PrintedRefutations

/-!
# Proposition 2.4 with the threshold of Proposition 2.1
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

section Pump

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The generator in dimension one with `b = -y`, `σ(ω, t, x, y, z, μ) = -z + κ(ω, t)(x + a y)`,
`f = x`, `g = x`, for a random field `κ` and a number `a`. -/
def pumpGenerator (κ : Ω → ℝ → ℝ) (a : ℝ) : Generator Ω 1 1 1 where
  b _ _ θ _ := -θ.y
  σ ω t θ _ := -θ.z + (κ ω t * (θ.x 0 + a * θ.y 0)) • Mat.identity 1
  f _ _ θ _ := θ.x
  g _ x _ := x

variable {κ : Ω → ℝ → ℝ} {a : ℝ}

lemma pumpGenerator_isMeasurable (hκ : ∀ t, Measurable fun ω => κ ω t) (T : ℝ) :
    (pumpGenerator κ a).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ t _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg.add
    (Measurable.smul_const (((hκ t).comp measurable_fst).mul
      ((continuous_coord.measurable.comp (Triple.continuous_x.measurable.comp measurable_snd)).add
        ((continuous_coord.measurable.comp
          (Triple.continuous_y.measurable.comp measurable_snd)).const_mul a))) _)
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

lemma pumpGenerator_coeffIntegrability (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (pumpGenerator κ a) where
  b := fun _ _ => by simpa [pumpGenerator] using memL2At_const (P := P) (0 : Vec 1)
  σ := fun _ _ => by simpa [pumpGenerator] using memL2At_const (P := P) (0 : Mat 1 1)
  f := fun _ _ => by simpa [pumpGenerator] using memL2At_const (P := P) (0 : Vec 1)
  g := memL2At_const _

/-- The deterministic 4-tuple with `s = √τ_N`, `r = 1 + s`, `T = 1`: `X_i = r^i`,
`Y_i = (1 + s) r^N - s r^i`, `Z = 0`, `M = 0`. -/
def pumpTuple (N : ℕ) : Tuple Ω 1 1 1 N where
  X i _ := (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ) • EuclideanSpace.single 0 1
  Y i _ := ((1 + Real.sqrt (stepSize 1 N)) * (1 + Real.sqrt (stepSize 1 N)) ^ N
      - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ))
      • EuclideanSpace.single 0 1
  Z _ _ := 0
  M _ _ := 0

lemma pumpTuple_inSN (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) : InSN P 𝓕 1 N W (pumpTuple N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) P 𝓕 1 N W
  exact ⟨fun _ => memL2At_const _, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

/-- `pumpTuple N` solves (2.1) for `pumpGenerator κ √τ_N` with initial value `1` and any driving
process `W` with `κ(t_i) ΔW_i = √τ_N` for every `i < N`. -/
lemma pumpTuple_solvesScheme (P : Measure Ω) {N : ℕ} {W : Fin (N + 1) → Ω → Vec 1}
    (hκW : ∀ (i : Fin N) ω, κ ω (gridTime 1 N i) * increment W i ω 0 =
      Real.sqrt (stepSize 1 N)) :
    SolvesScheme P 1 N unitInit (pumpGenerator κ (Real.sqrt (stepSize 1 N))) W
      (pumpTuple N) where
  forward i := ae_of_all _ fun ω => by
    have h2 := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
    ext k; fin_cases k
    have h := hκW i ω
    simp only [increment_apply, PiLp.sub_apply] at h
    have hmv : ∀ (a : ℝ) (v : Vec 1), Mat.mulVec (a • Mat.identity 1) v 0 = a * v 0 := by
      intro a v; simp [Mat.mulVec_apply, Mat.identity]
    simp only [increment_apply, pumpGenerator, Tuple.Θ, pumpTuple, Triple.x_mk, Triple.y_mk,
      Triple.z_mk, neg_zero, zero_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one, Fin.zero_eta,
      Fin.isValue, hmv]
    rw [Fin.val_succ, Fin.val_castSucc]
    linear_combination (-((1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)
      + Real.sqrt (stepSize 1 N) * ((1 + Real.sqrt (stepSize 1 N))
        * (1 + Real.sqrt (stepSize 1 N)) ^ N
        - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)))) * h
      - ((1 + Real.sqrt (stepSize 1 N)) * (1 + Real.sqrt (stepSize 1 N)) ^ N
        - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)) * h2
  backward i := ae_of_all _ fun ω => by
    have h2 := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
    ext k; fin_cases k
    simp only [increment_apply, pumpGenerator, Tuple.Θ, pumpTuple, Triple.x_mk,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      PiLp.single_apply, if_true, mul_one, Fin.zero_eta, Fin.isValue,
      Mat.mulVec_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_self]
    rw [Fin.val_succ, Fin.val_castSucc]
    linear_combination (-(1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)) * h2
  initial := ae_of_all _ fun ω => by simp [pumpTuple, unitInit]
  terminal := ae_of_all _ fun ω => by
    ext k; fin_cases k
    simp only [pumpGenerator, pumpTuple, Fin.val_last, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The zero tuple solves (2.1) for `signDriftGenerator c` with initial value `0`. -/
lemma zero_solvesScheme_signDrift (P : Measure Ω) (c : Ω → ℝ) (N : ℕ)
    (W : Fin (N + 1) → Ω → Vec 1) : SolvesScheme P 1 N 0 (signDriftGenerator c) W 0 where
  forward _ := ae_of_all _ fun ω => by simp [signDriftGenerator]
  backward _ := ae_of_all _ fun ω => by simp [signDriftGenerator]
  initial := ae_of_all _ fun _ => rfl
  terminal := ae_of_all _ fun _ => rfl

omit [MeasurableSpace Ω] in
lemma meanSq_le_of_norm_le {E : Type*} [NormedAddCommGroup E] {_ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → E} {B : ℝ} (h : ∀ ω, ‖U ω‖ ≤ B) :
    meanSq P U ≤ ENNReal.ofReal (B ^ 2) := by
  unfold meanSq
  calc ∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P ≤ ∫⁻ _, ENNReal.ofReal (B ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [enorm_sq_eq_ofReal]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h ω) 2)
    _ = ENNReal.ofReal (B ^ 2) := by rw [lintegral_const, measure_univ, mul_one]

end Pump

end MVFBSDE
