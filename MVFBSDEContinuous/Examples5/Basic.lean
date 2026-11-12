/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Generator
import MVFBSDE.Examples.LinearGenerator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Moments.Variance

/-!
# Tools for the examples of Section 5

Small facts the examples of Section 5 of the paper (arXiv v3, lines 3253–4060) use: scalars as
vectors of `ℝ^1`, the law of a constant, the mean of a law as an expectation, Jensen's inequality
for the square of a mean, and the bound of a difference of means by the 2-Wasserstein distance.

* `oneVec a` is `a ∈ ℝ` as a vector of `ℝ^1`, and `oneMat a` as a `1 × 1` matrix.
* `norm_integral_sub_le_wasserstein2`: `|∫ φ dμ₁ - ∫ φ dμ₂| ≤ 𝒲₂(μ₁, μ₂)` for a linear map `φ`
  of norm at most one and `μ₁, μ₂ ∈ 𝒫₂`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

/-- A real number as a vector of `ℝ^1`. -/
def oneVec (a : ℝ) : Vec 1 := EuclideanSpace.single 0 a

/-- A real number as a `1 × 1` matrix. -/
def oneMat (a : ℝ) : Mat 1 1 := a • Mat.identity 1

@[simp] lemma oneVec_apply (a : ℝ) (i : Fin 1) : oneVec a i = a := by
  simp [oneVec, Fin.fin_one_eq_zero i]

lemma eq_oneVec (v : Vec 1) : v = oneVec (v 0) := by
  ext i
  rw [oneVec_apply, Fin.fin_one_eq_zero i]

@[simp] lemma norm_oneVec (a : ℝ) : ‖oneVec a‖ = ‖a‖ := by
  simp [oneVec]

@[simp] lemma enorm_oneVec (a : ℝ) : ‖oneVec a‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm, norm_oneVec, ofReal_norm]

lemma oneVec_add (a b : ℝ) : oneVec (a + b) = oneVec a + oneVec b := by
  ext i; simp

lemma oneVec_sub (a b : ℝ) : oneVec (a - b) = oneVec a - oneVec b := by
  ext i; simp

lemma oneVec_smul (c a : ℝ) : oneVec (c * a) = c • oneVec a := by
  ext i; simp

@[simp] lemma oneVec_zero : oneVec 0 = 0 := by
  ext i; simp

lemma continuous_oneVec : Continuous oneVec := by
  have : oneVec = fun a => a • oneVec 1 := by
    funext a; ext i; simp
  rw [this]; fun_prop

lemma mulVec_oneMat (a : ℝ) (w : Vec 1) : Mat.mulVec (oneMat a) w = oneVec (a * w 0) := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [oneMat, Mat.mulVec, Mat.identity, Mat.toMatrix, Mat.ofMatrix, Matrix.mulVec,
    dotProduct]

/-- The projection `θ = (x, y, z) ↦ y` as a continuous linear map. -/
def Triple.yL {n m d : ℕ} : Triple n m d →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] lemma Triple.yL_apply {n m d : ℕ} (θ : Triple n m d) : Triple.yL θ = θ.y := rfl

/-- The projection `θ = (x, y, z) ↦ x` as a continuous linear map. -/
def Triple.xL {n m d : ℕ} : Triple n m d →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] lemma Triple.xL_apply {n m d : ℕ} (θ : Triple n m d) : Triple.xL θ = θ.x := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The law of a constant random variable under a probability measure is the Dirac mass. -/
lemma law_const {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [IsProbabilityMeasure P]
    (c : E) : law P (fun _ : Ω => c) = Measure.dirac c := by
  simp [law, Measure.map_const]

/-- The mean of `φ` under the law of `X` is `𝔼[φ(X)]`. -/
lemma integral_law {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] {X : Ω → E} (hX : AEMeasurable X P)
    {φ : E → F}
    (hφ : Continuous φ) : ∫ x, φ x ∂(law P X) = ∫ ω, φ (X ω) ∂P :=
  integral_map hX hφ.aestronglyMeasurable

/-- Jensen's inequality for the square of the norm: `|𝔼 F|² ≤ 𝔼|F|²` for `F ∈ L²` on a
probability space. -/
lemma norm_integral_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsProbabilityMeasure P] {F : Ω → E} (hF : MemLp F 2 P) :
    ‖∫ ω, F ω ∂P‖ ^ 2 ≤ ∫ ω, ‖F ω‖ ^ 2 ∂P := by
  have h1 : ‖∫ ω, F ω ∂P‖ ≤ ∫ ω, ‖F ω‖ ∂P := norm_integral_le_integral_norm _
  have hv := variance_nonneg (fun ω => ‖F ω‖) P
  rw [variance_eq_sub hF.norm] at hv
  have h0 : 0 ≤ ‖∫ ω, F ω ∂P‖ := norm_nonneg _
  have h2 : (∫ ω, ‖F ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖F ω‖ ^ 2 ∂P := by
    have : P[(fun ω => ‖F ω‖) ^ 2] = ∫ ω, ‖F ω‖ ^ 2 ∂P := rfl
    linarith
  nlinarith

section Wasserstein

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma integrable_of_mem_P2 {μ : Measure E} (hμ : μ ∈ P2 E) : Integrable (fun x : E => x) μ := by
  haveI := hμ.1
  have h : MemLp (fun x : E => x) 2 μ := by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    simpa using hμ.2
  exact h.integrable (by norm_num)

/-- A difference of means is bounded by the 2-Wasserstein distance: for `μ₁, μ₂ ∈ 𝒫₂` and a
continuous linear map `φ` with `|φ x| ≤ |x|`, `|∫ φ dμ₁ - ∫ φ dμ₂| ≤ 𝒲₂(μ₁, μ₂)`. -/
lemma norm_integral_sub_le_wasserstein2 {μ₁ μ₂ : Measure E} (h₁ : μ₁ ∈ P2 E) (h₂ : μ₂ ∈ P2 E)
    (φ : E →L[ℝ] F) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) :
    ‖∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂‖ ≤ (wasserstein2 μ₁ μ₂).toReal := by
  have key : ‖∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂‖ₑ ≤ wasserstein2 μ₁ μ₂ := by
    refine le_iInf₂ fun π hπ => ?_
    obtain ⟨hπp, hm1, hm2⟩ := hπ
    have hi1 : Integrable (fun p : E × E => p.1) π := by
      have := integrable_of_mem_P2 h₁
      rw [← hm1] at this
      exact (integrable_map_measure aestronglyMeasurable_id
        measurable_fst.aemeasurable).1 this
    have hi2 : Integrable (fun p : E × E => p.2) π := by
      have := integrable_of_mem_P2 h₂
      rw [← hm2] at this
      exact (integrable_map_measure aestronglyMeasurable_id
        measurable_snd.aemeasurable).1 this
    have e1 : ∫ x, φ x ∂μ₁ = ∫ p, φ p.1 ∂π := by
      rw [← hm1, integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable]
    have e2 : ∫ x, φ x ∂μ₂ = ∫ p, φ p.2 ∂π := by
      rw [← hm2, integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable]
    have e3 : ∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂ = ∫ p, φ (p.1 - p.2) ∂π := by
      rw [e1, e2, ← integral_sub (φ.integrable_comp hi1) (φ.integrable_comp hi2)]
      simp
    rw [e3]
    calc ‖∫ p, φ (p.1 - p.2) ∂π‖ₑ ≤ ∫⁻ p, ‖φ (p.1 - p.2)‖ₑ ∂π :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ p, ‖p.1 - p.2‖ₑ ∂π := lintegral_mono fun p => by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hφ _)
      _ = eLpNorm (fun p : E × E => p.1 - p.2) 1 π := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ eLpNorm (fun p : E × E => p.1 - p.2) 2 π :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (by fun_prop)
      _ = (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp
  have hfin := wasserstein2_lt_top h₁ h₂
  rw [← ofReal_norm] at key
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 key

end Wasserstein

end MVFBSDE
