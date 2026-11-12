/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Setting
import MVFBSDE.Wasserstein
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The coupling bound for the 2-Wasserstein distance

The joint law of two random vectors on one probability space is a coupling of their laws, so the
squared 2-Wasserstein distance of the laws is at most the second moment of the difference.

* `MVFBSDE.wasserstein2_law_sq_le` is `𝒲₂(ℙ_{X₁}, ℙ_{X₂})² ≤ 𝔼|X₁ - X₂|²` in `[0, ∞]`.
* `MVFBSDE.toReal_wasserstein2_law_sq_le` and `MVFBSDE.toReal_wasserstein2_law_le` are the same
  bound for the real distance, for square-integrable random vectors.
* `MVFBSDE.wasserstein2_dirac_zero_sq` is `𝒲₂(μ, δ₀)² = ∫ |x|² dμ`, and
  `MVFBSDE.wasserstein2_law_dirac_zero_sq` is `𝒲₂(ℙ_X, δ₀)² = 𝔼|X|²`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- `(a^{1/2})² = a` in `[0, ∞]`. -/
lemma rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
/-- The joint law of two random vectors is a coupling of their laws. -/
lemma map_prodMk_mem_couplings [IsProbabilityMeasure P] {X₁ X₂ : Ω → E}
    (h₁ : AEMeasurable X₁ P) (h₂ : AEMeasurable X₂ P) :
    P.map (fun ω => (X₁ ω, X₂ ω)) ∈ couplings (law P X₁) (law P X₂) := by
  have h := h₁.prodMk h₂
  refine ⟨Measure.isProbabilityMeasure_map h, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h]; rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h]; rfl

/-- The coupling bound `𝒲₂(ℙ_{X₁}, ℙ_{X₂})² ≤ 𝔼|X₁ - X₂|²`, in `[0, ∞]`. -/
lemma wasserstein2_law_sq_le [IsProbabilityMeasure P] {X₁ X₂ : Ω → E}
    (h₁ : AEMeasurable X₁ P) (h₂ : AEMeasurable X₂ P) :
    wasserstein2 (law P X₁) (law P X₂) ^ 2 ≤ meanSq P (fun ω => X₁ ω - X₂ ω) := by
  have hle : wasserstein2 (law P X₁) (law P X₂)
      ≤ meanSq P (fun ω => X₁ ω - X₂ ω) ^ (1 / 2 : ℝ) := by
    refine (iInf₂_le _ (map_prodMk_mem_couplings h₁ h₂)).trans_eq ?_
    rw [lintegral_map' (by fun_prop) (h₁.prodMk h₂)]
    rfl
  calc wasserstein2 (law P X₁) (law P X₂) ^ 2
      ≤ (meanSq P (fun ω => X₁ ω - X₂ ω) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = meanSq P (fun ω => X₁ ω - X₂ ω) := rpow_half_sq _

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- For a square-integrable random vector, `𝔼|X|²` is the real number `∫ |X|² dP`. -/
lemma meanSq_eq_ofReal_integral {X : Ω → E} (hX : MemLp X 2 P) :
    meanSq P X = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hX.norm.integrable_sq (ae_of_all _ fun _ => by
    positivity)]
  unfold meanSq
  congr 1 with ω
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The coupling bound for the real distance: for square-integrable random vectors,
`𝒲₂(ℙ_{X₁}, ℙ_{X₂})² ≤ ∫ |X₁ - X₂|² dP`. -/
lemma toReal_wasserstein2_law_sq_le [IsProbabilityMeasure P] {X₁ X₂ : Ω → E}
    (h₁ : MemLp X₁ 2 P) (h₂ : MemLp X₂ 2 P) :
    (wasserstein2 (law P X₁) (law P X₂)).toReal ^ 2 ≤ ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P := by
  have h := wasserstein2_law_sq_le h₁.1.aemeasurable h₂.1.aemeasurable
  rw [meanSq_eq_ofReal_integral (X := fun ω => X₁ ω - X₂ ω) (h₁.sub h₂)] at h
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The coupling bound for the real distance, unsquared:
`𝒲₂(ℙ_{X₁}, ℙ_{X₂}) ≤ (∫ |X₁ - X₂|² dP)^{1/2}`. -/
lemma toReal_wasserstein2_law_le [IsProbabilityMeasure P] {X₁ X₂ : Ω → E}
    (h₁ : MemLp X₁ 2 P) (h₂ : MemLp X₂ 2 P) :
    (wasserstein2 (law P X₁) (law P X₂)).toReal ≤ √(∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P) :=
  Real.le_sqrt_of_sq_le (toReal_wasserstein2_law_sq_le h₁ h₂)

/-- Every coupling of `μ` and `δ₀` has the transport cost `∫ |x|² dμ`. -/
lemma lintegral_sub_sq_of_mem_couplings_dirac {μ : Measure E} {π : Measure (E × E)}
    (hπ : π ∈ couplings μ (Measure.dirac 0)) :
    ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π = ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ := by
  have hae : ∀ᵐ p ∂π, p.2 = 0 := by
    have h0 : ∀ᵐ x ∂(Measure.dirac (0 : E)), x = 0 :=
      (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    rw [← hπ.2.2] at h0
    exact ae_of_ae_map measurable_snd.aemeasurable h0
  rw [lintegral_congr_ae (g := fun p => ‖p.1‖ₑ ^ 2) (hae.mono fun p hp => by simp [hp]), ← hπ.2.1,
    lintegral_map (by fun_prop) measurable_fst]

/-- The distance to `δ₀` is the second moment: `𝒲₂(μ, δ₀)² = ∫ |x|² dμ`. -/
lemma wasserstein2_dirac_zero_sq (μ : Measure E) [IsProbabilityMeasure μ] :
    wasserstein2 μ (Measure.dirac 0) ^ 2 = ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ := by
  have hc : μ.prod (Measure.dirac 0) ∈ couplings μ (Measure.dirac (0 : E)) := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.map_fst_prod]; simp
    · rw [Measure.map_snd_prod]; simp
  have h : wasserstein2 μ (Measure.dirac 0) = (∫⁻ x, ‖x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    refine le_antisymm ?_ (le_iInf₂ fun π hπ => ?_)
    · exact (iInf₂_le _ hc).trans_eq (by rw [lintegral_sub_sq_of_mem_couplings_dirac hc])
    · rw [lintegral_sub_sq_of_mem_couplings_dirac hπ]
  rw [h, rpow_half_sq]

/-- The distance of a law to `δ₀` is the second moment: `𝒲₂(ℙ_X, δ₀)² = 𝔼|X|²`. -/
lemma wasserstein2_law_dirac_zero_sq [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEMeasurable X P) :
    wasserstein2 (law P X) (Measure.dirac 0) ^ 2 = meanSq P X := by
  haveI : IsProbabilityMeasure (law P X) := Measure.isProbabilityMeasure_map hX
  rw [wasserstein2_dirac_zero_sq, law, lintegral_map' (by fun_prop) hX]
  rfl

end MVFBSDE
