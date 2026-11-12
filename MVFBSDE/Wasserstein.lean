/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Square-integrable laws and the 2-Wasserstein distance

The notation paragraph of the paper (arXiv v3, lines 809–820) defines `𝒫₂(ℝⁿ)`, the probability
measures with finite second moment, and the 2-Wasserstein distance
`𝒲₂(μ₁, μ₂) = inf_{ν ∈ Π(μ₁, μ₂)} (∫ |x - y|² dν(x, y))^{1/2}`, where `Π(μ₁, μ₂)` is the set of
couplings. The law `ℙ_X` of a random vector is the push-forward of the probability measure.

* `MVFBSDE.P2 E` is `𝒫₂(E)`.
* `MVFBSDE.couplings μ ν` is `Π(μ, ν)`.
* `MVFBSDE.wasserstein2 μ ν` is `𝒲₂(μ, ν)`, valued in `[0, ∞]`; it is finite on `𝒫₂(E)`
  (`MVFBSDE.wasserstein2_lt_top`), where its real value `(wasserstein2 μ ν).toReal` is the
  paper's real number.
* `MVFBSDE.law P X` is `ℙ_X`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- `𝒫₂(E)`: the probability measures on `E` with finite second moment `∫ |x|² dμ(x) < ∞`. -/
def P2 (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] : Set (Measure E) :=
  {μ | IsProbabilityMeasure μ ∧ ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ < ∞}

/-- The couplings `Π(μ, ν)` of two measures: the probability measures on `E × E` whose first
marginal is `μ` and whose second marginal is `ν`. -/
def couplings (μ ν : Measure E) : Set (Measure (E × E)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

/-- The 2-Wasserstein distance `𝒲₂(μ, ν) = inf_{π ∈ Π(μ, ν)} (∫ |x - y|² dπ(x, y))^{1/2}`,
with values in `[0, ∞]`. -/
def wasserstein2 (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ π ∈ couplings μ ν, (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ)

/-- The law `ℙ_X` of a random variable `X : Ω → E` under `P`. -/
def law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → E) : Measure E := P.map X

section Lemmas

variable [BorelSpace E] [SecondCountableTopology E]

/-- The Dirac mass `δ₀` lies in `𝒫₂(E)`. -/
lemma dirac_zero_mem_P2 : Measure.dirac (0 : E) ∈ P2 E := by
  refine ⟨inferInstance, ?_⟩
  rw [lintegral_dirac' _ (by fun_prop)]
  simp

/-- The law of a square-integrable random variable lies in `𝒫₂(E)`. -/
lemma law_mem_P2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : MemLp X 2 P) : law P X ∈ P2 E := by
  refine ⟨Measure.isProbabilityMeasure_map hX.1.aemeasurable, ?_⟩
  rw [law, lintegral_map' (by fun_prop) hX.1.aemeasurable]
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
    hX.2
  simpa using h

/-- The diagonal coupling shows `𝒲₂(μ, μ) = 0`. -/
lemma wasserstein2_self (μ : Measure E) [IsProbabilityMeasure μ] : wasserstein2 μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have hdiag : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  have hc : μ.map (fun x => (x, x)) ∈ couplings μ μ := by
    refine ⟨Measure.isProbabilityMeasure_map hdiag.aemeasurable, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id
  refine (iInf₂_le _ hc).trans ?_
  rw [lintegral_map (by fun_prop) hdiag]
  simp

/-- On `𝒫₂(E)` the 2-Wasserstein distance is finite. -/
lemma wasserstein2_lt_top {μ ν : Measure E} (hμ : μ ∈ P2 E) (hν : ν ∈ P2 E) :
    wasserstein2 μ ν < ∞ := by
  haveI := hμ.1
  haveI := hν.1
  have hc : μ.prod ν ∈ couplings μ ν := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.map_fst_prod]; simp
    · rw [Measure.map_snd_prod]; simp
  refine (iInf₂_le _ hc).trans_lt ?_
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  have hle : ∀ p : E × E, ‖p.1 - p.2‖ₑ ^ 2 ≤ 4 * (‖p.1‖ₑ ^ 2 + ‖p.2‖ₑ ^ 2) := by
    intro p
    calc ‖p.1 - p.2‖ₑ ^ 2 ≤ (‖p.1‖ₑ + ‖p.2‖ₑ) ^ 2 := by gcongr; exact enorm_sub_le
      _ ≤ (2 * max ‖p.1‖ₑ ‖p.2‖ₑ) ^ 2 := by
          gcongr
          rw [two_mul]
          exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 4 * max ‖p.1‖ₑ ‖p.2‖ₑ ^ 2 := by ring
      _ ≤ 4 * (‖p.1‖ₑ ^ 2 + ‖p.2‖ₑ ^ 2) := by
          gcongr
          rcases le_total ‖p.1‖ₑ ‖p.2‖ₑ with h | h
          · rw [max_eq_right h]; exact le_add_self
          · rw [max_eq_left h]; exact le_self_add
  have h1 : ∫⁻ p, ‖p.1‖ₑ ^ 2 ∂(μ.prod ν) = ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_map (f := fun x : E => ‖x‖ₑ ^ 2) (by fun_prop) measurable_fst,
      Measure.map_fst_prod]
    simp
  have h2 : ∫⁻ p, ‖p.2‖ₑ ^ 2 ∂(μ.prod ν) = ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν := by
    rw [← lintegral_map (f := fun x : E => ‖x‖ₑ ^ 2) (by fun_prop) measurable_snd,
      Measure.map_snd_prod]
    simp
  calc ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂(μ.prod ν)
      ≤ ∫⁻ p, 4 * (‖p.1‖ₑ ^ 2 + ‖p.2‖ₑ ^ 2) ∂(μ.prod ν) := lintegral_mono hle
    _ = 4 * (∫⁻ x, ‖x‖ₑ ^ 2 ∂μ + ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), h1, h2]
    _ < ∞ := ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hμ.2, hν.2⟩)

end Lemmas

end MVFBSDE
