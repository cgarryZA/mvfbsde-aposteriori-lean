/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.CondExp
import MVFBSDE.Generator
import MVFBSDE.SolutionSpace

/-!
# Second moments of triples and of Lipschitz coefficients

* `MVFBSDE.memLp_tripleMk`: a triple of square-integrable random variables is square integrable.
* `MVFBSDE.meanSq_tripleMk_sub_le`: `𝔼|Θ₁ - Θ₂|² ≤ 𝔼|δX|² + 𝔼|δY|² + 𝔼|δZ|²`.
* `MVFBSDE.meanSq_sub_le_of_isLipschitzW2`: for a coefficient that is Lipschitz in the state and
  in the law (in `𝒲₂`) with constant `L`, `𝔼|φ(X₁, ℙ_{X₁}) - φ(X₂, ℙ_{X₂})|² ≤ 4 L² 𝔼|X₁ - X₂|²`.
* `MVFBSDE.InSN.memLp_Θ`, `MVFBSDE.InSN.stronglyMeasurable_Θ`: the triple `Θ_i` of a tuple in
  `𝒮_N` is square integrable and measurable for `𝓕_{t_i}`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}

lemma Triple.norm_mk_le (x : Vec n) (y : Vec m) (z : Mat m d) :
    ‖Triple.mk x y z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Triple.norm_sq_mk]
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg z]

lemma stronglyMeasurable_tripleMk {m' : MeasurableSpace Ω} {X : Ω → Vec n} {Y : Ω → Vec m}
    {Z : Ω → Mat m d} (hX : StronglyMeasurable[m'] X) (hY : StronglyMeasurable[m'] Y)
    (hZ : StronglyMeasurable[m'] Z) :
    StronglyMeasurable[m'] fun ω => Triple.mk (X ω) (Y ω) (Z ω) :=
  Triple.continuous_mk.comp_stronglyMeasurable (hX.prodMk (hY.prodMk hZ))

/-- A triple of square-integrable random variables is square integrable. -/
lemma memLp_tripleMk {X : Ω → Vec n} {Y : Ω → Vec m} {Z : Ω → Mat m d} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    MemLp (fun ω => Triple.mk (X ω) (Y ω) (Z ω)) 2 P := by
  refine ((hX.norm.add hY.norm).add hZ.norm).of_le
    (Triple.continuous_mk.comp_aestronglyMeasurable (hX.1.prodMk (hY.1.prodMk hZ.1)))
    (ae_of_all _ fun ω => ?_)
  refine (Triple.norm_mk_le _ _ _).trans ?_
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact le_abs_self _

/-- `𝔼|Θ₁ - Θ₂|² ≤ 𝔼|X₁ - X₂|² + 𝔼|Y₁ - Y₂|² + 𝔼|Z₁ - Z₂|²` for the triples
`Θᵢ = (Xᵢ, Yᵢ, Zᵢ)`. -/
lemma meanSq_tripleMk_sub_le {X₁ X₂ : Ω → Vec n} {Y₁ Y₂ : Ω → Vec m} {Z₁ Z₂ : Ω → Mat m d}
    (hX : AEStronglyMeasurable (fun ω => X₁ ω - X₂ ω) P)
    (hY : AEStronglyMeasurable (fun ω => Y₁ ω - Y₂ ω) P) :
    meanSq P (fun ω => Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω) - Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω))
      ≤ meanSq P (fun ω => X₁ ω - X₂ ω) + meanSq P (fun ω => Y₁ ω - Y₂ ω)
        + meanSq P (fun ω => Z₁ ω - Z₂ ω) := by
  unfold meanSq
  beta_reduce
  calc ∫⁻ ω, ‖Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω) - Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω)‖ₑ ^ 2 ∂P
      = ∫⁻ ω, (‖X₁ ω - X₂ ω‖ₑ ^ 2 + ‖Y₁ ω - Y₂ ω‖ₑ ^ 2) + ‖Z₁ ω - Z₂ ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr fun ω => ?_
        simp only [Triple.mk_sub, enorm_sq_eq_ofReal, Triple.norm_sq_mk]
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        have h1 : AEMeasurable (fun ω => ‖X₁ ω - X₂ ω‖ₑ ^ 2 + ‖Y₁ ω - Y₂ ω‖ₑ ^ 2) P :=
          (hX.enorm.pow_const 2).add (hY.enorm.pow_const 2)
        rw [lintegral_add_left' h1, lintegral_add_left' (hX.enorm.pow_const 2)]

/-- For a coefficient `φ(ω, ·, ·)` that is Lipschitz in the state and the law with constant `L`
for almost every `ω`, `𝔼|φ(X₁, ℙ_{X₁}) - φ(X₂, ℙ_{X₂})|² ≤ 4 L² 𝔼|X₁ - X₂|²`. -/
lemma meanSq_sub_le_of_isLipschitzW2 [IsProbabilityMeasure P] {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] {L : ℝ} {φ : Ω → E → Measure E → F}
    (hφ : ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω)) {X₁ X₂ : Ω → E} (h₁ : MemLp X₁ 2 P)
    (h₂ : MemLp X₂ 2 P) :
    meanSq P (fun ω => φ ω (X₁ ω) (law P X₁) - φ ω (X₂ ω) (law P X₂))
      ≤ ENNReal.ofReal (4 * L ^ 2) * meanSq P (fun ω => X₁ ω - X₂ ω) := by
  set w := (wasserstein2 (law P X₁) (law P X₂)).toReal
  have hw : ENNReal.ofReal (w ^ 2) ≤ meanSq P (fun ω => X₁ ω - X₂ ω) := by
    rw [meanSq_eq_ofReal_integral (X := fun ω => X₁ ω - X₂ ω) (h₁.sub h₂)]
    exact ENNReal.ofReal_le_ofReal (toReal_wasserstein2_law_sq_le h₁ h₂)
  have hpt : ∀ᵐ ω ∂P, ‖φ ω (X₁ ω) (law P X₁) - φ ω (X₂ ω) (law P X₂)‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * L ^ 2) * (‖X₁ ω - X₂ ω‖ₑ ^ 2 + ENNReal.ofReal (w ^ 2)) := by
    filter_upwards [hφ] with ω hω
    have h := hω (X₁ ω) (X₂ ω) (law P X₁) (law_mem_P2 h₁) (law P X₂) (law_mem_P2 h₂)
    have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
    have hsq : ‖φ ω (X₁ ω) (law P X₁) - φ ω (X₂ ω) (law P X₂)‖ ^ 2
        ≤ 2 * L ^ 2 * (‖X₁ ω - X₂ ω‖ ^ 2 + w ^ 2) := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith [sq_nonneg (‖X₁ ω - X₂ ω‖ - w), sq_nonneg L, norm_nonneg (X₁ ω - X₂ ω)]
    simp only [enorm_sq_eq_ofReal]
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold meanSq at hw ⊢
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
    lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal (2 * L ^ 2) * (∫⁻ ω, ‖X₁ ω - X₂ ω‖ₑ ^ 2 ∂P + ENNReal.ofReal (w ^ 2))
      ≤ ENNReal.ofReal (2 * L ^ 2) * (∫⁻ ω, ‖X₁ ω - X₂ ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖X₁ ω - X₂ ω‖ₑ ^ 2 ∂P) := by gcongr
    _ = ENNReal.ofReal (4 * L ^ 2) * ∫⁻ ω, ‖X₁ ω - X₂ ω‖ₑ ^ 2 ∂P := by
      rw [← two_mul, ← mul_assoc]
      congr 1
      rw [show (4 : ℝ) * L ^ 2 = 2 * (2 * L ^ 2) by ring]
      simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
      ring

variable {𝓕 : Filtration ℝ m0} {T : ℝ} {N : ℕ} {W : Fin (N + 1) → Ω → Vec d}

/-- The triple `Θ_i` of a tuple in `𝒮_N` is square integrable. -/
lemma InSN.memLp_Θ {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) (i : Fin N) :
    MemLp (u.Θ i) 2 P :=
  memLp_tripleMk (hu.X i.castSucc).2 (hu.Y i.castSucc).2 (hu.Z i).2

/-- The triple `Θ_i` of a tuple in `𝒮_N` is measurable for `𝓕_{t_i}`. -/
lemma InSN.stronglyMeasurable_Θ {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) (i : Fin N) :
    StronglyMeasurable[𝓕 (gridTime T N i)] (u.Θ i) :=
  stronglyMeasurable_tripleMk (hu.X i.castSucc).1 (hu.Y i.castSucc).1 (hu.Z i).1

end MVFBSDE
