/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.Drift
import MVFBSDEContinuous.Equation
import MVFBSDE.Coupling

/-!
# The coefficients along the solution against their grid values

For a coefficient `φ` of the generator, Lipschitz in the state and the law with constant `L`
(Assumption (H.1)(2)) and with time modulus `ρ` (Assumption (H.2)),
`|φ(s, θ, μ) - φ(t, θ', μ')|² ≤ 2 ρ(τ)² + 4 L² (|θ - θ'|² + 𝒲₂(μ, μ')²)` for `|s - t| ≤ τ`; and
the integrated form of this bound along a process `Θ` on a cell of the grid, with
`𝒲₂(ℙ_{Θ_s}, ℙ_{θ'})² ≤ 𝔼|Θ_s - θ'|²`.

* `coeff_sq_le`: the pointwise bound.
* `coeffMajorant`: the majorant `∫_I (2 ρ(τ)² + 4 L² (|Θ_s - θ'|² + 𝔼|Θ_s - θ'|²)) ds`.
* `ae_lintegral_coeff_le`, `lintegral_coeffMajorant`: the bound along `Θ`, and the integral
  of the majorant.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

lemma add_sq_le_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 2)) ![a, b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_univ,
    Fintype.card_fin] at h
  simpa [mul_add] using h

variable {n m d : ℕ}

/-- **The coefficient bound.** For a coefficient with time modulus `ρ` and Lipschitz constant
`L ≥ 0` in the state and the law on `[0, T]`, times `s, t ∈ [0, T]` with `|s - t| ≤ τ` and laws
`μ, μ' ∈ 𝒫₂`: `|φ(s, θ, μ) - φ(t, θ', μ')|² ≤ 2 ρ(τ)² + 4 L² (|θ - θ'|² + 𝒲₂(μ, μ')²)`. -/
lemma coeff_sq_le {F : Type*} [NormedAddCommGroup F] {L : ℝ} (hL : 0 ≤ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : Monotone ρ) {T τ : ℝ}
    {φ : ℝ → Triple n m d → Measure (Triple n m d) → F}
    (hH2 : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖φ t θ μ - φ s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|))
    (hLip : ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ t))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hst : |s - t| ≤ τ)
    (θ θ' : Triple n m d) {μ μ' : Measure (Triple n m d)} (hμ : μ ∈ P2 _) (hμ' : μ' ∈ P2 _) :
    ‖φ s θ μ - φ t θ' μ'‖ₑ ^ 2 ≤ 2 * ρ (ENNReal.ofReal τ) ^ 2
      + ENNReal.ofReal (4 * L ^ 2) * (‖θ - θ'‖ₑ ^ 2 + wasserstein2 μ μ' ^ 2) := by
  have hw : wasserstein2 μ μ' ≠ ∞ := (wasserstein2_lt_top hμ hμ').ne
  set w := (wasserstein2 μ μ').toReal with hw_def
  have h1 : ‖φ s θ μ - φ t θ μ‖ₑ ≤ ρ (ENNReal.ofReal τ) :=
    (hH2 s hs t ht θ μ hμ).trans (hρ (ENNReal.ofReal_le_ofReal hst))
  have h2 : ‖φ t θ μ - φ t θ' μ'‖ₑ ≤ ENNReal.ofReal (L * (‖θ - θ'‖ + w)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hLip t ht θ θ' μ hμ μ' hμ')
  have htri : ‖φ s θ μ - φ t θ' μ'‖ₑ ≤ ‖φ s θ μ - φ t θ μ‖ₑ + ‖φ t θ μ - φ t θ' μ'‖ₑ := by
    rw [show φ s θ μ - φ t θ' μ' = (φ s θ μ - φ t θ μ) + (φ t θ μ - φ t θ' μ') by abel]
    exact enorm_add_le _ _
  have hy : 2 * ENNReal.ofReal (L * (‖θ - θ'‖ + w)) ^ 2
      ≤ ENNReal.ofReal (4 * L ^ 2) * (‖θ - θ'‖ₑ ^ 2 + wasserstein2 μ μ' ^ 2) := by
    have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
    have ew : wasserstein2 μ μ' ^ 2 = ENNReal.ofReal (w ^ 2) := by
      rw [ENNReal.ofReal_pow hw0, hw_def, ENNReal.ofReal_toReal hw]
    calc 2 * ENNReal.ofReal (L * (‖θ - θ'‖ + w)) ^ 2
        = ENNReal.ofReal (2 * (L * (‖θ - θ'‖ + w)) ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_pow (by positivity)]
      _ ≤ ENNReal.ofReal (4 * L ^ 2 * (‖θ - θ'‖ ^ 2 + w ^ 2)) :=
          ENNReal.ofReal_le_ofReal (by
            nlinarith [sq_nonneg (‖θ - θ'‖ - w), sq_nonneg L, norm_nonneg (θ - θ')])
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
            (by positivity), ← enorm_sq_eq_ofReal, ew]
  calc ‖φ s θ μ - φ t θ' μ'‖ₑ ^ 2
      ≤ (ρ (ENNReal.ofReal τ) + ENNReal.ofReal (L * (‖θ - θ'‖ + w))) ^ 2 := by
        gcongr
        exact htri.trans (add_le_add h1 h2)
    _ ≤ 2 * ρ (ENNReal.ofReal τ) ^ 2 + 2 * ENNReal.ofReal (L * (‖θ - θ'‖ + w)) ^ 2 :=
        add_sq_le_two _ _
    _ ≤ _ := by gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The majorant `∫_I (2 r² + c (|Θ_s - θ'|² + 𝔼|Θ_s - θ'|²)) ds` of the integrated coefficient
error on a set of times `I`, for a jointly measurable `Θ` and a random triple `θ'`. -/
def coeffMajorant (P : Measure Ω) (I : Set ℝ) (r c : ℝ≥0∞) (Θ : Ω × ℝ → Triple n m d)
    (θ' : Ω → Triple n m d) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in I, (2 * r ^ 2 + c * (‖Θ (ω, s) - θ' ω‖ₑ ^ 2
    + ∫⁻ ω', ‖Θ (ω', s) - θ' ω'‖ₑ ^ 2 ∂P))

lemma measurable_coeffMajorant (I : Set ℝ) (r c : ℝ≥0∞) {Θ : Ω × ℝ → Triple n m d}
    (hΘ : Measurable Θ) {θ' : Ω → Triple n m d} (hθ' : Measurable θ') :
    Measurable (coeffMajorant P I r c Θ θ') := by
  have hD : Measurable fun p : Ω × ℝ => ‖Θ p - θ' p.1‖ₑ ^ 2 :=
    (hΘ.sub (hθ'.comp measurable_fst)).enorm.pow_const 2
  have hM : Measurable fun s : ℝ => ∫⁻ ω', ‖Θ (ω', s) - θ' ω'‖ₑ ^ 2 ∂P :=
    hD.lintegral_prod_left'
  refine Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ => 2 * r ^ 2 + c * (‖Θ p - θ' p.1‖ₑ
    ^ 2 + ∫⁻ ω', ‖Θ (ω', p.2) - θ' ω'‖ₑ ^ 2 ∂P)) ?_
  exact measurable_const.add (measurable_const.mul (hD.add (hM.comp measurable_snd)))

/-- The integral of the majorant: `2 r² |I| + 2 c 𝔼 ∫_I |Θ_s - θ'|² ds`. -/
lemma lintegral_coeffMajorant (I : Set ℝ) (r c : ℝ≥0∞)
    {Θ : Ω × ℝ → Triple n m d} (hΘ : Measurable Θ) {θ' : Ω → Triple n m d}
    (hθ' : Measurable θ') :
    ∫⁻ ω, coeffMajorant P I r c Θ θ' ω ∂P
      = 2 * r ^ 2 * volume I + 2 * c * ∫⁻ ω, ∫⁻ s in I, ‖Θ (ω, s) - θ' ω‖ₑ ^ 2 ∂volume ∂P := by
  have hD : Measurable fun p : Ω × ℝ => ‖Θ p - θ' p.1‖ₑ ^ 2 :=
    (hΘ.sub (hθ'.comp measurable_fst)).enorm.pow_const 2
  have hM : Measurable fun s : ℝ => ∫⁻ ω', ‖Θ (ω', s) - θ' ω'‖ₑ ^ 2 ∂P :=
    hD.lintegral_prod_left'
  have hDs : ∀ ω, Measurable fun s => ‖Θ (ω, s) - θ' ω‖ₑ ^ 2 := fun ω =>
    hD.comp measurable_prodMk_left
  have hswap : ∫⁻ ω, ∫⁻ s in I, ‖Θ (ω, s) - θ' ω‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ s in I, ∫⁻ ω', ‖Θ (ω', s) - θ' ω'‖ₑ ^ 2 ∂P ∂volume :=
    lintegral_lintegral_swap (hD.comp measurable_id).aemeasurable
  have hinner : ∀ ω, coeffMajorant P I r c Θ θ' ω = 2 * r ^ 2 * volume I
      + c * ((∫⁻ s in I, ‖Θ (ω, s) - θ' ω‖ₑ ^ 2)
        + ∫⁻ s in I, ∫⁻ ω', ‖Θ (ω', s) - θ' ω'‖ₑ ^ 2 ∂P) := by
    intro ω
    unfold coeffMajorant
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      lintegral_const_mul c (f := fun s => ‖Θ (ω, s) - θ' ω‖ₑ ^ 2
        + ∫⁻ ω', ‖Θ (ω', s) - θ' ω'‖ₑ ^ 2 ∂P) ((hDs ω).add hM), lintegral_add_left (hDs ω)]
  have hmeas : Measurable fun ω => ∫⁻ s in I, ‖Θ (ω, s) - θ' ω‖ₑ ^ 2 :=
    hD.lintegral_prod_right'
  simp_rw [hinner]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul c (f := fun ω => (∫⁻ s in I, ‖Θ (ω, s) - θ' ω‖ₑ ^ 2)
      + ∫⁻ s in I, ∫⁻ ω', ‖Θ (ω', s) - θ' ω'‖ₑ ^ 2 ∂P) (by exact hmeas.add measurable_const),
    lintegral_add_right _ measurable_const,
    lintegral_const, measure_univ, mul_one, ← hswap]
  ring

/-- **The coefficient along a process.** For almost every `ω` the coefficient `φ(ω, ·)` has time
modulus `ρ` and Lipschitz constant `L`; `Θ` agrees on a set of times `I ⊆ [0, T]` with a jointly
measurable `Θe`, has law in `𝒫₂` at almost every time of `I`, and `|s - t₀| ≤ τ` on `I`. Then
almost surely `∫_I |φ(s, Θ_s, ℙ_{Θ_s}) - φ(t₀, θ', ℙ_{θ'})|² ds` is at most the majorant. -/
lemma ae_lintegral_coeff_le {F : Type*} [NormedAddCommGroup F]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F} {L : ℝ} (hL : 0 ≤ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : Monotone ρ) {T τ : ℝ}
    (hgood : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖φ ω t θ μ - φ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    {I : Set ℝ} (hI : MeasurableSet I) (hIT : I ⊆ Set.Icc 0 T) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hτ : ∀ s ∈ I, |s - t₀| ≤ τ)
    (Θ : ℝ → Ω → Triple n m d) (Θe : Ω × ℝ → Triple n m d) (hΘm : Measurable Θe)
    (hΘe : ∀ s ∈ I, ∀ ω, Θ s ω = Θe (ω, s))
    (hP2 : ∀ᵐ s ∂volume.restrict I, law P (Θ s) ∈ P2 (Triple n m d))
    (θ' : Ω → Triple n m d) (hθ' : Measurable θ') (hθ'P2 : law P θ' ∈ P2 (Triple n m d)) :
    ∀ᵐ ω ∂P, ∫⁻ s in I, ‖φ ω s (Θ s ω) (law P (Θ s)) - φ ω t₀ (θ' ω) (law P θ')‖ₑ ^ 2
      ≤ coeffMajorant P I (ρ (ENNReal.ofReal τ)) (ENNReal.ofReal (4 * L ^ 2)) Θe θ' ω := by
  filter_upwards [hgood] with ω hω
  refine lintegral_mono_ae ?_
  filter_upwards [hP2, ae_restrict_mem hI] with s hs hsI
  refine (coeff_sq_le hL hρ hω.1 hω.2 (hIT hsI) ht₀ (hτ s hsI) _ _ hs hθ'P2).trans ?_
  have hΘs : Θ s = fun ω' => Θe (ω', s) := funext fun ω' => hΘe s hsI ω'
  have hW := wasserstein2_law_sq_le (P := P) (X₁ := Θ s) (X₂ := θ')
    (by rw [hΘs]; exact (hΘm.comp measurable_prodMk_right).aemeasurable) hθ'.aemeasurable
  rw [hΘe s hsI ω]
  gcongr
  refine hW.trans_eq ?_
  unfold meanSq
  rw [hΘs]

end MVFBSDE.ItoStep
