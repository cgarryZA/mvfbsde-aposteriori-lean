/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.WellPosedStability
import MVFBSDEContinuous.Bridges.EnergyBridge
import MVFBSDEContinuous.Acceptance.Section4Paper
import MVFBSDEContinuous.Acceptance.WellPosedUnique
import MVFBSDEContinuous.Bridges.IntegrabilityReading

/-!
# Uniqueness for the MV-FBSDE (1.1) under (H.1)

`fbsde_unique_measurable`: two solutions `(X, Y, Z)`, `(X', Y', Z')` of (1.1) in
`PaperSolutionAE` from one initial value agree, under (H.1), adapted coefficients, the joint
measurability of the coefficients that (H.1)'s preamble prints, and `b(·, ·, 0, δ₀) ∈ ℳ²`.

The differences `δX = X - X'` and `δY = Y - Y'` are square-integrable Itô processes on `[0, T]`
(`Bridges/EnergyBridge.lean`). The expected product identity of LevyStochCalc for
`⟪G δX_t, δY_t⟫` on `[0, T]`, the terminal and the coefficient inequalities of (H.1)(1) give
`α 𝔼|G δX_T|² + β₁ ∫_0^T (𝔼|G^* δY|² + 𝔼|G^* δZ|²) + β₂ ∫_0^T 𝔼|G δX|² ≤ 0`
(`monotone_bound`). The conditions of (H.1)(1) on the constants leave two cases:

* `0 < β₁` and `G` of rank `m`: `δY = 0`, `δZ = 0` at almost every time, and the exponentially
  weighted energy identity for `δX` with the Lipschitz bounds of (H.1)(2) gives `δX = 0`
  (`forward_gronwall`);
* `0 < α`, `0 < β₂` and `G` of rank `n`: `δX = 0` at almost every time and at `T`, and the
  weighted energy identity for `δY` gives `δY = 0`, `δZ = 0` (`backward_gronwall`).

In both cases the triples agree `dt ⊗ dP`-almost everywhere, and the two equations of (1.1) give
the agreement at every time (`eq_of_ae_eq`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MVFBSDE.ItoStep
open scoped ENNReal NNReal RealInnerProductSpace

namespace MVFBSDE

set_option linter.unusedSectionVars false

namespace Acceptance

section Measurability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {𝓕 : Filtration ℝ m0}
  {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- **A jointly measurable coefficient along an `ℳ²` triple.** If
`(ω, s, θ, μ) ↦ 1_{[0, T]}(s) φ(ω, s, θ, μ)` is measurable, `𝒫₂` carrying the Borel σ-algebra of
`𝒲₂`, then `(ω, s) ↦ φ(ω, s, Θ_s(ω), ℙ_{Θ_s})` is almost everywhere strongly measurable for
`P ⊗ dt` on `Ω × [0, T]`. -/
theorem aestronglyMeasurable_alongSol {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    (hφ : Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
      fun q : (Ω × ℝ) × (Triple n m d × {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
        (Set.Icc 0 T).indicator (fun s => φ q.1.1 s q.2.1 q.2.2.1) q.1.2)
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) :
    AEStronglyMeasurable (fun p : Ω × ℝ => alongSol P φ X Y Z p.2 p.1)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  set Θe : Ω × ℝ → Triple n m d := tripleExt T X Y Z with hΘe
  have hΘm : Measurable Θe := measurable_tripleExt hX.measurable hY.measurable hZ.measurable
  set ν : ℝ → Measure (Triple n m d) := fun s => law P fun ω => Θe (ω, s) with hνdef
  have hν : Measurable ν := measurable_law_section hΘm
  set good : Set ℝ := {s | ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ν s) < ∞} with hgood
  have hgoodm : MeasurableSet good :=
    measurableSet_lt ((Measure.measurable_lintegral
      (measurable_enorm.pow_const 2)).comp hν) measurable_const
  have hνP2 : ∀ s ∈ good, ν s ∈ P2 (Triple n m d) := fun s hs =>
    ⟨Measure.isProbabilityMeasure_map (hΘm.comp measurable_prodMk_right).aemeasurable, hs⟩
  set ν' : ℝ → Measure (Triple n m d) := fun s => if s ∈ good then ν s else Measure.dirac 0
    with hν'def
  have hν'm : Measurable ν' := Measurable.ite hgoodm hν measurable_const
  have hν'P2 : ∀ s, ν' s ∈ P2 (Triple n m d) := by
    intro s
    by_cases hs : s ∈ good
    · simp only [hν'def, if_pos hs]; exact hνP2 s hs
    · simp only [hν'def, if_neg hs]; exact dirac_zero_mem_P2
  set νP : ℝ → {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)} := fun s => ⟨ν' s, hν'P2 s⟩
    with hνPdef
  have hνPm : Measurable νP := hν'm.subtype_mk
  have hle : p2W2Borel n m d ≤ (inferInstance : MeasurableSpace
      {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) := by
    rw [p2W2Borel_eq]
    exact w2Borel_le _
  have hνPw : Measurable[_, p2W2Borel n m d] νP := hνPm.mono le_rfl hle
  have hq : Measurable[_, (inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
      fun p : Ω × ℝ => (p, (Θe p, νP p.2)) :=
    measurable_id.prodMk (hΘm.prodMk (hνPw.comp measurable_snd))
  have hF := hφ.comp hq
  refine hF.aestronglyMeasurable.congr ?_
  have hgoodae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ∈ Set.Icc 0 T ∧ s ∈ good := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hX.ae_memLp, hY.ae_memLp, hZ.ae_memLp]
      with s hs h1 h2 h3
    refine ⟨hs, ?_⟩
    have hΘs : (fun ω => Θe (ω, s)) = tripleProcess X Y Z s := funext fun ω =>
      (tripleProcess_eq_tripleExt X Y Z hs ω).symm
    have h := (law_mem_P2 (memLp_tripleProcess h1 h2 h3)).2
    simp only [hgood, Set.mem_setOf_eq, hνdef, hΘs]
    exact h
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hgoodae] with p hp
  obtain ⟨hs, hg⟩ := hp
  have hΘs : (fun ω => Θe (ω, p.2)) = tripleProcess X Y Z p.2 := funext fun ω =>
    (tripleProcess_eq_tripleExt X Y Z hs ω).symm
  simp only [Function.comp_def, Set.indicator_of_mem hs, hνPdef, hν'def, if_pos hg, hνdef, hΘs,
    alongSol]
  rw [tripleProcess_eq_tripleExt X Y Z hs p.1]

end Measurability

section Gronwall

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ℱ : Filtration ℝ m0} {T : ℝ}

/-- A nonnegative function integrable on `[0, T]` whose product with `e^{βs}` has integral at
most `0` vanishes almost everywhere on `[0, T]`. -/
lemma ae_eq_zero_of_integral_exp_mul_le {u : ℝ → ℝ} (hu : IntegrableOn u (Set.Icc 0 T))
    (hu0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), 0 ≤ u s) (β : ℝ)
    (h : ∫ s in Set.Icc 0 T, Real.exp (β * s) * u s ≤ 0) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), u s = 0 := by
  have hint : IntegrableOn (fun s => Real.exp (β * s) * u s) (Set.Icc 0 T) :=
    hu.continuousOn_mul (by fun_prop) isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] fun s => Real.exp (β * s) * u s := by
    filter_upwards [hu0] with s hs
    exact mul_nonneg (Real.exp_pos _).le hs
  have h0 := le_antisymm h (integral_nonneg_of_ae hnn)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae hnn hint] at h0
  filter_upwards [h0] with s hs
  exact (mul_eq_zero.1 hs).resolve_left (Real.exp_pos _).ne'

/-- **Gronwall's argument for a forward Itô process.** If `X = X₀ + ∫ a ds + M` on `[0, T]` with
`X₀ = 0`, `𝔼|M_t|² = 𝔼 ∫_0^t |H|²` and `2 𝔼⟪X_s, a_s⟫ + 𝔼|H_s|² ≤ C 𝔼|X_s|²` at almost every
time, then `𝔼|X_s|² = 0` at almost every `s ∈ [0, T]`. -/
theorem forward_gronwall (hT : 0 < T) {X a M : ℝ → Ω → E} {X₀ : Ω → E} {H : ℝ → Ω → F}
    (hX : LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn ℱ P T X X₀ a M)
    (hM : LevyStochCalc.Ito.FiniteHorizon.HasPolarisedIsometryOn P T M M H H)
    (hX₀ : X₀ =ᵐ[P] 0) (hxint : IntegrableOn (fun s => ∫ ω, ‖X s ω‖ ^ 2 ∂P) (Set.Icc 0 T))
    {C : ℝ} (hbound : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P ≤ C * ∫ ω, ‖X s ω‖ ^ 2 ∂P) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∫ ω, ‖X s ω‖ ^ 2 ∂P = 0 := by
  set β : ℝ := -(C + 1) with hβ
  have hid := LevyStochCalc.Ito.FiniteHorizon.exp_mul_integral_norm_sq_eq hX hM hT le_rfl β
  have h0 : ∫ ω, ‖X₀ ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hX₀.mono fun ω hω => by simp [hω])]
    simp
  have hr1 : IntegrableOn (fun s => 2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P) (Set.Icc 0 T) :=
    (LevyStochCalc.Ito.FiniteHorizon.integrableOn_rate hX hX hT.le le_rfl).congr_fun
      (fun s _ => LevyStochCalc.Ito.FiniteHorizon.integral_inner_add_inner_eq s) measurableSet_Icc
  have hr2 : IntegrableOn (fun s => ∫ ω, ‖H s ω‖ ^ 2 ∂P) (Set.Icc 0 T) :=
    ((memLp_two_iff_integrable_sq_norm hM.integrand_left.1).1 hM.integrand_left).integral_prod_right
  have hI1 : IntegrableOn (fun s => Real.exp (β * s) * (β * ∫ ω, ‖X s ω‖ ^ 2 ∂P
      + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P))) (Set.Icc 0 T) :=
    IntegrableOn.continuousOn_mul (by fun_prop)
      (show IntegrableOn (fun s => β * ∫ ω, ‖X s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P)) (Set.Icc 0 T) volume from
        (hxint.const_mul β).add (hr1.add hr2)) isCompact_Icc
  have hI2 : IntegrableOn (fun s => -(Real.exp (β * s) * ∫ ω, ‖X s ω‖ ^ 2 ∂P)) (Set.Icc 0 T) :=
    (hxint.continuousOn_mul (by fun_prop) isCompact_Icc).neg
  have hle : ∫ s in Set.Icc 0 T, Real.exp (β * s) * (β * ∫ ω, ‖X s ω‖ ^ 2 ∂P
      + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P))
      ≤ ∫ s in Set.Icc 0 T, -(Real.exp (β * s) * ∫ ω, ‖X s ω‖ ^ 2 ∂P) := by
    refine setIntegral_mono_ae_restrict hI1 hI2 ?_
    filter_upwards [hbound] with s hs
    have he := (Real.exp_pos (β * s)).le
    have : β * ∫ ω, ‖X s ω‖ ^ 2 ∂P + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P)
        ≤ -∫ ω, ‖X s ω‖ ^ 2 ∂P := by rw [hβ]; linarith
    calc Real.exp (β * s) * (β * ∫ ω, ‖X s ω‖ ^ 2 ∂P
          + (2 * ∫ ω, ⟪X s ω, a s ω⟫ ∂P + ∫ ω, ‖H s ω‖ ^ 2 ∂P))
        ≤ Real.exp (β * s) * -∫ ω, ‖X s ω‖ ^ 2 ∂P := mul_le_mul_of_nonneg_left this he
      _ = _ := by ring
  have hT0 : 0 ≤ Real.exp (β * T) * ∫ ω, ‖X T ω‖ ^ 2 ∂P :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)
  rw [integral_neg] at hle
  refine ae_eq_zero_of_integral_exp_mul_le hxint
    (Eventually.of_forall fun s => integral_nonneg fun _ => sq_nonneg _) β ?_
  linarith

/-- **Gronwall's argument for a backward Itô process.** If `Y = Y₀ + ∫ a ds + N` on `[0, T]`
with `Y_T = 0`, `𝔼|N_t|² = 𝔼 ∫_0^t |K|²` and `2 𝔼⟪Y_s, a_s⟫ ≥ -C 𝔼|Y_s|² - 𝔼|K_s|² / 2` at
almost every time, then `𝔼|Y_s|² = 0` and `𝔼|K_s|² = 0` at almost every `s ∈ [0, T]`. -/
theorem backward_gronwall (hT : 0 < T) {Y a N : ℝ → Ω → E} {Y₀ : Ω → E} {K : ℝ → Ω → F}
    (hY : LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn ℱ P T Y Y₀ a N)
    (hN : LevyStochCalc.Ito.FiniteHorizon.HasPolarisedIsometryOn P T N N K K)
    (hYT : Y T =ᵐ[P] 0) (hyint : IntegrableOn (fun s => ∫ ω, ‖Y s ω‖ ^ 2 ∂P) (Set.Icc 0 T))
    {C : ℝ} (hbound : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      -(C * ∫ ω, ‖Y s ω‖ ^ 2 ∂P) - (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2 ≤ 2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∫ ω, ‖Y s ω‖ ^ 2 ∂P = 0 ∧ ∫ ω, ‖K s ω‖ ^ 2 ∂P = 0 := by
  set β : ℝ := C + 1 with hβ
  have hid := LevyStochCalc.Ito.FiniteHorizon.exp_mul_integral_norm_sq_eq hY hN hT le_rfl β
  have hT0 : ∫ ω, ‖Y T ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hYT.mono fun ω hω => by simp [hω])]
    simp
  have hr1 : IntegrableOn (fun s => 2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P) (Set.Icc 0 T) :=
    (LevyStochCalc.Ito.FiniteHorizon.integrableOn_rate hY hY hT.le le_rfl).congr_fun
      (fun s _ => LevyStochCalc.Ito.FiniteHorizon.integral_inner_add_inner_eq s) measurableSet_Icc
  have hr2 : IntegrableOn (fun s => ∫ ω, ‖K s ω‖ ^ 2 ∂P) (Set.Icc 0 T) :=
    ((memLp_two_iff_integrable_sq_norm hN.integrand_left.1).1 hN.integrand_left).integral_prod_right
  set u : ℝ → ℝ := fun s => ∫ ω, ‖Y s ω‖ ^ 2 ∂P + (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2 with hu
  have huint : IntegrableOn u (Set.Icc 0 T) :=
    show IntegrableOn (fun s => ∫ ω, ‖Y s ω‖ ^ 2 ∂P + (∫ ω, ‖K s ω‖ ^ 2 ∂P) / 2) (Set.Icc 0 T)
      from hyint.add (hr2.div_const 2)
  have hI1 : IntegrableOn (fun s => Real.exp (β * s) * (β * ∫ ω, ‖Y s ω‖ ^ 2 ∂P
      + (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P))) (Set.Icc 0 T) :=
    IntegrableOn.continuousOn_mul (by fun_prop)
      (show IntegrableOn (fun s => β * ∫ ω, ‖Y s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P)) (Set.Icc 0 T) volume from
        (hyint.const_mul β).add (hr1.add hr2)) isCompact_Icc
  have hI2 : IntegrableOn (fun s => Real.exp (β * s) * u s) (Set.Icc 0 T) :=
    huint.continuousOn_mul (by fun_prop) isCompact_Icc
  have hle : ∫ s in Set.Icc 0 T, Real.exp (β * s) * u s
      ≤ ∫ s in Set.Icc 0 T, Real.exp (β * s) * (β * ∫ ω, ‖Y s ω‖ ^ 2 ∂P
        + (2 * ∫ ω, ⟪Y s ω, a s ω⟫ ∂P + ∫ ω, ‖K s ω‖ ^ 2 ∂P)) := by
    refine setIntegral_mono_ae_restrict hI2 hI1 ?_
    filter_upwards [hbound] with s hs
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (β * s)).le
    simp only [hu, hβ]
    linarith
  have hY0 : 0 ≤ ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hfin : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), u s = 0 := by
    refine ae_eq_zero_of_integral_exp_mul_le huint (Eventually.of_forall fun s => ?_) β ?_
    · exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two)
    · rw [hT0, mul_zero] at hid
      linarith
  filter_upwards [hfin] with s hs
  have h1 : 0 ≤ ∫ ω, ‖Y s ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ ω, ‖K s ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  simp only [hu] at hs
  constructor <;> linarith

end Gronwall

section Agreement

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {ξ₀ : Ω → Vec n} {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

/-- Two `ℳ²` processes that agree almost surely at almost every time of `[0, T]` agree
`P ⊗ dt`-almost everywhere on `Ω × [0, T]`. -/
lemma ae_extendByZero_eq_of_ae {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {𝓕 : Filtration ℝ m0} {U U' : ℝ → Ω → F}
    (hU : InM2 P 𝓕 T U) (hU' : InM2 P 𝓕 T U')
    (h : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), U s =ᵐ[P] U' s) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      extendByZero T U p.2 p.1 = extendByZero T U' p.2 p.1 := by
  have hA : MeasurableSet {p : Ω × ℝ | extendByZero T U p.2 p.1 = extendByZero T U' p.2 p.1} :=
    measurableSet_eq_fun hU.measurable hU'.measurable
  rw [ae_iff, ← Set.compl_setOf, Measure.prod_apply_symm hA.compl]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with s hs hsI
  have h1 := ae_iff.1 hs
  refine le_antisymm ((measure_mono fun ω hω => ?_).trans_eq h1) bot_le
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq, extendByZero,
    Set.indicator_of_mem hsI] at hω
  exact hω

/-- A process with a jointly measurable extension by zero that agrees with an almost everywhere
strongly measurable one along almost every path agrees with it `P ⊗ dt`-almost everywhere on
`Ω × [0, T]`. -/
lemma ae_prod_eq_of_aeEqOn {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {U V : ℝ → Ω → F}
    (hU : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1)
    (hV : AEStronglyMeasurable (fun p : Ω × ℝ => V p.2 p.1)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (h : AeEqOn P T U V) :
    (fun p : Ω × ℝ => U p.2 p.1) =ᵐ[P.prod (volume.restrict (Set.Icc (0 : ℝ) T))]
      fun p => V p.2 p.1 := by
  have hV'm := hV.stronglyMeasurable_mk
  have hVV' := hV.ae_eq_mk
  have hA : MeasurableSet {p : Ω × ℝ | extendByZero T U p.2 p.1 = hV.mk _ p} :=
    measurableSet_eq_fun hU hV'm.measurable
  have h1 : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      extendByZero T U p.2 p.1 = hV.mk _ p := by
    rw [Measure.ae_prod_iff_ae_ae hA]
    filter_upwards [h, Measure.ae_ae_of_ae_prod hVV'] with ω h1 h2
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Icc] with s hs1 hs2 hs
    simp only [extendByZero, Set.indicator_of_mem hs]
    rw [hs1]
    exact hs2
  filter_upwards [h1, hVV', Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Icc)] with p h1 h2 hp
  simp only [extendByZero, Set.indicator_of_mem hp] at h1
  rw [h1, h2]

/-- **Agreement at every time from agreement at almost every time.** For two solutions of (1.1)
in `PaperSolutionAE` from one initial value and a generator Lipschitz as in (H.1)(2), if the
three components agree almost surely at almost every time of `[0, T]`, then `X` and `Y` agree
almost surely at every `t ∈ [0, T]` and `Z` agrees `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
theorem eq_of_ae_eq (hT : 0 < T) (h : PaperSolutionAE S ξ₀ gen X Y Z)
    (h' : PaperSolutionAE S ξ₀ gen X' Y' Z') {L : ℝ} (hlip : LipschitzH1 P T gen L)
    (hX0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), X s =ᵐ[P] X' s)
    (hY0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), Y s =ᵐ[P] Y' s)
    (hZ0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), Z s =ᵐ[P] Z' s) :
    (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t) ∧ (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Y' t) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t ω = Z' t ω := by
  have hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hlip.ae.mono fun ω hω t ht => (hω.1 t ht).1
  have hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hlip.ae.mono fun ω hω t ht => (hω.1 t ht).2.1
  have hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hlip.ae.mono fun ω hω t ht => (hω.1 t ht).2.2
  have hXe := ae_extendByZero_eq_of_ae h.X_mem h'.X_mem hX0
  have hYe := ae_extendByZero_eq_of_ae h.Y_mem h'.Y_mem hY0
  have hZe := ae_extendByZero_eq_of_ae h.Z_mem h'.Z_mem hZ0
  have h0 : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      tripleExt T X Y Z p = tripleExt T X' Y' Z' p := by
    filter_upwards [hXe, hYe, hZe] with p h1 h2 h3
    simp only [tripleExt, h1, h2, h3]
  have hb0 := Measure.ae_ae_of_ae_prod (ae_alongSol_sub_eq_zero (φ := gen.b) hlb h.X_mem
    h.Y_mem h.Z_mem h'.X_mem h'.Y_mem h'.Z_mem h0)
  have hσ0 := Measure.ae_ae_of_ae_prod (ae_alongSol_sub_eq_zero (φ := gen.σ) hlσ h.X_mem
    h.Y_mem h.Z_mem h'.X_mem h'.Y_mem h'.Z_mem h0)
  have hf0 := Measure.ae_ae_of_ae_prod (ae_alongSol_sub_eq_zero (φ := gen.f) hlf h.X_mem
    h.Y_mem h.Z_mem h'.X_mem h'.Y_mem h'.Z_mem h0)
  have hZae : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), Z t ω = Z' t ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hZe] with ω hω
    filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with t ht htI
    simpa [extendByZero, Set.indicator_of_mem htI] using ht
  -- the forward equation
  obtain ⟨D, hD, hDσ, J, hJ, hXJ⟩ := h.exists_forward
  obtain ⟨D', hD', hDσ', J', hJ', hXJ'⟩ := h'.exists_forward
  have hDD : AeEqOn P T D D' := by
    filter_upwards [hDσ, hDσ', hσ0] with ω h1 h2 h3
    filter_upwards [h1, h2, h3] with s e1 e2 e3
    rw [e1, e2]
    exact e3
  have hXX : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t := by
    intro t ht
    have hJJ := S.isMatItoIntegralAt_unique hT hD ht (hJ t ht)
      (isMatItoIntegralAt_congr ht hDD (hJ' t ht))
    filter_upwards [hXJ t ht, hXJ' t ht, hJJ, hb0] with ω h1 h2 h3 h4
    rw [h1, h2, h3]
    congr 2
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc le_rfl ht.2) h4)
  -- the backward equation
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hlaw : law P (X T) = law P (X' T) := Measure.map_congr (hXX T hTI)
  refine ⟨hXX, fun t ht => ?_, hZae⟩
  obtain ⟨JT, Jt, hJT, hJt, hY⟩ := h.backward t ht
  obtain ⟨JT', Jt', hJT', hJt', hY'⟩ := h'.backward t ht
  have hZZ : AeEqOn P T Z Z' := hZae
  have e1 := S.isMatItoIntegralAt_unique hT h.Z_mem hTI hJT
    (isMatItoIntegralAt_congr hTI hZZ hJT')
  have e2 := S.isMatItoIntegralAt_unique hT h.Z_mem ht hJt (isMatItoIntegralAt_congr ht hZZ hJt')
  filter_upwards [hY, hY', e1, e2, hXX T hTI, hf0] with ω h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, hlaw]
  congr 2
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Set.Icc_subset_Icc ht.1 le_rfl) h6)

end Agreement

section Helpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A matrix of full column rank has an injective product with vectors. -/
lemma mulVec_injective_of_rank {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℝ} (h : A.rank = q) :
    Function.Injective A.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = q := h
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : LinearMap.ker A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 h3

/-- A matrix of full column rank is injective on Euclidean vectors. -/
lemma toEuclideanLin_injective_of_rank {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℝ}
    (h : A.rank = q) : Function.Injective (Matrix.toEuclideanLin A) := by
  intro x y hxy
  have h1 : A.mulVec (WithLp.ofLp x) = A.mulVec (WithLp.ofLp y) := by
    have := congrArg WithLp.ofLp hxy
    simpa [Matrix.toLpLin_apply] using this
  have h2 := mulVec_injective_of_rank h h1
  exact WithLp.ofLp_injective 2 h2

/-- A matrix of full column rank is injective under left multiplication of matrices. -/
lemma leftMul_injective_of_rank {p q l : ℕ} {A : Matrix (Fin p) (Fin q) ℝ} (h : A.rank = q) :
    Function.Injective (Mat.leftMul (l := l) A) := by
  intro z w hzw
  ext ⟨i, j⟩
  have hcol : A.mulVec (fun i => z (i, j)) = A.mulVec (fun i => w (i, j)) := by
    funext a
    have := congrArg (fun u : Mat p l => u (a, j)) hzw
    simpa [Mat.leftMul, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (mulVec_injective_of_rank h hcol) i

/-- If `𝔼|A(U - U')|² = 0` for an injective continuous linear map `A` and `U - U' ∈ L²`, then
`U = U'` almost surely. -/
lemma ae_eq_of_integral_norm_sq_eq_zero {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U U' : Ω → E}
    (hU : MemLp (fun ω => U ω - U' ω) 2 P) {A : E →L[ℝ] E'} (hA : Function.Injective A)
    (h : ∫ ω, ‖A (U ω - U' ω)‖ ^ 2 ∂P = 0) : U =ᵐ[P] U' := by
  have hAU := A.comp_memLp' hU
  have hint := (memLp_two_iff_integrable_sq_norm hAU.1).1 hAU
  rw [integral_eq_zero_iff_of_nonneg (f := fun ω => ‖A (U ω - U' ω)‖ ^ 2)
    (fun _ => sq_nonneg _) hint] at h
  filter_upwards [h] with ω hω
  have h1 : A (U ω - U' ω) = A 0 := by
    rw [map_zero]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  exact sub_eq_zero.1 (hA h1)

/-- The integral of the squared norm of a function square integrable for `P ⊗ ν` is integrable in
time. -/
lemma integrable_integral_norm_sq {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ}
    [SFinite ν] {F : Ω × ℝ → E} (hF : MemLp F 2 (P.prod ν)) :
    Integrable (fun s => ∫ ω, ‖F (ω, s)‖ ^ 2 ∂P) ν :=
  ((memLp_two_iff_integrable_sq_norm hF.1).1 hF).integral_prod_right

/-- `𝔼|Θ_s - Θ'_s|² = 𝔼|X_s - X'_s|² + 𝔼|Y_s - Y'_s|² + 𝔼|Z_s - Z'_s|²`. -/
lemma integral_norm_tripleProcess_sub_sq {n m d : ℕ} {X X' : ℝ → Ω → Vec n}
    {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d} {s : ℝ}
    (hX : MemLp (fun ω => X s ω - X' s ω) 2 P) (hY : MemLp (fun ω => Y s ω - Y' s ω) 2 P)
    (hZ : MemLp (fun ω => Z s ω - Z' s ω) 2 P) :
    ∫ ω, ‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2 ∂P
      = ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P + ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P
        + ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P := by
  have i1 : Integrable (fun ω => ‖X s ω - X' s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX.1).1 hX
  have i2 : Integrable (fun ω => ‖Y s ω - Y' s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY.1).1 hY
  have i3 : Integrable (fun ω => ‖Z s ω - Z' s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hZ.1).1 hZ
  simp_rw [norm_tripleProcess_sub_sq]
  rw [integral_add (f := fun ω => ‖X s ω - X' s ω‖ ^ 2 + ‖Y s ω - Y' s ω‖ ^ 2) (i1.add i2) i3,
    integral_add i1 i2]

end Helpers

section Monotone

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {gen : Generator Ω n m d} {ℱ : Filtration ℝ m0}
  {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

/-- **The monotonicity bound.** For the differences `δX = X - X'`, `δY = Y - Y'` of two solutions,
Itô processes on `[0, T]` with `δX_0 = 0`, drifts `δb` and `-δf` along the solutions and
martingale parts whose images under `G` and the identity satisfy the polarised isometry with the
integrands `G δσ`, `δZ`, the expected product identity for `⟪G δX, δY⟫` on `[0, T]`, the terminal
inequality and the coefficient inequality of (H.1)(1) give
`α 𝔼|G δX_T|² + β₁ ∫_0^T (𝔼|G^* δY_s|² + 𝔼|G^* δZ_s|²) ds + β₂ ∫_0^T 𝔼|G δX_s|² ds ≤ 0`. -/
theorem monotone_bound (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ}
    (hmono : MonotonicityH1 P T gen G α β₁ β₂) {x₀ : Ω → Vec n} (hx₀ : x₀ =ᵐ[P] 0)
    {Mx : ℝ → Ω → Vec n} {Y₀ : Ω → Vec m} {Ny : ℝ → Ω → Vec m}
    (hXp : LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn ℱ P T (fun t ω => X t ω - X' t ω)
      x₀ (fun s ω => alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω) Mx)
    (hYp : LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn ℱ P T (fun t ω => Y t ω - Y' t ω)
      Y₀ (fun s ω => -(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)) Ny)
    (hMN : LevyStochCalc.Ito.FiniteHorizon.HasPolarisedIsometryOn P T
      (fun t ω => Matrix.toEuclideanLin G (Mx t ω)) Ny
      (fun s ω => Mat.leftMul G (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω))
      (fun s ω => Z s ω - Z' s ω))
    (hXT : MemLp (X T) 2 P) (hXT' : MemLp (X' T) 2 P)
    (hYT : (fun ω => Y T ω - Y' T ω) =ᵐ[P]
      fun ω => gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)))
    (hgood : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), MemLp (X s) 2 P ∧
      MemLp (X' s) 2 P ∧ MemLp (Y s) 2 P ∧ MemLp (Y' s) 2 P ∧ MemLp (Z s) 2 P ∧
      MemLp (Z' s) 2 P ∧
      MemLp (fun ω => alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω) 2 P ∧
      MemLp (fun ω => alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω) 2 P)
    (hxG : IntegrableOn (fun s => ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P)
      (Set.Icc 0 T))
    (hyG : IntegrableOn
      (fun s => ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P) (Set.Icc 0 T))
    (hzG : IntegrableOn (fun s => ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
      (Set.Icc 0 T)) :
    α * ∫ ω, ‖Matrix.toEuclideanLin G (X T ω - X' T ω)‖ ^ 2 ∂P
      + β₁ * ((∫ s in Set.Icc 0 T,
          ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P)
        + ∫ s in Set.Icc 0 T, ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
      + β₂ * ∫ s in Set.Icc 0 T, ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P
      ≤ 0 := by
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  set Gt' : Vec m →L[ℝ] Vec n := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose) with hGt'
  have hid := LevyStochCalc.Ito.FiniteHorizon.integral_inner_map_eq_add_bracket G' hXp hYp hMN
    hT.le le_rfl
  beta_reduce at hid
  have hinit : ∫ ω, ⟪G' (x₀ ω), Y₀ ω⟫ ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hx₀.mono fun ω hω => by simp [hω])]
    simp
  -- the bracket
  set br : ℝ → ℝ := fun s => ∫ ω, ⟪alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω,
    Mat.leftMul G.transpose (Z s ω - Z' s ω)⟫ ∂P with hbr
  have hbrp : Integrable (fun p : Ω × ℝ =>
      ⟪alongSol P gen.σ X Y Z p.2 p.1 - alongSol P gen.σ X' Y' Z' p.2 p.1,
        Mat.leftMul G.transpose (Z p.2 p.1 - Z' p.2 p.1)⟫)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
    hMN.integrable_inner.congr (Eventually.of_forall fun p => inner_leftMul_left G _ _)
  have hbrint : IntegrableOn br (Set.Icc 0 T) := hbrp.integral_prod_right
  have hbr_eq : ∫ ω, ∫ s in Set.Icc 0 T, ⟪Mat.leftMul G (alongSol P gen.σ X Y Z s ω
      - alongSol P gen.σ X' Y' Z' s ω), Z s ω - Z' s ω⟫ ∂volume ∂P
      = ∫ s in Set.Icc 0 T, br s := by
    have e : ∀ ω s, ⟪Mat.leftMul G (alongSol P gen.σ X Y Z s ω
        - alongSol P gen.σ X' Y' Z' s ω), Z s ω - Z' s ω⟫
        = ⟪alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω,
          Mat.leftMul G.transpose (Z s ω - Z' s ω)⟫ := fun ω s => inner_leftMul_left G _ _
    simp_rw [e]
    exact integral_integral_swap (f := fun ω s =>
      ⟪alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω,
        Mat.leftMul G.transpose (Z s ω - Z' s ω)⟫) hbrp
  -- the rate
  set rt : ℝ → ℝ := fun s => ∫ ω, (⟪G' (alongSol P gen.b X Y Z s ω
    - alongSol P gen.b X' Y' Z' s ω), Y s ω - Y' s ω⟫ + ⟪G' (X s ω - X' s ω),
      -(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)⟫) ∂P with hrt
  have hrtint : IntegrableOn rt (Set.Icc 0 T) :=
    LevyStochCalc.Ito.FiniteHorizon.integrableOn_rate (hXp.map G') hYp hT.le le_rfl
  -- the coefficient inequality at almost every time
  set R : ℝ → ℝ := fun s =>
    -β₁ * ((∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P)
      + ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
    - β₂ * ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P with hR
  have hRint : IntegrableOn R (Set.Icc 0 T) :=
    show IntegrableOn (fun s =>
      -β₁ * ((∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P)
        + ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
      - β₂ * ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P) (Set.Icc 0 T) volume from
      ((hyG.add hzG).const_mul (-β₁)).sub (hxG.const_mul β₂)
  have hpt : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), rt s + br s ≤ R s := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with s hgs hs
    obtain ⟨hx, hx', hy, hy', hz, hz', hb, hf⟩ := hgs
    have hm : (∫ ω, ⟪alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω,
          Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)⟫ ∂P)
        + (∫ ω, ⟪alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω,
          Mat.leftMul G.transpose (Z s ω - Z' s ω)⟫ ∂P)
        + (∫ ω, ⟪-alongSol P gen.f X Y Z s ω + alongSol P gen.f X' Y' Z' s ω,
          Matrix.toEuclideanLin G (X s ω - X' s ω)⟫ ∂P) ≤ R s :=
      hmono.coeff s hs (X s) (X' s) (Y s) (Y' s) (Z s) (Z' s) hx hx' hy hy' hz hz'
    have i1 : Integrable (fun ω => ⟪alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω,
        Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)⟫) P :=
      LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp hb (Gt'.comp_memLp' (hy.sub hy'))
    have i2 : Integrable (fun ω => ⟪-alongSol P gen.f X Y Z s ω + alongSol P gen.f X' Y' Z' s ω,
        Matrix.toEuclideanLin G (X s ω - X' s ω)⟫) P := by
      have h1 := LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp hf.neg
        (G'.comp_memLp' (hx.sub hx'))
      refine h1.congr (Eventually.of_forall fun ω => ?_)
      change ⟪-(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω), _⟫ = _
      rw [neg_sub, sub_eq_neg_add]
      rfl
    have hrts : rt s = (∫ ω, ⟪alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω,
          Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)⟫ ∂P)
        + ∫ ω, ⟪-alongSol P gen.f X Y Z s ω + alongSol P gen.f X' Y' Z' s ω,
          Matrix.toEuclideanLin G (X s ω - X' s ω)⟫ ∂P := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      beta_reduce
      change ⟪Matrix.toEuclideanLin G _, _⟫ + ⟪Matrix.toEuclideanLin G _, _⟫ = _
      rw [inner_toEuclideanLin_left]
      congr 1
      rw [real_inner_comm]
      congr 1
      abel
    rw [hrts]
    linarith
  have hsum : (∫ s in Set.Icc 0 T, rt s) + ∫ s in Set.Icc 0 T, br s
      = ∫ s in Set.Icc 0 T, (rt s + br s) := (integral_add hrtint hbrint).symm
  have hle : ∫ s in Set.Icc 0 T, (rt s + br s) ≤ ∫ s in Set.Icc 0 T, R s :=
    setIntegral_mono_ae_restrict (hrtint.add hbrint) hRint hpt
  have hRval : ∫ s in Set.Icc 0 T, R s
      = -β₁ * ((∫ s in Set.Icc 0 T,
          ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P)
        + ∫ s in Set.Icc 0 T, ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
      - β₂ * ∫ s in Set.Icc 0 T, ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P := by
    simp only [hR]
    rw [integral_sub (f := fun s => -β₁ * ((∫ ω, ‖Matrix.toEuclideanLin G.transpose
        (Y s ω - Y' s ω)‖ ^ 2 ∂P) + ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P))
      ((hyG.add hzG).const_mul (-β₁)) (hxG.const_mul β₂), integral_const_mul,
      integral_const_mul, integral_add hyG hzG]
  -- the terminal inequality
  have hterm := hmono.terminal (X T) (X' T) hXT hXT'
  have hlhs : ∫ ω, ⟪G' (X T ω - X' T ω), Y T ω - Y' T ω⟫ ∂P
      = ∫ ω, ⟪gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)),
          Matrix.toEuclideanLin G (X T ω - X' T ω)⟫ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hYT] with ω hω
    rw [hω]
    exact real_inner_comm _ _
  rw [hinit, zero_add, hbr_eq] at hid
  have hrt_eq : (∫ s in Set.Icc 0 T, ∫ ω, (⟪G' (alongSol P gen.b X Y Z s ω
      - alongSol P gen.b X' Y' Z' s ω), Y s ω - Y' s ω⟫ + ⟪G' (X s ω - X' s ω),
        -(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)⟫) ∂P)
      = ∫ s in Set.Icc 0 T, rt s := rfl
  rw [hrt_eq] at hid
  linarith

end Monotone

section Rates

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {gen : Generator Ω n m d}
  {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

/-- The rate of the energy of the forward difference, when the backward components agree at
time `s`: `2 𝔼⟪δX_s, δb_s⟫ + 𝔼|δσ_s|² ≤ (1 + 8 L²) 𝔼|δX_s|²`. -/
lemma forward_rate_le {L : ℝ} (hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t))
    (hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t)) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) (hx : MemLp (X s) 2 P) (hx' : MemLp (X' s) 2 P)
    (hy : MemLp (Y s) 2 P) (hy' : MemLp (Y' s) 2 P) (hz : MemLp (Z s) 2 P)
    (hz' : MemLp (Z' s) 2 P)
    (hb : MemLp (fun ω => alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω) 2 P)
    (hY0 : Y s =ᵐ[P] Y' s) (hZ0 : Z s =ᵐ[P] Z' s) :
    2 * ∫ ω, ⟪X s ω - X' s ω, alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω⟫ ∂P
      + ∫ ω, ‖alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω‖ ^ 2 ∂P
      ≤ (1 + 8 * L ^ 2) * ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P := by
  have hΘ := memLp_tripleProcess hx hy hz
  have hΘ' := memLp_tripleProcess hx' hy' hz'
  have eb := integral_norm_alongSol_sub_sq_le (φ := gen.b) hlb hs hΘ hΘ'
  have eσ := integral_norm_alongSol_sub_sq_le (φ := gen.σ) hlσ hs hΘ hΘ'
  have eΘ := integral_norm_tripleProcess_sub_sq (hx.sub hx') (hy.sub hy') (hz.sub hz')
  have ey : ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hY0.mono fun ω hω => by simp [hω])]
    simp
  have ez : ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hZ0.mono fun ω hω => by simp [hω])]
    simp
  have ix : Integrable (fun ω => ‖X s ω - X' s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hx.sub hx').1).1 (hx.sub hx')
  have ib : Integrable (fun ω => ‖alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω‖ ^ 2)
      P := (memLp_two_iff_integrable_sq_norm hb.1).1 hb
  have i1 := LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp (hx.sub hx') hb
  have e1 : 2 * ∫ ω, ⟪X s ω - X' s ω, alongSol P gen.b X Y Z s ω
      - alongSol P gen.b X' Y' Z' s ω⟫ ∂P
      ≤ ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P
        + ∫ ω, ‖alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω‖ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_add ix ib]
    refine integral_mono (i1.const_mul 2) (ix.add ib) fun ω => ?_
    have h1 := real_inner_le_norm (X s ω - X' s ω)
      (alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω)
    have h2 := two_mul_le_add_sq ‖X s ω - X' s ω‖
      ‖alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω‖
    simp only
    nlinarith
  rw [eΘ, ey, ez, add_zero, add_zero] at eb eσ
  nlinarith

/-- The rate of the energy of the backward difference, when the forward components agree at
time `s`: `2 𝔼⟪δY_s, -δf_s⟫ ≥ -(8 L² + 3/2) 𝔼|δY_s|² - 𝔼|δZ_s|² / 2`. -/
lemma backward_rate_ge {L : ℝ} (hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hx : MemLp (X s) 2 P) (hx' : MemLp (X' s) 2 P)
    (hy : MemLp (Y s) 2 P) (hy' : MemLp (Y' s) 2 P) (hz : MemLp (Z s) 2 P)
    (hz' : MemLp (Z' s) 2 P)
    (hf : MemLp (fun ω => alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω) 2 P)
    (hX0 : X s =ᵐ[P] X' s) :
    -((8 * L ^ 2 + 1 + 1 / 2) * ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P)
      - (∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P) / 2
      ≤ 2 * ∫ ω, ⟪Y s ω - Y' s ω,
          -(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)⟫ ∂P := by
  set c : ℝ := 8 * L ^ 2 + 1 with hc
  have hc0 : 0 < c := by positivity
  have hΘ := memLp_tripleProcess hx hy hz
  have hΘ' := memLp_tripleProcess hx' hy' hz'
  have ef := integral_norm_alongSol_sub_sq_le (φ := gen.f) hlf hs hΘ hΘ'
  have eΘ := integral_norm_tripleProcess_sub_sq (hx.sub hx') (hy.sub hy') (hz.sub hz')
  have ex : ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hX0.mono fun ω hω => by simp [hω])]
    simp
  rw [eΘ, ex, zero_add] at ef
  set u := ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P with hu
  set k := ∫ ω, ‖Z s ω - Z' s ω‖ ^ 2 ∂P with hk
  set F := ∫ ω, ‖alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω‖ ^ 2 ∂P with hF
  have hu0 : 0 ≤ u := integral_nonneg fun _ => sq_nonneg _
  have hk0 : 0 ≤ k := integral_nonneg fun _ => sq_nonneg _
  have iy : Integrable (fun ω => ‖Y s ω - Y' s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hy.sub hy').1).1 (hy.sub hy')
  have iF : Integrable (fun ω => ‖alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω‖ ^ 2)
      P := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  have i1 := LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp (hy.sub hy') hf.neg
  have e1 : -(c * u + 1 / c * F)
      ≤ 2 * ∫ ω, ⟪Y s ω - Y' s ω,
          -(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)⟫ ∂P := by
    have hI : -(c * u + 1 / c * F) = ∫ ω, -(c * ‖Y s ω - Y' s ω‖ ^ 2 + 1 / c
        * ‖alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω‖ ^ 2) ∂P := by
      rw [integral_neg, integral_add (iy.const_mul c) (iF.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [hI, ← integral_const_mul]
    refine integral_mono ((iy.const_mul c).add (iF.const_mul _)).neg (i1.const_mul 2)
      fun ω => ?_
    have hy2 := inner_le_young (alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)
      (Y s ω - Y' s ω) (ε := c / 2) (by positivity)
    have hinner : ⟪Y s ω - Y' s ω,
        -(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω)⟫
        = -⟪alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω, Y s ω - Y' s ω⟫ := by
      rw [inner_neg_right, real_inner_comm]
    simp only
    rw [hinner]
    have h4 : 1 / (4 * (c / 2)) = 1 / c / 2 := by field_simp; ring
    rw [h4] at hy2
    nlinarith
  have e2 : 1 / c * F ≤ (u + k) / 2 := by
    have h1 : 1 / c * F ≤ 1 / c * (4 * L ^ 2 * (u + k)) :=
      mul_le_mul_of_nonneg_left ef (by positivity)
    have h2 : 1 / c * (4 * L ^ 2 * (u + k)) ≤ (u + k) / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hc0 two_pos]
      nlinarith
    linarith
  nlinarith

end Rates

section Main

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {𝓕 : Filtration ℝ m0}
  {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

/-- The identity matrix acts as the identity on Euclidean vectors. -/
lemma toEuclideanLin_one_apply {k : ℕ} (x : Vec k) :
    Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) x = x := by
  ext i
  simp

/-- An adapted coefficient, evaluated along two triples of `ℳ²` processes, has a difference that
is `𝓕_s`-measurable at almost every time `s ∈ [0, T]`. -/
lemma ae_stronglyMeasurable_alongSol_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    (hφ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ)
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) (hX' : InM2 P 𝓕 T X')
    (hY' : InM2 P 𝓕 T Y') (hZ' : InM2 P 𝓕 T Z') :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), StronglyMeasurable[𝓕 s]
      (fun ω => alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, hX.ae_memLp, hY.ae_memLp, hZ.ae_memLp,
    hX'.ae_memLp, hY'.ae_memLp, hZ'.ae_memLp] with s hs h1 h2 h3 h4 h5 h6
  exact (stronglyMeasurable_alongSol 𝓕 (hφ s hs _ (law_mem_P2 (memLp_tripleProcess h1 h2 h3)))
    (hX.adapted s hs) (hY.adapted s hs) (hZ.adapted s hs)).sub
    (stronglyMeasurable_alongSol 𝓕 (hφ s hs _ (law_mem_P2 (memLp_tripleProcess h4 h5 h6)))
      (hX'.adapted s hs) (hY'.adapted s hs) (hZ'.adapted s hs))

set_option maxHeartbeats 400000 in
/-- **Uniqueness for (1.1) under (H.1), with adapted coefficients, the measurability of (H.1)'s
preamble and `b(·, ·, 0, δ₀) ∈ ℳ²`.** Two solutions of (1.1) in `PaperSolutionAE` from the same
initial value agree: `X` and `Y` almost surely at every `t ∈ [0, T]`, and `Z`
`dt ⊗ dP`-almost everywhere on `[0, T]`. -/
theorem fbsde_unique_measurable : PaperSpec.fbsde_unique_measurable := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσm hbm hfm hb0
    X X' Y Y' Z Z' h h'
  have hL := hH.lipschitz.nonneg
  have hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).1
  have hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.1
  have hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.2
  have hlg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hH.lipschitz.ae.mono fun ω hω => hω.2
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  -- the coefficients along the solutions
  have hbA := aestronglyMeasurable_alongSol (φ := gen.b) hbm h.X_mem h.Y_mem h.Z_mem
  have hbB := aestronglyMeasurable_alongSol (φ := gen.b) hbm h'.X_mem h'.Y_mem h'.Z_mem
  have hσA := aestronglyMeasurable_alongSol (φ := gen.σ) hσm h.X_mem h.Y_mem h.Z_mem
  have hσB := aestronglyMeasurable_alongSol (φ := gen.σ) hσm h'.X_mem h'.Y_mem h'.Z_mem
  have hfA := aestronglyMeasurable_alongSol (φ := gen.f) hfm h.X_mem h.Y_mem h.Z_mem
  have hfB := aestronglyMeasurable_alongSol (φ := gen.f) hfm h'.X_mem h'.Y_mem h'.Z_mem
  have hδb := memLp_prod_alongSol_sub hlb h.X_mem h.Y_mem h.Z_mem h'.X_mem h'.Y_mem h'.Z_mem
    (hbA.sub hbB)
  have hδf := memLp_prod_alongSol_sub hlf h.X_mem h.Y_mem h.Z_mem h'.X_mem h'.Y_mem h'.Z_mem
    (hfA.sub hfB)
  have hδba := ae_stronglyMeasurable_alongSol_sub hAd.b h.X_mem h.Y_mem h.Z_mem h'.X_mem
    h'.Y_mem h'.Z_mem
  have hδfa := ae_stronglyMeasurable_alongSol_sub hAd.f h.X_mem h.Y_mem h.Z_mem h'.X_mem
    h'.Y_mem h'.Z_mem
  -- the good times
  have hgood : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ∈ Set.Icc 0 T ∧
      MemLp (X s) 2 P ∧ MemLp (X' s) 2 P ∧ MemLp (Y s) 2 P ∧ MemLp (Y' s) 2 P ∧
      MemLp (Z s) 2 P ∧ MemLp (Z' s) 2 P ∧
      MemLp (fun ω => alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω) 2 P ∧
      MemLp (fun ω => alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω) 2 P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h.X_mem.ae_memLp, h'.X_mem.ae_memLp,
      h.Y_mem.ae_memLp, h'.Y_mem.ae_memLp, h.Z_mem.ae_memLp, h'.Z_mem.ae_memLp, hδba, hδfa]
      with s hs h1 h2 h3 h4 h5 h6 h7 h8
    have hΘ := memLp_tripleProcess h1 h3 h5
    have hΘ' := memLp_tripleProcess h2 h4 h6
    exact ⟨hs, h1, h2, h3, h4, h5, h6,
      memLp_alongSol_sub hL hlb hs hΘ hΘ' (h7.mono (S.filtration.le s)).aestronglyMeasurable,
      memLp_alongSol_sub hL hlf hs hΘ hΘ' (h8.mono (S.filtration.le s)).aestronglyMeasurable⟩
  -- the forward difference
  obtain ⟨D, hD, hDσ, J, hJ, hXJ⟩ := h.exists_forward
  obtain ⟨D', hD', hDσ', J', hJ', hXJ'⟩ := h'.exists_forward
  have hξ := hH.integrable.init
  have hXp := isL2ItoProcessOn_sub_forward hT h h' hξ hξ hD hD' hJ hJ' hXJ hXJ' hδb
    (hδba.mono fun s hs => hs.aestronglyMeasurable)
  -- the backward difference
  obtain ⟨K, hK, hYK, hYT⟩ := h.exists_backward hT
  obtain ⟨K', hK', hYK', hYT'⟩ := h'.exists_backward hT
  have hXT := h.memLp_X hT hξ.2
    (lintegral_alongSol_sq_lt_top hlb hb0 h.X_mem h.Y_mem h.Z_mem) hTI
  have hXT' := h'.memLp_X hT hξ.2
    (lintegral_alongSol_sq_lt_top hlb hb0 h'.X_mem h'.Y_mem h'.Z_mem) hTI
  have hg := memLp_g_sub hL hlg hH.measurable.g hXT hXT'
  have hY0 := memLp_sub_initial_backward hT h h' hK hK' hYK hYK' hYT hYT' hg hδf
  have hYp := isL2ItoProcessOn_sub_backward hT h h' hK hK' hYK hYK' hY0 hδf
    (hδfa.mono fun s hs => hs.aestronglyMeasurable)
  have hYTδ : (fun ω => Y T ω - Y' T ω) =ᵐ[P]
      fun ω => gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T)) := by
    filter_upwards [hYT, hYT'] with ω h1 h2
    rw [h1, h2]
  -- the isometries
  have hDe := ae_prod_eq_of_aeEqOn hD.measurable hσA hDσ
  have hDe' := ae_prod_eq_of_aeEqOn hD'.measurable hσB hDσ'
  have hδD : (fun p : Ω × ℝ => D p.2 p.1 - D' p.2 p.1)
      =ᵐ[P.prod (volume.restrict (Set.Icc (0 : ℝ) T))]
        fun p => alongSol P gen.σ X Y Z p.2 p.1 - alongSol P gen.σ X' Y' Z' p.2 p.1 := by
    filter_upwards [hDe, hDe'] with p h1 h2
    exact congrArg₂ (· - ·) h1 h2
  have hMN := (S.hasPolarisedIsometryOn_sub hT G hD hD' h.Z_mem h'.Z_mem hJ hJ' hK hK').congr
    (H' := fun s ω => Mat.leftMul G (alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω))
    (K' := fun s ω => Z s ω - Z' s ω)
    (hδD.mono fun p hp => congrArg (Mat.leftMul G) hp) (ae_eq_refl _)
  have hMM := S.hasPolarisedIsometryOn_sub hT (1 : Matrix (Fin n) (Fin n) ℝ) hD hD' hD hD'
    hJ hJ' hJ hJ'
  simp only [toEuclideanLin_one_apply, Mat.leftMul_one] at hMM
  replace hMM := hMM.congr
    (H' := fun s ω => alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω)
    (K' := fun s ω => alongSol P gen.σ X Y Z s ω - alongSol P gen.σ X' Y' Z' s ω) hδD hδD
  have hNN := S.hasPolarisedIsometryOn_sub hT (1 : Matrix (Fin m) (Fin m) ℝ) h.Z_mem h'.Z_mem
    h.Z_mem h'.Z_mem hK hK' hK hK'
  simp only [toEuclideanLin_one_apply, Mat.leftMul_one] at hNN
  -- integrability in time
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  set Gt' : Vec m →L[ℝ] Vec n := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose) with hGt'
  have hδXp := h.X_mem.memLp_prod.sub h'.X_mem.memLp_prod
  have hδYp := h.Y_mem.memLp_prod.sub h'.Y_mem.memLp_prod
  have hδZp := h.Z_mem.memLp_prod.sub h'.Z_mem.memLp_prod
  have hxG : IntegrableOn (fun s => ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P)
      (Set.Icc 0 T) := integrable_integral_norm_sq (G'.comp_memLp' hδXp)
  have hyG : IntegrableOn
      (fun s => ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P)
      (Set.Icc 0 T) := integrable_integral_norm_sq (Gt'.comp_memLp' hδYp)
  have hzG : IntegrableOn (fun s => ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
      (Set.Icc 0 T) := integrable_integral_norm_sq ((Mat.leftMulL G.transpose).comp_memLp' hδZp)
  have hxI : IntegrableOn (fun s => ∫ ω, ‖X s ω - X' s ω‖ ^ 2 ∂P) (Set.Icc 0 T) :=
    integrable_integral_norm_sq hδXp
  have hyI : IntegrableOn (fun s => ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P) (Set.Icc 0 T) :=
    integrable_integral_norm_sq hδYp
  -- the monotonicity bound
  have hbound := monotone_bound hT hH.monotone (x₀ := fun ω => ξ₀ ω - ξ₀ ω)
    (Eventually.of_forall fun ω => sub_self _) hXp hYp hMN hXT hXT' hYTδ
    (hgood.mono fun s hs => hs.2) hxG hyG hzG
  have hc := hH.monotone.constants
  have hxT0 : 0 ≤ ∫ ω, ‖Matrix.toEuclideanLin G (X T ω - X' T ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ => sq_nonneg _
  have hxG0 : 0 ≤ ∫ s in Set.Icc 0 T, ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hyG0 : 0 ≤ ∫ s in Set.Icc 0 T,
      ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hzG0 : 0 ≤ ∫ s in Set.Icc 0 T,
      ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hpos : ∀ {u : ℝ → ℝ}, IntegrableOn u (Set.Icc 0 T) →
      (∀ s, 0 ≤ u s) → ∫ s in Set.Icc 0 T, u s = 0 →
      ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), u s = 0 := fun hu hu0 hu1 =>
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hu0) hu).1 hu1
  have key : (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), X s =ᵐ[P] X' s) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), Y s =ᵐ[P] Y' s) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), Z s =ᵐ[P] Z' s) := by
    by_cases hA : 0 < β₁ ∧ G.rank = m
    · -- `δY = 0`, `δZ = 0`, then Gronwall for `δX`
      have hrk : G.transpose.rank = m := by rw [Matrix.rank_transpose]; exact hA.2
      have hinjY : Function.Injective Gt' := toEuclideanLin_injective_of_rank hrk
      have hinjZ : Function.Injective (Mat.leftMulL (l := d) G.transpose) :=
        leftMul_injective_of_rank hrk
      have hS : (∫ s in Set.Icc 0 T,
            ∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y s ω - Y' s ω)‖ ^ 2 ∂P)
          + (∫ s in Set.Icc 0 T, ∫ ω, ‖Mat.leftMul G.transpose (Z s ω - Z' s ω)‖ ^ 2 ∂P)
          ≤ 0 := by
        by_contra hne
        push Not at hne
        nlinarith [mul_pos hA.1 hne, mul_nonneg hc.alpha_nonneg hxT0,
          mul_nonneg hc.beta₂_nonneg hxG0]
      have hY0s := hpos hyG (fun s => integral_nonneg fun _ => sq_nonneg _) (by linarith)
      have hZ0s := hpos hzG (fun s => integral_nonneg fun _ => sq_nonneg _) (by linarith)
      have hYs : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), Y s =ᵐ[P] Y' s := by
        filter_upwards [hY0s, hgood] with s h1 h2
        exact ae_eq_of_integral_norm_sq_eq_zero (h2.2.2.2.1.sub h2.2.2.2.2.1) hinjY h1
      have hZs : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), Z s =ᵐ[P] Z' s := by
        filter_upwards [hZ0s, hgood] with s h1 h2
        exact ae_eq_of_integral_norm_sq_eq_zero (h2.2.2.2.2.2.1.sub h2.2.2.2.2.2.2.1) hinjZ h1
      have hX0s := forward_gronwall hT hXp hMM (Eventually.of_forall fun ω => sub_self _) hxI
        (C := 1 + 8 * L ^ 2) (by
          filter_upwards [hgood, hYs, hZs] with s hgs hy hz
          obtain ⟨hs, hx, hx', hy', hy'', hz', hz'', hb, -⟩ := hgs
          exact forward_rate_le hlb hlσ hs hx hx' hy' hy'' hz' hz'' hb hy hz)
      refine ⟨?_, hYs, hZs⟩
      filter_upwards [hX0s, hgood] with s h1 h2
      exact ae_eq_of_integral_norm_sq_eq_zero (h2.2.1.sub h2.2.2.1)
        (A := ContinuousLinearMap.id ℝ (Vec n)) Function.injective_id h1
    · -- `δX = 0`, then Gronwall for `δY` backwards
      have hB : 0 < α ∧ 0 < β₂ ∧ G.rank = n := by
        rcases lt_or_ge m n with hmn | hnm
        · exact absurd ⟨hc.beta₁_pos_of_lt hmn, by rw [hc.rank, min_eq_left hmn.le]⟩ hA
        · rcases hnm.lt_or_eq with hnm' | heq
          · exact ⟨hc.alpha_pos_of_gt hnm', hc.beta₂_pos_of_gt hnm',
              by rw [hc.rank, min_eq_right hnm'.le]⟩
          · have hb1 : β₁ = 0 := by
              by_contra hne
              exact hA ⟨lt_of_le_of_ne hc.beta₁_nonneg (Ne.symm hne),
                by rw [hc.rank, heq, min_self]⟩
            exact ⟨by linarith [hc.alpha_add_beta₁_pos], by linarith [hc.beta₁_add_beta₂_pos],
              by rw [hc.rank, heq, min_self]⟩
      have hinjX : Function.Injective G' := toEuclideanLin_injective_of_rank hB.2.2
      have hxT : ∫ ω, ‖Matrix.toEuclideanLin G (X T ω - X' T ω)‖ ^ 2 ∂P = 0 := by
        by_contra hne
        have hlt : 0 < ∫ ω, ‖Matrix.toEuclideanLin G (X T ω - X' T ω)‖ ^ 2 ∂P :=
          lt_of_le_of_ne hxT0 (Ne.symm hne)
        nlinarith [mul_pos hB.1 hlt, mul_nonneg hc.beta₁_nonneg (add_nonneg hyG0 hzG0),
          mul_nonneg hB.2.1.le hxG0]
      have hxGz : ∫ s in Set.Icc 0 T,
          ∫ ω, ‖Matrix.toEuclideanLin G (X s ω - X' s ω)‖ ^ 2 ∂P = 0 := by
        by_contra hne
        have hlt := lt_of_le_of_ne hxG0 (Ne.symm hne)
        nlinarith [mul_pos hB.2.1 hlt, mul_nonneg hc.beta₁_nonneg (add_nonneg hyG0 hzG0),
          mul_nonneg hB.1.le hxT0]
      have hXTe : X T =ᵐ[P] X' T := ae_eq_of_integral_norm_sq_eq_zero (hXT.sub hXT') hinjX hxT
      have hX0s := hpos hxG (fun s => integral_nonneg fun _ => sq_nonneg _) hxGz
      have hXs : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), X s =ᵐ[P] X' s := by
        filter_upwards [hX0s, hgood] with s h1 h2
        exact ae_eq_of_integral_norm_sq_eq_zero (h2.2.1.sub h2.2.2.1) hinjX h1
      have hlaw : law P (X T) = law P (X' T) := Measure.map_congr hXTe
      have hYT0 : (fun ω => Y T ω - Y' T ω) =ᵐ[P] 0 := by
        filter_upwards [hYTδ, hXTe] with ω h1 h2
        rw [h1, h2, hlaw, sub_self]
        rfl
      have hYZ := backward_gronwall hT hYp hNN hYT0 hyI (C := 8 * L ^ 2 + 1 + 1 / 2) (by
        filter_upwards [hgood, hXs] with s hgs hx
        obtain ⟨hs, hx', hx'', hy, hy', hz, hz', -, hf⟩ := hgs
        exact backward_rate_ge hlf hs hx' hx'' hy hy' hz hz' hf hx)
      refine ⟨hXs, ?_, ?_⟩
      · filter_upwards [hYZ, hgood] with s h1 h2
        exact ae_eq_of_integral_norm_sq_eq_zero (h2.2.2.2.1.sub h2.2.2.2.2.1)
          (A := ContinuousLinearMap.id ℝ (Vec m)) Function.injective_id h1.1
      · filter_upwards [hYZ, hgood] with s h1 h2
        exact ae_eq_of_integral_norm_sq_eq_zero (h2.2.2.2.2.2.1.sub h2.2.2.2.2.2.2.1)
          (A := ContinuousLinearMap.id ℝ (Mat m d)) Function.injective_id h1.2
  exact eq_of_ae_eq hT h h' hH.lipschitz key.1 key.2.1 key.2.2

end Main

section Witness

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The drift `b(ω, s, θ, μ) = -y` of `terminalGenerator S T` is jointly measurable, `𝒫₂`
carrying the Borel σ-algebra of `𝒲₂`. -/
theorem terminalGenerator_driftMeasurableW2 (S : BrownianSetting P 1) (T T' : ℝ) :
    (terminalGenerator S T).DriftMeasurableW2 T' := by
  letI : MeasurableSpace {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)} :=
    p2W2Borel 1 1 1
  change Measurable fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
    (Set.Icc 0 T').indicator (fun _ => -q.2.1.y) q.1.2
  have h : (fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
      (Set.Icc 0 T').indicator (fun _ => -q.2.1.y) q.1.2) =
      {q | q.1.2 ∈ Set.Icc 0 T'}.indicator fun q => -q.2.1.y := by
    funext q
    simp only [Set.indicator, Set.mem_setOf_eq]
  rw [h]
  refine Measurable.indicator ?_ (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))
  exact (Triple.continuous_y.measurable.comp (measurable_fst.comp measurable_snd)).neg

/-- The driver `f = 0` of `terminalGenerator S T` is jointly measurable. -/
theorem terminalGenerator_driverMeasurableW2 (S : BrownianSetting P 1) (T T' : ℝ) :
    (terminalGenerator S T).DriverMeasurableW2 T' := by
  letI : MeasurableSpace {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)} :=
    p2W2Borel 1 1 1
  change Measurable fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
    (Set.Icc 0 T').indicator (fun _ => (0 : Vec 1)) q.1.2
  have h : (fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
      (Set.Icc 0 T').indicator (fun _ => (0 : Vec 1)) q.1.2) = fun _ => 0 := by
    funext q
    simp [Set.indicator_apply]
  rw [h]
  exact measurable_const

/-- The hypotheses of `fbsde_unique_measurable` hold together, with one solution taken twice:
on a Brownian setting `S` in dimension one read on `[0, 1]`, (H.1), adapted coefficients, the
joint measurability of the three coefficients, `b(·, ·, 0, δ₀) = 0 ∈ ℳ²`, and the solution
`(termX S, termY S, termZ)` of (1.1) in `PaperSolutionAE`. -/
theorem fbsde_unique_measurable_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      (terminalGenerator S 1).DriftMeasurableW2 1 ∧
      (terminalGenerator S 1).DriverMeasurableW2 1 ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).b ω t 0 (Measure.dirac 0)) ∧
      PaperSolutionAE (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ := by
  obtain ⟨Ω, _, P, _, S, h1, ha, hσ, -, h3⟩ := fbsde_unique_timeRegular_hypotheses
  have hb : (fun t ω => (terminalGenerator S 1).b ω t 0 (Measure.dirac 0))
      = fun (_ : ℝ) (_ : Ω) => (0 : Vec 1) := by
    funext t ω
    ext i
    simp [terminalGenerator, Triple.y]
  refine ⟨Ω, _, P, _, S, h1, ha, hσ, terminalGenerator_driftMeasurableW2 S 1 1,
    terminalGenerator_driverMeasurableW2 S 1 1, ?_, h3⟩
  rw [hb]
  exact Bridges.inM2_const 0

end Witness

end Acceptance

end MVFBSDE
