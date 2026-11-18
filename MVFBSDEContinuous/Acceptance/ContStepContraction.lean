/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContStepSources

/-!
# The contraction of the continuation step

The map of the continuation step sends an input `(x, y, z, ξ)` to a solution `(X, Y, Z)` of the
interpolated system at `λ₀` with the shifted sources of `ContStepSources`, read as the input
`(X, Y, Z, X_T)`. With the squared distance
`D = 𝔼 ∫_0^T (|δx|² + |δy|² + |δz|²) + 𝔼|δξ|²`, the stability estimate `cont_stability` and the
Lipschitz bounds of (H.1)(2) give `D(out) ≤ (T + 2) C · 8 δ² M · D(in)`, with `C` the constant of
`cont_stability` and `M` a constant of `G, β₁, β₂, L` (`contM`).

* `distM2`, `distL2`: the squared distances in `L²(dt ⊗ dP)` on `[0, T]` and in `L²(P)`.
* `stability_enn`: `cont_stability` in `[0, ∞]`.
* `dist_shift_le`, `distL2_shift_η_le`: the distances of the shifted sources.
* `step_contraction`: the contraction estimate.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

section Dist

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F]

/-- The squared distance `𝔼 ∫_0^T |U_s - V_s|² ds` in `L²(dt ⊗ dP)` on `[0, T]`. -/
def distM2 (P : Measure Ω) (T : ℝ) (U V : ℝ → Ω → E) : ℝ≥0∞ :=
  ∫⁻ p, ‖U p.2 p.1 - V p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))

/-- The squared distance `𝔼|U - V|²` in `L²(P)`. -/
def distL2 (P : Measure Ω) (U V : Ω → E) : ℝ≥0∞ := ∫⁻ ω, ‖U ω - V ω‖ₑ ^ 2 ∂P

lemma enorm_sq_eq_ofReal (v : E) : ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The integral of the squared norm of a square-integrable function, in `[0, ∞]`. -/
lemma ofReal_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : α → E}
    (hU : MemLp U 2 μ) : ENNReal.ofReal (∫ a, ‖U a‖ ^ 2 ∂μ) = ∫⁻ a, ‖U a‖ₑ ^ 2 ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hU.norm.integrable_sq
    (ae_of_all _ fun _ => by positivity)]
  simp_rw [enorm_sq_eq_ofReal]

/-- A real bound `|a|² ≤ c (|u|² + |v|²)` in `[0, ∞]`. -/
lemma enorm_sq_le_of_real {G : Type*} [NormedAddCommGroup G] {a : E} {u : F} {v : G} {c : ℝ}
    (hc : 0 ≤ c) (h : ‖a‖ ^ 2 ≤ c * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal c * (‖u‖ₑ ^ 2 + ‖v‖ₑ ^ 2) := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- A real bound `|a|² ≤ c |u|²` in `[0, ∞]`. -/
lemma enorm_sq_le_of_real' {a : E} {u : F} {c : ℝ} (hc : 0 ≤ c) (h : ‖a‖ ^ 2 ≤ c * ‖u‖ ^ 2) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal c * ‖u‖ₑ ^ 2 := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- `|δ (u + v)|² ≤ 2 δ² (|u|² + |v|²)`. -/
lemma norm_smul_add_sq_le [NormedSpace ℝ E] (δ : ℝ) (u v : E) :
    ‖δ • (u + v)‖ ^ 2 ≤ 2 * δ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have h4 : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith

/-- The quasi-triangle inequality `D(U, W) ≤ 2 (D(U, V) + D(V, W))`. -/
lemma lintegral_sub_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {U V W : α → E}
    (hUV : AEMeasurable (fun a => ‖U a - V a‖ₑ ^ 2) μ) :
    ∫⁻ a, ‖U a - W a‖ₑ ^ 2 ∂μ
      ≤ 2 * (∫⁻ a, ‖U a - V a‖ₑ ^ 2 ∂μ + ∫⁻ a, ‖V a - W a‖ₑ ^ 2 ∂μ) := by
  rw [← lintegral_add_left' hUV, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun a => ?_
  have h : ‖U a - W a‖ₑ ≤ ‖U a - V a‖ₑ + ‖V a - W a‖ₑ := by
    rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
    exact edist_triangle _ _ _
  exact (pow_le_pow_left₀ (zero_le) h 2).trans (ennreal_add_sq_le _ _)

end Dist

section Coeff

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ} {𝓕 : Filtration ℝ m0}
  {x x' : ℝ → Ω → Vec n} {y y' : ℝ → Ω → Vec m} {z z' : ℝ → Ω → Mat m d}

lemma aemeasurable_sub_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {U V : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) (hV : InM2 P 𝓕 T V) :
    AEMeasurable (fun p : Ω × ℝ => ‖U p.2 p.1 - V p.2 p.1‖ₑ ^ 2)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
  (hU.memLp_prod.sub hV.memLp_prod).1.enorm.pow_const 2

/-- The second moment of the difference of two triples of `ℳ²` processes, for `P ⊗ dt` on
`[0, T]`, is the sum of the squared distances of the components. -/
lemma meanSq_tripleExt_sub (hx : InM2 P 𝓕 T x) (hy : InM2 P 𝓕 T y)
    (hx' : InM2 P 𝓕 T x') (hy' : InM2 P 𝓕 T y') :
    meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))
        (fun p => ItoStep.tripleExt T x y z p - ItoStep.tripleExt T x' y' z' p)
      = distM2 P T x x' + distM2 P T y y' + distM2 P T z z' := by
  unfold meanSq distM2
  calc _ = ∫⁻ p, (‖x p.2 p.1 - x' p.2 p.1‖ₑ ^ 2 + ‖y p.2 p.1 - y' p.2 p.1‖ₑ ^ 2)
        + ‖z p.2 p.1 - z' p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_tripleProcess_eq_tripleExt (P := P) (T := T) x y z,
          ae_tripleProcess_eq_tripleExt (P := P) (T := T) x' y' z'] with p h1 h2
        rw [← h1, ← h2, enorm_sq_eq_ofReal, norm_tripleProcess_sub_sq, enorm_sq_eq_ofReal,
          enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ENNReal.ofReal_add (by positivity)
            (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = _ := by
        rw [lintegral_add_left' (f := fun p : Ω × ℝ => ‖x p.2 p.1 - x' p.2 p.1‖ₑ ^ 2
          + ‖y p.2 p.1 - y' p.2 p.1‖ₑ ^ 2)
            ((aemeasurable_sub_sq hx hx').add (aemeasurable_sub_sq hy hy')),
          lintegral_add_left' (aemeasurable_sub_sq hx hx')]

/-- **The distance of a Lipschitz coefficient along two `ℳ²` triples.**
`𝔼 ∫_0^T |φ(Θ) - φ(Θ')|² ≤ 4 L² (D(x, x') + D(y, y') + D(z, z'))`. -/
lemma lintegral_alongSol_sub_le {E : Type*} [NormedAddCommGroup E]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (hx : InM2 P 𝓕 T x) (hy : InM2 P 𝓕 T y) (hz : InM2 P 𝓕 T z)
    (hx' : InM2 P 𝓕 T x') (hy' : InM2 P 𝓕 T y') (hz' : InM2 P 𝓕 T z') :
    ∫⁻ p, ‖alongSol P φ x y z p.2 p.1 - alongSol P φ x' y' z' p.2 p.1‖ₑ ^ 2
        ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))
      ≤ ENNReal.ofReal (4 * L ^ 2)
        * (distM2 P T x x' + distM2 P T y y' + distM2 P T z z') := by
  have hF : Measurable fun p : Ω × ℝ =>
      ItoStep.tripleExt T x y z p - ItoStep.tripleExt T x' y' z' p :=
    (ItoStep.measurable_tripleExt hx.measurable hy.measurable hz.measurable).sub
      (ItoStep.measurable_tripleExt hx'.measurable hy'.measurable hz'.measurable)
  rw [← meanSq_tripleExt_sub hx hy hx' hy']
  calc _ ≤ ∫⁻ p, (2 * ENNReal.ofReal L ^ 2
          * ‖ItoStep.tripleExt T x y z p - ItoStep.tripleExt T x' y' z' p‖ₑ ^ 2
        + 2 * ENNReal.ofReal L ^ 2 * ∫⁻ ω, ‖ItoStep.tripleExt T x y z (ω, p.2)
          - ItoStep.tripleExt T x' y' z' (ω, p.2)‖ₑ ^ 2 ∂P)
        ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
        lintegral_mono_ae (ae_enorm_alongSol_sub_sq_le hlip hx hy hz hx' hy' hz')
    _ = 2 * ENNReal.ofReal L ^ 2 * meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))
          (fun p => ItoStep.tripleExt T x y z p - ItoStep.tripleExt T x' y' z' p)
        + 2 * ENNReal.ofReal L ^ 2 * meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))
          (fun p => ItoStep.tripleExt T x y z p - ItoStep.tripleExt T x' y' z' p) := by
        rw [lintegral_add_left' ((hF.enorm.pow_const 2).const_mul _).aemeasurable,
          lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
          lintegral_meanSq_slice hF]
        rfl
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hL]
        ring

/-- **The distance of two shifted sources.** If `U = a + δ (φ(Θ) + ℓ)` and
`U' = a + δ (φ(Θ') + ℓ')` almost everywhere, with `|ℓ - ℓ'|² ≤ c |w - w'|²`, then
`D(U, U') ≤ 2 δ² (4 L² (D(x, x') + D(y, y') + D(z, z')) + c D(w, w'))`. -/
lemma dist_shift_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    {a ℓ ℓ' U U' : ℝ → Ω → E} {w w' : ℝ → Ω → F} (δ : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      U p.2 p.1 = a p.2 p.1 + δ • (alongSol P φ x y z p.2 p.1 + ℓ p.2 p.1))
    (hU' : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      U' p.2 p.1 = a p.2 p.1 + δ • (alongSol P φ x' y' z' p.2 p.1 + ℓ' p.2 p.1))
    (hℓ : ∀ s ω, ‖ℓ s ω - ℓ' s ω‖ ^ 2 ≤ c * ‖w s ω - w' s ω‖ ^ 2)
    (hw : AEMeasurable (fun p : Ω × ℝ => ‖w p.2 p.1 - w' p.2 p.1‖ₑ ^ 2)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hx : InM2 P 𝓕 T x) (hy : InM2 P 𝓕 T y) (hz : InM2 P 𝓕 T z)
    (hx' : InM2 P 𝓕 T x') (hy' : InM2 P 𝓕 T y') (hz' : InM2 P 𝓕 T z') :
    distM2 P T U U' ≤ ENNReal.ofReal (2 * δ ^ 2) * (ENNReal.ofReal (4 * L ^ 2)
      * (distM2 P T x x' + distM2 P T y y' + distM2 P T z z')
        + ENNReal.ofReal c * distM2 P T w w') := by
  have hb := lintegral_alongSol_sub_le hL hlip hx hy hz hx' hy' hz'
  unfold distM2 at hb ⊢
  calc _ = ∫⁻ p, ‖δ • ((alongSol P φ x y z p.2 p.1 - alongSol P φ x' y' z' p.2 p.1)
          + (ℓ p.2 p.1 - ℓ' p.2 p.1))‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hU, hU'] with p h1 h2
        rw [h1, h2]
        congr 2
        module
    _ ≤ ∫⁻ p, ENNReal.ofReal (2 * δ ^ 2)
          * (‖alongSol P φ x y z p.2 p.1 - alongSol P φ x' y' z' p.2 p.1‖ₑ ^ 2
            + ENNReal.ofReal c * ‖w p.2 p.1 - w' p.2 p.1‖ₑ ^ 2)
          ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
        refine lintegral_mono fun p => ?_
        refine (enorm_sq_le_of_real (by positivity) (norm_smul_add_sq_le δ _ _)).trans ?_
        gcongr
        exact enorm_sq_le_of_real' hc (hℓ _ _)
    _ = ENNReal.ofReal (2 * δ ^ 2)
          * (∫⁻ p, ‖alongSol P φ x y z p.2 p.1 - alongSol P φ x' y' z' p.2 p.1‖ₑ ^ 2
              ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))
            + ENNReal.ofReal c * ∫⁻ p, ‖w p.2 p.1 - w' p.2 p.1‖ₑ ^ 2
              ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ (hw.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by gcongr

end Coeff

section Terminal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ} {gen : Generator Ω n m d}

/-- **The distance of two shifted terminal sources.**
`𝔼|δ (g(ξ) - G ξ) - δ (g(ξ') - G ξ')|² ≤ 2 δ² (4 L² + |G|²) 𝔼|ξ - ξ'|²`. -/
lemma distL2_shift_η_le {G : Matrix (Fin m) (Fin n) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω))
    (hgm : ∀ ν ∈ P2 (Vec n), Measurable fun p : Ω × Vec n => gen.g p.1 p.2 ν)
    (η : Ω → Vec m) (δ : ℝ) {ξ ξ' : Ω → Vec n} (hξ : MemLp ξ 2 P) (hξ' : MemLp ξ' 2 P) :
    distL2 P (fun ω => η ω + δ • (gen.g ω (ξ ω) (law P ξ) - Matrix.toEuclideanLin G (ξ ω)))
        (fun ω => η ω + δ • (gen.g ω (ξ' ω) (law P ξ') - Matrix.toEuclideanLin G (ξ' ω)))
      ≤ ENNReal.ofReal (2 * δ ^ 2) * (ENNReal.ofReal (4 * L ^ 2) * distL2 P ξ ξ'
        + ENNReal.ofReal (‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) :
            Vec n →L[ℝ] Vec m)‖ ^ 2) * distL2 P ξ ξ') := by
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  have hg := memLp_g_sub hL hlip hgm hξ hξ'
  have hgb := integral_norm_g_sub_sq_le hlip hξ hξ'
  have hδξ : MemLp (fun ω => ξ ω - ξ' ω) 2 P := hξ.sub hξ'
  have hδξm : AEMeasurable (fun ω => ‖ξ ω - ξ' ω‖ₑ ^ 2) P := hδξ.1.enorm.pow_const 2
  have hgb' : ∫⁻ ω, ‖gen.g ω (ξ ω) (law P ξ) - gen.g ω (ξ' ω) (law P ξ')‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (4 * L ^ 2) * distL2 P ξ ξ' := by
    rw [← ofReal_integral_sq hg, distL2, ← ofReal_integral_sq hδξ,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hgb
  unfold distL2 at hgb' ⊢
  calc _ = ∫⁻ ω, ‖δ • ((gen.g ω (ξ ω) (law P ξ) - gen.g ω (ξ' ω) (law P ξ'))
          + (Matrix.toEuclideanLin G (ξ' ω) - Matrix.toEuclideanLin G (ξ ω)))‖ₑ ^ 2 ∂P := by
        refine lintegral_congr fun ω => ?_
        congr 2
        module
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * δ ^ 2)
          * (‖gen.g ω (ξ ω) (law P ξ) - gen.g ω (ξ' ω) (law P ξ')‖ₑ ^ 2
            + ENNReal.ofReal (‖G'‖ ^ 2) * ‖ξ ω - ξ' ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (enorm_sq_le_of_real (by positivity) (norm_smul_add_sq_le δ _ _)).trans ?_
        gcongr
        refine enorm_sq_le_of_real' (by positivity) ?_
        have h1 : ‖Matrix.toEuclideanLin G (ξ' ω) - Matrix.toEuclideanLin G (ξ ω)‖
            ≤ ‖G'‖ * ‖ξ ω - ξ' ω‖ := by
          rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]
          exact G'.le_opNorm _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h2
        exact h2
    _ = ENNReal.ofReal (2 * δ ^ 2)
          * (∫⁻ ω, ‖gen.g ω (ξ ω) (law P ξ) - gen.g ω (ξ' ω) (law P ξ')‖ₑ ^ 2 ∂P
            + ENNReal.ofReal (‖G'‖ ^ 2) * ∫⁻ ω, ‖ξ ω - ξ' ω‖ₑ ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ (hδξm.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by gcongr

end Terminal

section Moments

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {k : ℕ} {𝓕 : Filtration ℝ m0}

/-- A square-integrable Itô process on `[0, T]` is square integrable at every time. -/
lemma memLp_of_isL2ItoProcessOn {X a M : ℝ → Ω → Vec k} {X₀ : Ω → Vec k}
    (h : LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn 𝓕 P T X X₀ a M) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : MemLp (X t) 2 P := by
  have h1 := memLp_setIntegral_of_memLp_prod ht.1
    (LevyStochCalc.Ito.FiniteHorizon.memLp_prod_Icc_mono ht.2 h.drift_memLp)
  exact ((h.initial_memLp.add h1).add (h.martingale.memLp t ht.1 ht.2)).ae_eq
    (h.decomposition t ht.1 ht.2).symm

end Moments

section Stability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ} {𝓕 : Filtration ℝ m0}

/-- The squared distance of two sources:
`𝔼 ∫_0^T (|δφ|² + |δψ|² + |δγ|²) + 𝔼|δη|²`. -/
def distSrc (P : Measure Ω) (T : ℝ) (s₁ s₂ : ContSources Ω n m d) : ℝ≥0∞ :=
  distM2 P T s₁.φ s₂.φ + distM2 P T s₁.ψ s₂.ψ + distM2 P T s₁.γ s₂.γ + distL2 P s₁.η s₂.η

/-- **The stability estimate in `[0, ∞]`.** The inequality of `cont_stability` for two
solutions from one initial value, read with the distances `distL2`, `distM2`, `distSrc`. -/
lemma enn_of_real_stability {C : ℝ} (hC : 0 ≤ C) {ξ₀ : Ω → Vec n}
    {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}
    {s₁ s₂ : ContSources Ω n m d} (hs₁ : s₁.Admissible P 𝓕 T) (hs₂ : s₂.Admissible P 𝓕 T)
    (hZ : InM2 P 𝓕 T Z) (hZ' : InM2 P 𝓕 T Z') {t : ℝ}
    (hXt : MemLp (fun ω => X t ω - X' t ω) 2 P) (hYt : MemLp (fun ω => Y t ω - Y' t ω) 2 P)
    (h : ∫ ω, ‖X t ω - X' t ω‖ ^ 2 ∂P + ∫ ω, ‖Y t ω - Y' t ω‖ ^ 2 ∂P
        + ∫ ω, ∫ s in Set.Icc 0 T, ‖Z s ω - Z' s ω‖ ^ 2 ∂volume ∂P
      ≤ C * (∫ ω, ‖ξ₀ ω - ξ₀ ω‖ ^ 2 ∂P
        + ∫ ω, ∫ s in Set.Icc 0 T, (‖s₁.φ s ω - s₂.φ s ω‖ ^ 2 + ‖s₁.ψ s ω - s₂.ψ s ω‖ ^ 2
          + ‖s₁.γ s ω - s₂.γ s ω‖ ^ 2) ∂volume ∂P
        + ∫ ω, ‖s₁.η ω - s₂.η ω‖ ^ 2 ∂P)) :
    distL2 P (X t) (X' t) + distL2 P (Y t) (Y' t) + distM2 P T Z Z'
      ≤ ENNReal.ofReal C * distSrc P T s₁ s₂ := by
  set μ := P.prod (volume.restrict (Set.Icc (0 : ℝ) T)) with hμ
  have hδZ : MemLp (fun p : Ω × ℝ => Z p.2 p.1 - Z' p.2 p.1) 2 μ :=
    hZ.memLp_prod.sub hZ'.memLp_prod
  have hZi : ∫ ω, ∫ s in Set.Icc 0 T, ‖Z s ω - Z' s ω‖ ^ 2 ∂volume ∂P
      = ∫ p, ‖Z p.2 p.1 - Z' p.2 p.1‖ ^ 2 ∂μ :=
    (integral_prod (fun p : Ω × ℝ => ‖Z p.2 p.1 - Z' p.2 p.1‖ ^ 2) hδZ.norm.integrable_sq).symm
  have hφ : MemLp (fun p : Ω × ℝ => s₁.φ p.2 p.1 - s₂.φ p.2 p.1) 2 μ :=
    hs₁.φ.memLp_prod.sub hs₂.φ.memLp_prod
  have hψ : MemLp (fun p : Ω × ℝ => s₁.ψ p.2 p.1 - s₂.ψ p.2 p.1) 2 μ :=
    hs₁.ψ.memLp_prod.sub hs₂.ψ.memLp_prod
  have hγ : MemLp (fun p : Ω × ℝ => s₁.γ p.2 p.1 - s₂.γ p.2 p.1) 2 μ :=
    hs₁.γ.memLp_prod.sub hs₂.γ.memLp_prod
  have hη : MemLp (fun ω => s₁.η ω - s₂.η ω) 2 P := hs₁.η.2.sub hs₂.η.2
  have hsum : Integrable (fun p : Ω × ℝ => ‖s₁.φ p.2 p.1 - s₂.φ p.2 p.1‖ ^ 2
      + ‖s₁.ψ p.2 p.1 - s₂.ψ p.2 p.1‖ ^ 2 + ‖s₁.γ p.2 p.1 - s₂.γ p.2 p.1‖ ^ 2) μ :=
    (hφ.norm.integrable_sq.add hψ.norm.integrable_sq).add hγ.norm.integrable_sq
  have hSi : ∫ ω, ∫ s in Set.Icc 0 T, (‖s₁.φ s ω - s₂.φ s ω‖ ^ 2 + ‖s₁.ψ s ω - s₂.ψ s ω‖ ^ 2
      + ‖s₁.γ s ω - s₂.γ s ω‖ ^ 2) ∂volume ∂P
      = ∫ p, (‖s₁.φ p.2 p.1 - s₂.φ p.2 p.1‖ ^ 2 + ‖s₁.ψ p.2 p.1 - s₂.ψ p.2 p.1‖ ^ 2
        + ‖s₁.γ p.2 p.1 - s₂.γ p.2 p.1‖ ^ 2) ∂μ := (integral_prod _ hsum).symm
  have hSe : ENNReal.ofReal (∫ p, (‖s₁.φ p.2 p.1 - s₂.φ p.2 p.1‖ ^ 2
      + ‖s₁.ψ p.2 p.1 - s₂.ψ p.2 p.1‖ ^ 2 + ‖s₁.γ p.2 p.1 - s₂.γ p.2 p.1‖ ^ 2) ∂μ)
      = distM2 P T s₁.φ s₂.φ + distM2 P T s₁.ψ s₂.ψ + distM2 P T s₁.γ s₂.γ := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum (ae_of_all _ fun _ => by positivity)]
    have hφm : AEMeasurable (fun p : Ω × ℝ => ‖s₁.φ p.2 p.1 - s₂.φ p.2 p.1‖ₑ ^ 2) μ :=
      hφ.1.enorm.pow_const 2
    have hψm : AEMeasurable (fun p : Ω × ℝ => ‖s₁.ψ p.2 p.1 - s₂.ψ p.2 p.1‖ₑ ^ 2) μ :=
      hψ.1.enorm.pow_const 2
    unfold distM2
    rw [← lintegral_add_left' hφm, ← lintegral_add_left' (f := fun p : Ω × ℝ =>
      ‖s₁.φ p.2 p.1 - s₂.φ p.2 p.1‖ₑ ^ 2 + ‖s₁.ψ p.2 p.1 - s₂.ψ p.2 p.1‖ₑ ^ 2) (hφm.add hψm)]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ← enorm_sq_eq_ofReal,
      ← enorm_sq_eq_ofReal, ← enorm_sq_eq_ofReal]
  have h0 : ∫ ω, ‖ξ₀ ω - ξ₀ ω‖ ^ 2 ∂P = 0 := by simp
  rw [h0, zero_add, hZi, hSi] at h
  have h1 := ENNReal.ofReal_le_ofReal h
  have hn1 : 0 ≤ ∫ ω, ‖X t ω - X' t ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  have hn2 : 0 ≤ ∫ ω, ‖Y t ω - Y' t ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  have hn3 : 0 ≤ ∫ p, ‖Z p.2 p.1 - Z' p.2 p.1‖ ^ 2 ∂μ := integral_nonneg fun _ => by positivity
  have hn4 : 0 ≤ ∫ p, (‖s₁.φ p.2 p.1 - s₂.φ p.2 p.1‖ ^ 2 + ‖s₁.ψ p.2 p.1 - s₂.ψ p.2 p.1‖ ^ 2
      + ‖s₁.γ p.2 p.1 - s₂.γ p.2 p.1‖ ^ 2) ∂μ := integral_nonneg fun _ => by positivity
  have hn5 : 0 ≤ ∫ ω, ‖s₁.η ω - s₂.η ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  rw [ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3, ENNReal.ofReal_add hn1 hn2,
    ENNReal.ofReal_mul hC, ENNReal.ofReal_add hn4 hn5, ofReal_integral_sq hXt,
    ofReal_integral_sq hYt, ofReal_integral_sq hδZ, hSe, ofReal_integral_sq hη] at h1
  exact h1

/-- **The output distance.** If at every `t ∈ [0, T]`
`𝔼|δX_t|² + 𝔼|δY_t|² + 𝔼 ∫_0^T |δZ|² ≤ K`, then
`D(X) + D(Y) + D(Z) + 𝔼|δX_T|² ≤ (T + 2) K`. -/
lemma out_bound (hT : 0 ≤ T) {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m}
    {Z Z' : ℝ → Ω → Mat m d} (hX : InM2 P 𝓕 T X) (hX' : InM2 P 𝓕 T X')
    (hY : InM2 P 𝓕 T Y) (hY' : InM2 P 𝓕 T Y') {K : ℝ≥0∞}
    (h : ∀ t ∈ Set.Icc 0 T, distL2 P (X t) (X' t) + distL2 P (Y t) (Y' t) + distM2 P T Z Z' ≤ K) :
    distM2 P T X X' + distM2 P T Y Y' + distM2 P T Z Z' + distL2 P (X T) (X' T)
      ≤ (ENNReal.ofReal T + 2) * K := by
  have hT' : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hXY : distM2 P T X X' + distM2 P T Y Y' ≤ ENNReal.ofReal T * K := by
    unfold distM2
    rw [← lintegral_add_left' (aemeasurable_sub_sq hX hX'),
      lintegral_prod_symm (fun p : Ω × ℝ => ‖X p.2 p.1 - X' p.2 p.1‖ₑ ^ 2
        + ‖Y p.2 p.1 - Y' p.2 p.1‖ₑ ^ 2)
        ((aemeasurable_sub_sq hX hX').add (aemeasurable_sub_sq hY hY'))]
    calc _ ≤ ∫⁻ _ : ℝ, K ∂(volume.restrict (Set.Icc (0 : ℝ) T)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          refine le_trans (le_of_eq ?_) (le_self_add.trans (h s hs))
          have hm : AEMeasurable (fun ω => ‖X s ω - X' s ω‖ₑ ^ 2) P :=
            ((((hX.adapted s hs).mono (𝓕.le s)).sub ((hX'.adapted s hs).mono
              (𝓕.le s))).measurable.enorm.pow_const 2).aemeasurable
          rw [distL2, distL2, ← lintegral_add_left' hm]
      _ = ENNReal.ofReal T * K := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_Icc, sub_zero, mul_comm]
  have hZ : distM2 P T Z Z' ≤ K := le_add_self.trans (h 0 h0)
  have hXT : distL2 P (X T) (X' T) ≤ K := (le_self_add.trans le_self_add).trans (h T hT')
  calc _ ≤ ENNReal.ofReal T * K + K + K := add_le_add (add_le_add hXY hZ) hXT
    _ = _ := by ring

end Stability

section Sources

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ} {𝓕 : Filtration ℝ m0} {gen : Generator Ω n m d}
  {x x' : ℝ → Ω → Vec n} {y y' : ℝ → Ω → Vec m} {z z' : ℝ → Ω → Mat m d}

/-- The constant `M = 4 L² + (β₁ |G^*|)² + (β₁ |G^*|)² + (β₂ |G|)² + |G|²` of the shifted
sources, with the operator norms of `G^*` on vectors and on matrices and of `G`. -/
def contM (G : Matrix (Fin m) (Fin n) ℝ) (d : ℕ) (β₁ β₂ L : ℝ) : ℝ :=
  4 * L ^ 2
    + (β₁ * ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose) :
        Vec m →L[ℝ] Vec n)‖) ^ 2
    + (β₁ * ‖(Mat.leftMulL (l := d) G.transpose : Mat m d →L[ℝ] Mat n d)‖) ^ 2
    + (β₂ * ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) :
        Vec n →L[ℝ] Vec m)‖) ^ 2
    + ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) : Vec n →L[ℝ] Vec m)‖ ^ 2

lemma contM_nonneg (G : Matrix (Fin m) (Fin n) ℝ) (d : ℕ) (β₁ β₂ L : ℝ) :
    0 ≤ contM G d β₁ β₂ L := by
  unfold contM
  positivity

/-- `|β A u - β A v|² ≤ (β |A|)² |u - v|²`. -/
lemma norm_smul_clm_sub_sq_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (β : ℝ) (u v : E) :
    ‖β • A u - β • A v‖ ^ 2 ≤ (β * ‖A‖) ^ 2 * ‖u - v‖ ^ 2 := by
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_assoc]
  gcongr
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

/-- `s'` is the shift of the sources `src` by `δ` along the input `(x, y, z, ξ)`: its drift,
diffusion and driver sources are `P ⊗ dt`-almost everywhere on `Ω × [0, T]` equal to
`φ + δ (b(Θ) + β₁ G^* y)`, `ψ + δ (σ(Θ) + β₁ G^* z)`, `γ + δ (f(Θ) - β₂ G x)`, and its terminal
source is `η + δ (g(ξ, ℙ_ξ) - G ξ)`. -/
structure IsShift (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ δ : ℝ) (src s' : ContSources Ω n m d)
    (x : ℝ → Ω → Vec n) (y : ℝ → Ω → Vec m) (z : ℝ → Ω → Mat m d) (ξ : Ω → Vec n) :
    Prop where
  φ : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), s'.φ p.2 p.1 = src.φ p.2 p.1
    + δ • (alongSol P gen.b x y z p.2 p.1 + β₁ • Matrix.toEuclideanLin G.transpose (y p.2 p.1))
  ψ : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), s'.ψ p.2 p.1 = src.ψ p.2 p.1
    + δ • (alongSol P gen.σ x y z p.2 p.1 + β₁ • Mat.leftMul G.transpose (z p.2 p.1))
  γ : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), s'.γ p.2 p.1 = src.γ p.2 p.1
    + δ • (alongSol P gen.f x y z p.2 p.1 - β₂ • Matrix.toEuclideanLin G (x p.2 p.1))
  η : s'.η = fun ω => src.η ω + δ • (gen.g ω (ξ ω) (law P ξ) - Matrix.toEuclideanLin G (ξ ω))

/-- **The distance of two shifted sources.** For the shifted sources of two inputs
`(x, y, z, ξ)`, `(x', y', z', ξ')` with one `δ`,
`distSrc ≤ 2 δ² · 4 M · (D(x, x') + D(y, y') + D(z, z') + 𝔼|ξ - ξ'|²)`. -/
theorem distSrc_shift_le {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ L : ℝ} (hL : 0 ≤ L)
    (hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t))
    (hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t))
    (hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t))
    (hlg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω))
    (hgm : ∀ ν ∈ P2 (Vec n), Measurable fun p : Ω × Vec n => gen.g p.1 p.2 ν)
    {src s₁ s₂ : ContSources Ω n m d} {δ : ℝ} {ξ ξ' : Ω → Vec n}
    (h₁ : IsShift P T gen G β₁ β₂ δ src s₁ x y z ξ)
    (h₂ : IsShift P T gen G β₁ β₂ δ src s₂ x' y' z' ξ')
    (hx : InM2 P 𝓕 T x) (hy : InM2 P 𝓕 T y) (hz : InM2 P 𝓕 T z)
    (hx' : InM2 P 𝓕 T x') (hy' : InM2 P 𝓕 T y') (hz' : InM2 P 𝓕 T z')
    (hξ : MemLp ξ 2 P) (hξ' : MemLp ξ' 2 P) :
    distSrc P T s₁ s₂ ≤ ENNReal.ofReal (2 * δ ^ 2) * (4 * ENNReal.ofReal (contM G d β₁ β₂ L)
      * (distM2 P T x x' + distM2 P T y y' + distM2 P T z z' + distL2 P ξ ξ')) := by
  have h1φ := h₁.φ
  have h2φ := h₂.φ
  have h1ψ := h₁.ψ
  have h2ψ := h₂.ψ
  have h1γ := h₁.γ
  have h2γ := h₂.γ
  have h1η := h₁.η
  have h2η := h₂.η
  set Gt' : Vec m →L[ℝ] Vec n := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose) with hGt'
  set Gz' : Mat m d →L[ℝ] Mat n d := Mat.leftMulL G.transpose with hGz'
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  have hφ := dist_shift_le hL hlb δ (a := src.φ)
    (ℓ := fun s ω => β₁ • Matrix.toEuclideanLin G.transpose (y s ω))
    (ℓ' := fun s ω => β₁ • Matrix.toEuclideanLin G.transpose (y' s ω))
    (c := (β₁ * ‖Gt'‖) ^ 2) (by positivity) h1φ h2φ
    (fun s ω => norm_smul_clm_sub_sq_le Gt' β₁ _ _) (aemeasurable_sub_sq hy hy')
    hx hy hz hx' hy' hz'
  have hψ := dist_shift_le hL hlσ δ (a := src.ψ)
    (ℓ := fun s ω => β₁ • Mat.leftMul G.transpose (z s ω))
    (ℓ' := fun s ω => β₁ • Mat.leftMul G.transpose (z' s ω))
    (c := (β₁ * ‖Gz'‖) ^ 2) (by positivity) h1ψ h2ψ
    (fun s ω => norm_smul_clm_sub_sq_le Gz' β₁ _ _) (aemeasurable_sub_sq hz hz')
    hx hy hz hx' hy' hz'
  have hγ := dist_shift_le hL hlf δ (a := src.γ) (U := s₁.γ) (U' := s₂.γ)
    (ℓ := fun s ω => -(β₂ • Matrix.toEuclideanLin G (x s ω)))
    (ℓ' := fun s ω => -(β₂ • Matrix.toEuclideanLin G (x' s ω)))
    (c := (β₂ * ‖G'‖) ^ 2) (by positivity)
    (h1γ.mono fun p hp => by rw [hp, sub_eq_add_neg]) (h2γ.mono fun p hp => by
      rw [hp, sub_eq_add_neg])
    (fun s ω => by
      rw [neg_sub_neg, norm_sub_rev]
      exact norm_smul_clm_sub_sq_le G' β₂ _ _) (aemeasurable_sub_sq hx hx')
    hx hy hz hx' hy' hz'
  have hη := distL2_shift_η_le (G := G) hL hlg hgm src.η δ hξ hξ'
  rw [← h1η, ← h2η] at hη
  set c2 := ENNReal.ofReal (2 * δ ^ 2)
  set A := ENNReal.ofReal (4 * L ^ 2)
  set M' := ENNReal.ofReal (contM G d β₁ β₂ L)
  set D3 := distM2 P T x x' + distM2 P T y y' + distM2 P T z z'
  have hM : ∀ {c : ℝ}, c ≤ contM G d β₁ β₂ L → ENNReal.ofReal c ≤ M' := fun h =>
    ENNReal.ofReal_le_ofReal h
  have hpos : 0 ≤ (β₁ * ‖Gt'‖) ^ 2 ∧ 0 ≤ (β₁ * ‖Gz'‖) ^ 2 ∧ 0 ≤ (β₂ * ‖G'‖) ^ 2 ∧
      0 ≤ ‖G'‖ ^ 2 ∧ 0 ≤ 4 * L ^ 2 := ⟨by positivity, by positivity, by positivity,
    by positivity, by positivity⟩
  have hA : A ≤ M' := hM (by unfold contM; linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1])
  have hC1 : ENNReal.ofReal ((β₁ * ‖Gt'‖) ^ 2) ≤ M' :=
    hM (by unfold contM; linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2])
  have hC2 : ENNReal.ofReal ((β₁ * ‖Gz'‖) ^ 2) ≤ M' :=
    hM (by unfold contM; linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2])
  have hC3 : ENNReal.ofReal ((β₂ * ‖G'‖) ^ 2) ≤ M' :=
    hM (by unfold contM; linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2])
  have hC4 : ENNReal.ofReal (‖G'‖ ^ 2) ≤ M' :=
    hM (by unfold contM; linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2])
  have h3 : ∀ {C : ℝ≥0∞}, C ≤ M' → 3 * A + C ≤ 4 * M' := fun hC =>
    (add_le_add (by gcongr : 3 * A ≤ 3 * M') hC).trans (le_of_eq (by ring))
  have h4 : A + ENNReal.ofReal (‖G'‖ ^ 2) ≤ 4 * M' :=
    (add_le_add hA hC4).trans (by
      rw [← two_mul]
      gcongr
      norm_num)
  unfold distSrc
  calc _ ≤ c2 * (A * D3 + ENNReal.ofReal ((β₁ * ‖Gt'‖) ^ 2) * distM2 P T y y')
        + c2 * (A * D3 + ENNReal.ofReal ((β₁ * ‖Gz'‖) ^ 2) * distM2 P T z z')
        + c2 * (A * D3 + ENNReal.ofReal ((β₂ * ‖G'‖) ^ 2) * distM2 P T x x')
        + c2 * (A * distL2 P ξ ξ' + ENNReal.ofReal (‖G'‖ ^ 2) * distL2 P ξ ξ') :=
        add_le_add (add_le_add (add_le_add hφ hψ) hγ) hη
    _ = c2 * ((3 * A + ENNReal.ofReal ((β₂ * ‖G'‖) ^ 2)) * distM2 P T x x'
        + (3 * A + ENNReal.ofReal ((β₁ * ‖Gt'‖) ^ 2)) * distM2 P T y y'
        + (3 * A + ENNReal.ofReal ((β₁ * ‖Gz'‖) ^ 2)) * distM2 P T z z'
        + (A + ENNReal.ofReal (‖G'‖ ^ 2)) * distL2 P ξ ξ') := by
        simp only [D3]
        ring
    _ ≤ c2 * ((4 * M') * distM2 P T x x' + (4 * M') * distM2 P T y y'
        + (4 * M') * distM2 P T z z' + (4 * M') * distL2 P ξ ξ') := by
        gcongr c2 * (?_ * _ + ?_ * _ + ?_ * _ + ?_ * _) <;>
          first | exact h3 hC3 | exact h3 hC1 | exact h3 hC2
    _ = _ := by
        simp only [D3]
        ring

end Sources

end ContStep

end Acceptance

end MVFBSDE
