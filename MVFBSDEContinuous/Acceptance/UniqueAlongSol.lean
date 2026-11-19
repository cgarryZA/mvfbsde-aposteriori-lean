/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.UniqueAlongSol
import MVFBSDEContinuous.Acceptance.WellPosedStability
import MVFBSDEContinuous.Acceptance.WellPosedPrinted

/-!
# Uniqueness for (1.1) with the drift and the driver measurable along the solutions

`fbsde_unique_aeMeasurable`: the argument of `fbsde_unique_measurable`, with the joint
measurability of the drift and the driver along the two solutions taken as a hypothesis on the
solutions instead of being derived from that of the coefficients.

`fbsde_unique_printed_aeMeasurable`: the same with (H.1)(3) for the coefficients read in `ℳ²`,
through the generator modified on the Lebesgue-null set of times at which one of
`b, σ, f (·, s, 0, δ₀)` has infinite second moment (`WellPosedPrinted.trimGen`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MVFBSDE.ItoStep
open scoped ENNReal NNReal RealInnerProductSpace

namespace MVFBSDE

set_option linter.unusedSectionVars false

namespace Acceptance

set_option maxHeartbeats 400000 in
/-- **Uniqueness for (1.1) under (H.1), with the drift and the driver measurable along the
solutions.** Two solutions of (1.1) in `PaperSolutionAE` from the same initial value, along which
the differences of the drifts and of the drivers are almost everywhere strongly measurable for
`P ⊗ dt`, agree: `X` and `Y` almost surely at every `t ∈ [0, T]`, and `Z`
`dt ⊗ dP`-almost everywhere on `[0, T]`. -/
theorem fbsde_unique_aeMeasurable : PaperSpec.fbsde_unique_aeMeasurable := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσm hb0
    X X' Y Y' Z Z' h h' hδbm hδfm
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
  -- the coefficients along the solutions
  have hσA := aestronglyMeasurable_alongSol (φ := gen.σ) hσm h.X_mem h.Y_mem h.Z_mem
  have hσB := aestronglyMeasurable_alongSol (φ := gen.σ) hσm h'.X_mem h'.Y_mem h'.Z_mem
  have hδb := memLp_prod_alongSol_sub hlb h.X_mem h.Y_mem h.Z_mem h'.X_mem h'.Y_mem h'.Z_mem
    hδbm
  have hδf := memLp_prod_alongSol_sub hlf h.X_mem h.Y_mem h.Z_mem h'.X_mem h'.Y_mem h'.Z_mem
    hδfm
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

open WellPosedPrinted in
/-- A coefficient modified on a Lebesgue-null set of times, evaluated along a process, agrees with
the coefficient `P ⊗ dt`-almost everywhere. -/
lemma ae_trimCorr_along {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {n m d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : Set ℝ} (hN : volume N = 0)
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} (Θ : Ω × ℝ → Triple n m d)
    (μ : ℝ → Measure (Triple n m d)) :
    (fun p : Ω × ℝ => φ p.1 p.2 (Θ p) (μ p.2))
      =ᵐ[P.prod (volume.restrict (Set.Icc (0 : ℝ) T))]
        fun p => shiftCoeff (trimCorr N φ) φ p.1 p.2 (Θ p) (μ p.2) := by
  have hNae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ∉ N :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hNae] with p hp
  exact (shiftCoeff_trimCorr_of_notMem hp _ _).symm

open WellPosedPrinted in
/-- **Uniqueness for (1.1) under (H.1) with (H.1)(3) read in `ℳ²`, with the drift and the driver
measurable along the solutions.** Two solutions of (1.1) in `PaperSolutionAE` from the same
initial value, along which the differences of the drifts and of the drivers are almost
everywhere strongly measurable for `P ⊗ dt`, agree. -/
theorem fbsde_unique_printed_aeMeasurable : PaperSpec.fbsde_unique_printed_aeMeasurable := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb0 hσ0 hf0
    X X' Y Y' Z Z' hs hs' hδb hδf
  obtain ⟨hNm, hN0, hNT⟩ := trimSet_spec hb0 hσ0 hf0
  set N := trimSet P T gen
  have hb := ae_trimCorr_along (P := P) (T := T) (φ := gen.b) hN0
    (fun p => tripleProcess X Y Z p.2 p.1) (fun s => law P (tripleProcess X Y Z s))
  have hb' := ae_trimCorr_along (P := P) (T := T) (φ := gen.b) hN0
    (fun p => tripleProcess X' Y' Z' p.2 p.1) (fun s => law P (tripleProcess X' Y' Z' s))
  have hf := ae_trimCorr_along (P := P) (T := T) (φ := gen.f) hN0
    (fun p => tripleProcess X Y Z p.2 p.1) (fun s => law P (tripleProcess X Y Z s))
  have hf' := ae_trimCorr_along (P := P) (T := T) (φ := gen.f) hN0
    (fun p => tripleProcess X' Y' Z' p.2 p.1) (fun s => law P (tripleProcess X' Y' Z' s))
  refine fbsde_unique_aeMeasurable n m d hn hm hd T hT Ω P S ξ₀ (trimGen N gen) G α β₁ β₂ L
    (assumptionH1_trimGen hH hAd) (isAdapted_trimGen hAd N)
    (measurableW2_trim (φ := gen.σ) hσ hσ0.measurable hNm hNT) (inM2_trim hb0 hNm)
    X X' Y Y' Z Z' ((paperSolutionAE_trimGen_iff hN0).2 hs)
    ((paperSolutionAE_trimGen_iff hN0).2 hs') ?_ ?_
  · refine hδb.congr ?_
    filter_upwards [hb, hb'] with p h1 h2
    exact congrArg₂ (· - ·) h1 h2
  · refine hδf.congr ?_
    filter_upwards [hf, hf'] with p h1 h2
    exact congrArg₂ (· - ·) h1 h2

end Acceptance

end MVFBSDE
