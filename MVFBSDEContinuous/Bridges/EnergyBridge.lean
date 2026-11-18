/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.HorizonM2Weak
import LevyStochCalc.Ito.FiniteHorizonBrownian
import LevyStochCalc.Ito.FiniteHorizonWeighted
import MVFBSDE.AprioriBound

/-!
# Solutions on `[0, T]` and the expected product identity

The Itô integral `IsMatItoIntegralAt` of a finite-horizon setting, and the differences of two
solutions of (1.1) in `PaperSolutionAE`, fit the interface of the expected product identity of
LevyStochCalc (`LevyStochCalc.Ito.FiniteHorizon`).

* `BrownianSetting.integral_itoIntegral_mul`,
  `BrownianSettingOn.integral_mul_of_isMatItoIntegralAt`: the rows of two Itô integrals
  satisfy `𝔼[J_a J'_b] = 𝔼 ∫_0^t ∑_j H^{aj} K^{bj} ds`, in a `BrownianSetting` and, read in the
  extension of the space, on `[0, T]`.
* `BrownianSettingOn.condExp_eq_of_isMatItoIntegralAt`,
  `BrownianSettingOn.hasOrthogonalIncrementsOn_sub`: a family of Itô integrals on `[0, T]` is a
  martingale, and the difference of two families has orthogonal increments.
* `BrownianSettingOn.hasPolarisedIsometryOn_sub`: for a real matrix `A`, `A (J₁ - J₂)` and
  `J₃ - J₄` satisfy the polarised isometry with the integrands `A (H₁ - H₂)` and `H₃ - H₄`.
* `alongSol P φ X Y Z`: a coefficient evaluated along a triple, `s ↦ φ(s, Θ_s, ℙ_{Θ_s})`;
  `integral_norm_alongSol_sub_sq_le`, `memLp_prod_alongSol_sub`, `ae_alongSol_sub_eq_zero`,
  `lintegral_alongSol_sq_lt_top`: the Lipschitz bounds of (H.1)(2) along `ℳ²` triples.
* `PaperSolutionAE.exists_forward`, `PaperSolutionAE.exists_backward`: the two equations of a
  solution with families of Itô integrals, the backward one written forward in time.
* `isL2ItoProcessOn_sub_forward`, `isL2ItoProcessOn_sub_backward`: `X - X'` and `Y - Y'` are
  square-integrable Itô processes on `[0, T]`, with drifts the differences of `b` and of `-f`
  along the solutions and martingale parts the differences of the Itô integrals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MVFBSDE

set_option linter.unusedSectionVars false

section Row

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The row `a` of the Itô integral of a `BrownianSetting` is the sum over the coordinates of the
scalar integrals of the entries. -/
lemma BrownianSetting.itoIntegral_apply (S : BrownianSetting P d) {T : ℝ} {k : ℕ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (t : ℝ) (ω : Ω) (a : Fin k) :
    S.itoIntegral hH t ω a = ∑ j, stochasticIntegralBrownian (S.motion.W j) S.filtration
      (S.isBrownianFiltration j) (fun ω s => extendByZero T H s ω (a, j))
      (hH.measurable_entry a j) (hH.progressive_entry a j) (hH.lintegral_entry_lt_top a j) t ω :=
  rfl

/-- The entries of an integrand are square integrable for the product measure on `[0, t]`. -/
lemma IsItoIntegrand.memLp_entry {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} {k : ℕ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P 𝓕 T H) (a : Fin k) (j : Fin d) (t : ℝ) :
    MemLp (fun p : Ω × ℝ => extendByZero T H p.2 p.1 (a, j)) 2
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) :=
  LevyStochCalc.Ito.SecondMoment.memLp_two_prod (hH.measurable_entry a j)
    (LevyStochCalc.Ito.FiniteHorizon.energy_lt_top_of_forall_pos
      (hH.lintegral_entry_lt_top a j) t)

/-- **The row isometry of the Itô integral of a `BrownianSetting`.** For two integrands `H`, `K`
on `[0, T]`, rows `a`, `b` and `t ≥ 0`,
`𝔼[(∫_0^t H dW)_a (∫_0^t K dW)_b] = 𝔼 ∫_0^t ∑_j H^{aj}_s K^{bj}_s ds`, the integrands extended by
zero outside `[0, T]`. -/
theorem BrownianSetting.integral_itoIntegral_mul (S : BrownianSetting P d) {T : ℝ} {k l : ℕ}
    {H : ℝ → Ω → Mat k d} {K : ℝ → Ω → Mat l d} (hH : IsItoIntegrand P S.filtration T H)
    (hK : IsItoIntegrand P S.filtration T K) (a : Fin k) (b : Fin l) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, S.itoIntegral hH t ω a * S.itoIntegral hK t ω b ∂P
      = ∫ ω, ∫ s in Set.Icc (0 : ℝ) t,
          ∑ j, extendByZero T H s ω (a, j) * extendByZero T K s ω (b, j) ∂volume ∂P := by
  set I : Fin d → Ω → ℝ := fun j => stochasticIntegralBrownian (S.motion.W j) S.filtration
    (S.isBrownianFiltration j) (fun ω s => extendByZero T H s ω (a, j))
    (hH.measurable_entry a j) (hH.progressive_entry a j) (hH.lintegral_entry_lt_top a j) t
    with hIdef
  set I' : Fin d → Ω → ℝ := fun j => stochasticIntegralBrownian (S.motion.W j) S.filtration
    (S.isBrownianFiltration j) (fun ω s => extendByZero T K s ω (b, j))
    (hK.measurable_entry b j) (hK.progressive_entry b j) (hK.lintegral_entry_lt_top b j) t
    with hI'def
  have hS : ∀ j, MemLp (I j) 2 P := fun j =>
    stochasticIntegralBrownian_memLp (S.motion.W j) S.filtration (S.isBrownianFiltration j) _
      (hH.measurable_entry a j) (hH.progressive_entry a j) (hH.lintegral_entry_lt_top a j) t
  have hS' : ∀ j, MemLp (I' j) 2 P := fun j =>
    stochasticIntegralBrownian_memLp (S.motion.W j) S.filtration (S.isBrownianFiltration j) _
      (hK.measurable_entry b j) (hK.progressive_entry b j) (hK.lintegral_entry_lt_top b j) t
  have hint : ∀ j l, Integrable (fun ω => I j ω * I' l ω) P := fun j l =>
    (hS j).integrable_mul (hS' l)
  -- the entries of the product
  have hdiag : ∀ j, ∫ ω, I j ω * I' j ω ∂P
      = ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, extendByZero T H s ω (a, j) * extendByZero T K s ω (b, j)
          ∂volume ∂P := by
    intro j
    rcases ht.eq_or_lt with rfl | ht'
    · have h0 : (fun ω => I j ω * I' j ω) =ᵐ[P] fun _ => (0 : ℝ) := by
        filter_upwards [stochasticIntegralBrownian_ae_zero_of_nonpos (S.motion.W j) S.filtration
          (S.isBrownianFiltration j) _ (hH.measurable_entry a j) (hH.progressive_entry a j)
          (hH.lintegral_entry_lt_top a j) (le_refl (0 : ℝ))] with ω hω
        simp only [hIdef, hω, Pi.zero_apply, zero_mul]
      have hnull : volume.restrict (Set.Icc (0 : ℝ) 0) = 0 := by simp
      rw [integral_congr_ae h0, hnull]
      simp
    · exact LevyStochCalc.Ito.SecondMoment.integral_mul_stochasticIntegralBrownian
        (S.motion.W j) S.filtration (S.isBrownianFiltration j) (hH.measurable_entry a j)
        (hH.progressive_entry a j) (hH.lintegral_entry_lt_top a j) (hK.measurable_entry b j)
        (hK.progressive_entry b j) (hK.lintegral_entry_lt_top b j) ht'
  have hoff : ∀ j l, j ≠ l → ∫ ω, I j ω * I' l ω ∂P = 0 := fun j l hjl =>
    MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero S.motion hjl
      S.isBrownianFiltration (hH.measurable_entry a j) (hH.progressive_entry a j)
      (hH.lintegral_entry_lt_top a j) (hK.measurable_entry b l) (hK.progressive_entry b l)
      (hK.lintegral_entry_lt_top b l) ht
  have hL : ∫ ω, S.itoIntegral hH t ω a * S.itoIntegral hK t ω b ∂P
      = ∑ j, ∫ ω, I j ω * I' j ω ∂P := by
    have hexp : (fun ω => S.itoIntegral hH t ω a * S.itoIntegral hK t ω b)
        = fun ω => ∑ j, ∑ l, I j ω * I' l ω := by
      funext ω
      rw [S.itoIntegral_apply, S.itoIntegral_apply, Finset.sum_mul_sum]
    rw [hexp, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => hint j l,
      Finset.sum_eq_single j (fun l _ hlj => hoff j l (Ne.symm hlj))
        (fun hj => absurd (Finset.mem_univ j) hj)]
  -- the right side, entry by entry
  have hHK : ∀ j, Integrable (fun p : Ω × ℝ => extendByZero T H p.2 p.1 (a, j)
      * extendByZero T K p.2 p.1 (b, j)) (P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) :=
    fun j => (hH.memLp_entry a j t).integrable_mul (hK.memLp_entry b j t)
  have hslice : ∀ᵐ ω ∂P, ∀ j, Integrable (fun s => extendByZero T H s ω (a, j)
      * extendByZero T K s ω (b, j)) (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    rw [ae_all_iff]
    exact fun j => (hHK j).prod_right_ae
  have hR : ∫ ω, ∫ s in Set.Icc (0 : ℝ) t,
        ∑ j, extendByZero T H s ω (a, j) * extendByZero T K s ω (b, j) ∂volume ∂P
      = ∑ j, ∫ ω, ∫ s in Set.Icc (0 : ℝ) t,
          extendByZero T H s ω (a, j) * extendByZero T K s ω (b, j) ∂volume ∂P := by
    have h1 : (fun ω => ∫ s in Set.Icc (0 : ℝ) t,
          ∑ j, extendByZero T H s ω (a, j) * extendByZero T K s ω (b, j))
        =ᵐ[P] fun ω => ∑ j, ∫ s in Set.Icc (0 : ℝ) t,
          extendByZero T H s ω (a, j) * extendByZero T K s ω (b, j) := by
      filter_upwards [hslice] with ω hω
      exact integral_finsetSum _ fun j _ => hω j
    rw [integral_congr_ae h1]
    exact integral_finsetSum _ fun j _ => (hHK j).integral_prod_left
  rw [hL, hR]
  exact Finset.sum_congr rfl fun j _ => hdiag j

end Row

section Horizon

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {d : ℕ}

/-- A process in `ℳ²` is square integrable for `P ⊗ dt` on `[0, T]`. -/
lemma InM2.memLp_prod {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {𝓕 : Filtration ℝ m0} {U : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) :
    MemLp (fun p : Ω × ℝ => U p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  set F : Ω × ℝ → E := fun p => extendByZero T U p.2 p.1 with hFdef
  have hF : Measurable F := hU.measurable
  have hmem : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), p.2 ∈ Set.Icc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hae : (fun p : Ω × ℝ => U p.2 p.1) =ᵐ[P.prod (volume.restrict (Set.Icc (0 : ℝ) T))] F := by
    filter_upwards [hmem] with p hp
    simp [hFdef, extendByZero, Set.indicator_of_mem hp]
  refine (memLp_of_meanSq_lt_top hF.aestronglyMeasurable ?_).ae_eq hae.symm
  unfold meanSq
  rw [lintegral_prod _ (hF.enorm.pow_const 2).aemeasurable]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) hU.sq_integrable
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp [hFdef, extendByZero, Set.indicator_of_mem hs]

namespace Bridges.BrownianSettingOn

variable (S : BrownianSettingOn P T d)

/-- **The row isometry of the Itô integral on `[0, T]`.** For `ℳ²` integrands `H`, `K`, their
Itô integrals `J`, `J'` at `t ∈ [0, T]` and rows `a`, `b`,
`𝔼[J_a J'_b] = 𝔼 ∫_0^t ∑_j H^{aj}_s K^{bj}_s ds`. -/
theorem integral_mul_of_isMatItoIntegralAt (hT : 0 < T) {k l : ℕ} {H : ℝ → Ω → Mat k d}
    {K : ℝ → Ω → Mat l d} (hH : InM2 P S.filtration T H) (hK : InM2 P S.filtration T K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {J : Ω → Vec k} {J' : Ω → Vec l}
    (hJ : IsMatItoIntegralAt P S.filtration T S.W H t J)
    (hJ' : IsMatItoIntegralAt P S.filtration T S.W K t J') (a : Fin k) (b : Fin l) :
    ∫ ω, J ω a * J' ω b ∂P
      = ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, ∑ j, H s ω (a, j) * K s ω (b, j) ∂volume ∂P := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  obtain ⟨V, hV, hVH⟩ := hH.exists_isItoIntegrand_ae_eq
  obtain ⟨V', hV', hVK⟩ := hK.exists_isItoIntegrand_ae_eq
  have hV₁ := S.isItoIntegrand_extend hT.le B hV
  have hV₁' := S.isItoIntegrand_extend hT.le B hV'
  have e := S.itoIntegral_extend hT B hV hV₁ (fun _ _ => rfl) ht
    (isMatItoIntegralAt_congr ht hVH hJ)
  have e' := S.itoIntegral_extend hT B hV' hV₁' (fun _ _ => rfl) ht
    (isMatItoIntegralAt_congr ht hVK hJ')
  have hrow := (S.extend hT.le B).integral_itoIntegral_mul hV₁ hV₁' a b ht.1
  have hl : ∫ ω, J ω a * J' ω b ∂P = ∫ p, J p.1 a * J' p.1 b ∂(P.prod P') := by
    rw [integral_fun_fst (fun ω => J ω a * J' ω b)]
    simp
  have hl2 : ∫ p, J p.1 a * J' p.1 b ∂(P.prod P')
      = ∫ p, (S.extend hT.le B).itoIntegral hV₁ t p a
          * (S.extend hT.le B).itoIntegral hV₁' t p b ∂(P.prod P') := by
    refine integral_congr_ae ?_
    filter_upwards [e, e'] with p hp hp'
    rw [← hp, ← hp']
  set G : Ω → ℝ := fun ω => ∫ s in Set.Icc (0 : ℝ) t,
    ∑ j, extendByZero T V s ω (a, j) * extendByZero T V' s ω (b, j) with hGdef
  have hr : ∫ p, ∫ s in Set.Icc (0 : ℝ) t,
      ∑ j, extendByZero T (fun s (p : Ω × Ω') => V s p.1) s p (a, j)
        * extendByZero T (fun s (p : Ω × Ω') => V' s p.1) s p (b, j) ∂volume ∂(P.prod P')
      = ∫ ω, G ω ∂P := by
    have h1 := integral_fun_fst (μ := P) (ν := P') G
    simp only [probReal_univ, one_smul] at h1
    exact h1
  have hfin : ∫ ω, G ω ∂P
      = ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, ∑ j, H s ω (a, j) * K s ω (b, j) ∂volume ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hVH, hVK] with ω h1 h2
    refine integral_congr_ae ?_
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1,
      ae_restrict_of_ae_restrict_of_subset hsub h2, ae_restrict_mem measurableSet_Icc]
      with s hs1 hs2 hs
    have hsT : s ∈ Set.Icc 0 T := hsub hs
    simp only [extendByZero, Set.indicator_of_mem hsT, hs1, hs2]
  rw [hl, hl2, hrow, hr, hfin]

/-- **A family of Itô integrals on `[0, T]` is a martingale.** If `J_t` is the Itô integral of
an `ℳ²` integrand at every `t ∈ [0, T]`, then `𝔼[J_t | 𝓕_s] = J_s` for `0 ≤ s ≤ t ≤ T`. -/
theorem condExp_eq_of_isMatItoIntegralAt (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {J : ℝ → Ω → Vec k}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    P[J t | S.filtration s] =ᵐ[P] J s := by
  have htI : t ∈ Set.Icc 0 T := ⟨hs.trans hst, htT⟩
  have hsI : s ∈ Set.Icc 0 T := ⟨hs, hst.trans htT⟩
  refine condExp_euclidean_ae_eq
    ((S.memLp_of_isMatItoIntegralAt hT hH htI (hJ t htI)).integrable one_le_two) fun a => ?_
  have h1 := S.ae_eq_condExp_of_isMatItoIntegralAt hT hH hJ a htI
  have h2 := S.ae_eq_condExp_of_isMatItoIntegralAt hT hH hJ a hsI
  calc P[fun ω => J t ω a | S.filtration s]
      =ᵐ[P] P[P[fun ω => J T ω a | S.filtration t] | S.filtration s] := condExp_congr_ae h1
    _ =ᵐ[P] P[fun ω => J T ω a | S.filtration s] :=
        condExp_condExp_of_le (S.filtration.mono hst) (S.filtration.le t)
    _ =ᵐ[P] fun ω => J s ω a := h2.symm

/-- The difference of two families of Itô integrals on `[0, T]` of `ℳ²` integrands has
orthogonal increments on `[0, T]`. -/
theorem hasOrthogonalIncrementsOn_sub (hT : 0 < T) {k : ℕ} {H₁ H₂ : ℝ → Ω → Mat k d}
    (hH₁ : InM2 P S.filtration T H₁) (hH₂ : InM2 P S.filtration T H₂) {J₁ J₂ : ℝ → Ω → Vec k}
    (hJ₁ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H₁ t (J₁ t))
    (hJ₂ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H₂ t (J₂ t)) :
    LevyStochCalc.Ito.FiniteHorizon.HasOrthogonalIncrementsOn S.filtration P T
      (fun t ω => J₁ t ω - J₂ t ω) := by
  have hm₁ : ∀ t, 0 ≤ t → t ≤ T → MemLp (J₁ t) 2 P := fun t h0 hT' =>
    S.memLp_of_isMatItoIntegralAt hT hH₁ ⟨h0, hT'⟩ (hJ₁ t ⟨h0, hT'⟩)
  have hm₂ : ∀ t, 0 ≤ t → t ≤ T → MemLp (J₂ t) 2 P := fun t h0 hT' =>
    S.memLp_of_isMatItoIntegralAt hT hH₂ ⟨h0, hT'⟩ (hJ₂ t ⟨h0, hT'⟩)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  refine LevyStochCalc.Ito.FiniteHorizon.HasOrthogonalIncrementsOn.of_condExp
    (fun t h0 hT' => (hm₁ t h0 hT').sub (hm₂ t h0 hT')) ?_ ?_
  · filter_upwards [S.ae_eq_zero_of_isMatItoIntegralAt_zero hT hH₁ (hJ₁ 0 h0),
      S.ae_eq_zero_of_isMatItoIntegralAt_zero hT hH₂ (hJ₂ 0 h0)] with ω h1 h2
    simp [h1, h2]
  · intro s t hs hst htT
    have hi₁ := (hm₁ t (hs.trans hst) htT).integrable one_le_two
    have hi₂ := (hm₂ t (hs.trans hst) htT).integrable one_le_two
    filter_upwards [condExp_sub hi₁ hi₂ (S.filtration s),
      S.condExp_eq_of_isMatItoIntegralAt hT hH₁ hJ₁ hs hst htT,
      S.condExp_eq_of_isMatItoIntegralAt hT hH₂ hJ₂ hs hst htT] with ω e1 e2 e3
    change P[J₁ t - J₂ t | S.filtration s] ω = _
    rw [e1, Pi.sub_apply, e2, e3]

end Bridges.BrownianSettingOn

end Horizon

section Isometry

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {d : ℕ}

/-- `⟪A x, y⟫ = ∑_b ∑_a A_{ba} x_a y_b`. -/
lemma inner_toEuclideanLin_eq_sum {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℝ) (x : Vec k)
    (y : Vec l) :
    ⟪Matrix.toEuclideanLin A x, y⟫ = ∑ b, ∑ a, A b a * (x a * y b) := by
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⟪A h, z⟫ = ∑_b ∑_a A_{ba} ∑_j h^{aj} z^{bj}` for matrices `h`, `z`. -/
lemma inner_leftMul_eq_sum {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℝ) (h : Mat k d)
    (z : Mat l d) :
    ⟪Mat.leftMul A h, z⟫ = ∑ b, ∑ a, A b a * ∑ j, h (a, j) * z (b, j) := by
  simp only [Mat.leftMul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Mat.ofMatrix_apply, Matrix.mul_apply, Mat.toMatrix_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `∫ ((a - b) - (c - e)) = (∫ a - ∫ b) - (∫ c - ∫ e)` for integrable `a, b, c, e`. -/
lemma integral_sub_sub_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c e : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (he : Integrable e μ) :
    ∫ x, (a x - b x) - (c x - e x) ∂μ
      = (∫ x, a x ∂μ - ∫ x, b x ∂μ) - (∫ x, c x ∂μ - ∫ x, e x ∂μ) := by
  rw [integral_sub (f := fun x => a x - b x) (g := fun x => c x - e x) (ha.sub hb) (hc.sub he),
    integral_sub ha hb, integral_sub hc he]

namespace Bridges.BrownianSettingOn

variable (S : BrownianSettingOn P T d)

/-- **The polarised isometry through a matrix, for one pair.** For `ℳ²` integrands `H`, `K`,
their Itô integrals `J`, `J'` at `t ∈ [0, T]` and a real matrix `A`,
`𝔼⟪A J, J'⟫ = ∫ ⟪A H, K⟫ d(P ⊗ dt)` on `Ω × [0, t]`. -/
theorem integral_inner_toEuclideanLin_eq (hT : 0 < T) {k l : ℕ}
    (A : Matrix (Fin l) (Fin k) ℝ) {H : ℝ → Ω → Mat k d} {K : ℝ → Ω → Mat l d}
    (hH : InM2 P S.filtration T H) (hK : InM2 P S.filtration T K) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) {J : Ω → Vec k} {J' : Ω → Vec l}
    (hJ : IsMatItoIntegralAt P S.filtration T S.W H t J)
    (hJ' : IsMatItoIntegralAt P S.filtration T S.W K t J') :
    ∫ ω, ⟪Matrix.toEuclideanLin A (J ω), J' ω⟫ ∂P
      = ∫ p, ⟪Mat.leftMul A (H p.2 p.1), K p.2 p.1⟫
          ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) := by
  have hJm := S.memLp_of_isMatItoIntegralAt hT hH ht hJ
  have hJm' := S.memLp_of_isMatItoIntegralAt hT hK ht hJ'
  have hJa : ∀ a, MemLp (fun ω => J ω a) 2 P := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hJm
  have hJb : ∀ b, MemLp (fun ω => J' ω b) 2 P := fun b =>
    (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hJm'
  have hint : ∀ a b, Integrable (fun ω => J ω a * J' ω b) P := fun a b =>
    (hJa a).integrable_mul (hJb b)
  have hHp := LevyStochCalc.Ito.FiniteHorizon.memLp_prod_Icc_mono ht.2 hH.memLp_prod
  have hKp := LevyStochCalc.Ito.FiniteHorizon.memLp_prod_Icc_mono ht.2 hK.memLp_prod
  have hpint : ∀ a b j, Integrable (fun p : Ω × ℝ => H p.2 p.1 (a, j) * K p.2 p.1 (b, j))
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) := fun a b j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (a, j)).comp_memLp' hHp).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (b, j)).comp_memLp' hKp)
  have hpint' : ∀ a b, Integrable (fun p : Ω × ℝ => ∑ j, H p.2 p.1 (a, j) * K p.2 p.1 (b, j))
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) := fun a b =>
    integrable_finsetSum _ fun j _ => hpint a b j
  have hrow : ∀ a b, ∫ ω, J ω a * J' ω b ∂P
      = ∫ p, ∑ j, H p.2 p.1 (a, j) * K p.2 p.1 (b, j)
          ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) := by
    intro a b
    rw [S.integral_mul_of_isMatItoIntegralAt hT hH hK ht hJ hJ' a b,
      integral_prod _ (hpint' a b)]
  have hL : ∫ ω, ⟪Matrix.toEuclideanLin A (J ω), J' ω⟫ ∂P
      = ∑ b, ∑ a, A b a * ∫ ω, J ω a * J' ω b ∂P := by
    simp_rw [inner_toEuclideanLin_eq_sum]
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => (hint a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun a _ => (hint a b).const_mul _]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  have hR : ∫ p, ⟪Mat.leftMul A (H p.2 p.1), K p.2 p.1⟫
        ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) t)))
      = ∑ b, ∑ a, A b a * ∫ p, ∑ j, H p.2 p.1 (a, j) * K p.2 p.1 (b, j)
          ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) t))) := by
    simp_rw [inner_leftMul_eq_sum]
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
      (hpint' a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun a _ => (hpint' a b).const_mul _]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  rw [hL, hR]
  simp_rw [hrow]

/-- **The polarised isometry of differences of Itô integrals on `[0, T]`.** For `ℳ²` integrands
`H₁, H₂` (values in `ℝ^{k×d}`), `H₃, H₄` (values in `ℝ^{l×d}`), families `Jᵢ` of their Itô
integrals on `[0, T]` and a real `l × k` matrix `A`, the processes `A (J₁ - J₂)` and `J₃ - J₄`
satisfy the polarised isometry on `[0, T]` with the integrands `A (H₁ - H₂)` and `H₃ - H₄`. -/
theorem hasPolarisedIsometryOn_sub (hT : 0 < T) {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℝ)
    {H₁ H₂ : ℝ → Ω → Mat k d} {H₃ H₄ : ℝ → Ω → Mat l d}
    (hH₁ : InM2 P S.filtration T H₁) (hH₂ : InM2 P S.filtration T H₂)
    (hH₃ : InM2 P S.filtration T H₃) (hH₄ : InM2 P S.filtration T H₄)
    {J₁ J₂ : ℝ → Ω → Vec k} {J₃ J₄ : ℝ → Ω → Vec l}
    (hJ₁ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H₁ t (J₁ t))
    (hJ₂ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H₂ t (J₂ t))
    (hJ₃ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H₃ t (J₃ t))
    (hJ₄ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H₄ t (J₄ t)) :
    LevyStochCalc.Ito.FiniteHorizon.HasPolarisedIsometryOn P T
      (fun t ω => Matrix.toEuclideanLin A (J₁ t ω - J₂ t ω)) (fun t ω => J₃ t ω - J₄ t ω)
      (fun s ω => Mat.leftMul A (H₁ s ω - H₂ s ω)) (fun s ω => H₃ s ω - H₄ s ω) where
  integrand_left := (Mat.leftMulL A).comp_memLp' (hH₁.memLp_prod.sub hH₂.memLp_prod)
  integrand_right := hH₃.memLp_prod.sub hH₄.memLp_prod
  isometry t ht0 htT := by
    have ht : t ∈ Set.Icc 0 T := ⟨ht0, htT⟩
    set μ := P.prod (volume.restrict (Set.Icc (0 : ℝ) t)) with hμ
    have hJm : ∀ {k' : ℕ} {H : ℝ → Ω → Mat k' d} {J : ℝ → Ω → Vec k'},
        InM2 P S.filtration T H →
        (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)) →
        MemLp (J t) 2 P := fun hH hJ => S.memLp_of_isMatItoIntegralAt hT hH ht (hJ t ht)
    have hAm : ∀ {H : ℝ → Ω → Mat k d} {J : ℝ → Ω → Vec k}, InM2 P S.filtration T H →
        (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)) →
        MemLp (fun ω => Matrix.toEuclideanLin A (J t ω)) 2 P := fun hH hJ =>
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp_memLp' (hJm hH hJ)
    have hIi : ∀ {H : ℝ → Ω → Mat k d} {H' : ℝ → Ω → Mat l d} {J : ℝ → Ω → Vec k}
        {J' : ℝ → Ω → Vec l}, InM2 P S.filtration T H → InM2 P S.filtration T H' →
        (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)) →
        (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H' t (J' t)) →
        Integrable (fun ω => ⟪Matrix.toEuclideanLin A (J t ω), J' t ω⟫) P :=
      fun hH hH' hJ hJ' =>
        LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp (hAm hH hJ) (hJm hH' hJ')
    have hPm : ∀ {k' : ℕ} {H : ℝ → Ω → Mat k' d}, InM2 P S.filtration T H →
        MemLp (fun p : Ω × ℝ => H p.2 p.1) 2 μ := fun hH =>
      LevyStochCalc.Ito.FiniteHorizon.memLp_prod_Icc_mono htT hH.memLp_prod
    have hRi : ∀ {H : ℝ → Ω → Mat k d} {H' : ℝ → Ω → Mat l d}, InM2 P S.filtration T H →
        InM2 P S.filtration T H' →
        Integrable (fun p : Ω × ℝ => ⟪Mat.leftMul A (H p.2 p.1), H' p.2 p.1⟫) μ :=
      fun hH hH' => LevyStochCalc.Ito.FiniteHorizon.integrable_inner_of_memLp
        ((Mat.leftMulL A).comp_memLp' (hPm hH)) (hPm hH')
    have e : ∀ {H : ℝ → Ω → Mat k d} {H' : ℝ → Ω → Mat l d} {J : ℝ → Ω → Vec k}
        {J' : ℝ → Ω → Vec l}, InM2 P S.filtration T H → InM2 P S.filtration T H' →
        (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)) →
        (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H' t (J' t)) →
        ∫ ω, ⟪Matrix.toEuclideanLin A (J t ω), J' t ω⟫ ∂P
          = ∫ p, ⟪Mat.leftMul A (H p.2 p.1), H' p.2 p.1⟫ ∂μ := fun hH hH' hJ hJ' =>
      S.integral_inner_toEuclideanLin_eq hT A hH hH' ht (hJ t ht) (hJ' t ht)
    have hLexp : (fun ω => ⟪Matrix.toEuclideanLin A (J₁ t ω - J₂ t ω), J₃ t ω - J₄ t ω⟫)
        = fun ω => (⟪Matrix.toEuclideanLin A (J₁ t ω), J₃ t ω⟫
            - ⟪Matrix.toEuclideanLin A (J₁ t ω), J₄ t ω⟫)
          - (⟪Matrix.toEuclideanLin A (J₂ t ω), J₃ t ω⟫
            - ⟪Matrix.toEuclideanLin A (J₂ t ω), J₄ t ω⟫) := by
      funext ω
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hRexp : (fun p : Ω × ℝ => ⟪Mat.leftMul A (H₁ p.2 p.1 - H₂ p.2 p.1),
          H₃ p.2 p.1 - H₄ p.2 p.1⟫)
        = fun p => (⟪Mat.leftMul A (H₁ p.2 p.1), H₃ p.2 p.1⟫
            - ⟪Mat.leftMul A (H₁ p.2 p.1), H₄ p.2 p.1⟫)
          - (⟪Mat.leftMul A (H₂ p.2 p.1), H₃ p.2 p.1⟫
            - ⟪Mat.leftMul A (H₂ p.2 p.1), H₄ p.2 p.1⟫) := by
      funext p
      rw [← Mat.leftMulL_apply, map_sub, Mat.leftMulL_apply, Mat.leftMulL_apply,
        inner_sub_left, inner_sub_right, inner_sub_right]
    have hRint : Integrable (fun p : Ω × ℝ => ⟪Mat.leftMul A (H₁ p.2 p.1 - H₂ p.2 p.1),
        H₃ p.2 p.1 - H₄ p.2 p.1⟫) μ := by
      rw [hRexp]
      exact ((hRi hH₁ hH₃).sub (hRi hH₁ hH₄)).sub ((hRi hH₂ hH₃).sub (hRi hH₂ hH₄))
    change ∫ ω, ⟪Matrix.toEuclideanLin A (J₁ t ω - J₂ t ω), J₃ t ω - J₄ t ω⟫ ∂P
      = ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, ⟪Mat.leftMul A (H₁ s ω - H₂ s ω), H₃ s ω - H₄ s ω⟫
          ∂volume ∂P
    rw [← integral_prod _ hRint, hLexp, hRexp,
      integral_sub_sub_sub (hIi hH₁ hH₃ hJ₁ hJ₃) (hIi hH₁ hH₄ hJ₁ hJ₄) (hIi hH₂ hH₃ hJ₂ hJ₃)
        (hIi hH₂ hH₄ hJ₂ hJ₄),
      integral_sub_sub_sub (hRi hH₁ hH₃) (hRi hH₁ hH₄) (hRi hH₂ hH₃) (hRi hH₂ hH₄),
      e hH₁ hH₃ hJ₁ hJ₃, e hH₁ hH₄ hJ₁ hJ₄, e hH₂ hH₃ hJ₂ hJ₃, e hH₂ hH₄ hJ₂ hJ₄]

end Bridges.BrownianSettingOn

end Isometry

section Coefficients

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- A coefficient evaluated along a triple of processes: `s ↦ φ(s, Θ_s, ℙ_{Θ_s})` with
`Θ_s = (X_s, Y_s, Z_s)`. -/
def alongSol (P : Measure Ω) (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (s : ℝ) (ω : Ω) : E :=
  φ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))

/-- A process in `ℳ²` is square integrable at almost every time of `[0, T]`. -/
lemma InM2.ae_memLp {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {𝓕 : Filtration ℝ m0} {U : ℝ → Ω → F} (hU : InM2 P 𝓕 T U) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), MemLp (U s) 2 P :=
  LevyStochCalc.Ito.FiniteHorizon.ae_memLp_slice hU.memLp_prod

/-- The triple of square-integrable components is square integrable. -/
lemma memLp_tripleProcess {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    {s : ℝ} (hX : MemLp (X s) 2 P) (hY : MemLp (Y s) 2 P) (hZ : MemLp (Z s) 2 P) :
    MemLp (tripleProcess X Y Z s) 2 P := by
  have h := Triple.mkL.comp_memLp' (f := fun ω => (X s ω, Y s ω, Z s ω))
    (MemLp.of_fst_snd ⟨hX, MemLp.of_fst_snd ⟨hY, hZ⟩⟩)
  exact h

/-- The squared distance of two triples is the sum of the squared distances of the
components. -/
lemma norm_tripleProcess_sub_sq (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m)
    (Z Z' : ℝ → Ω → Mat m d) (s : ℝ) (ω : Ω) :
    ‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2
      = ‖X s ω - X' s ω‖ ^ 2 + ‖Y s ω - Y' s ω‖ ^ 2 + ‖Z s ω - Z' s ω‖ ^ 2 := by
  simp only [tripleProcess, Triple.mk_sub, Triple.norm_sq_mk]

/-- Lipschitz continuity in the state and the law, in `[0, ∞]`. -/
lemma IsLipschitzW2.enorm_sub_le {L : ℝ} {φ : Triple n m d → Measure (Triple n m d) → E}
    (h : IsLipschitzW2 L φ) {θ₁ θ₂ : Triple n m d} {μ₁ μ₂ : Measure (Triple n m d)}
    (hμ₁ : μ₁ ∈ P2 (Triple n m d)) (hμ₂ : μ₂ ∈ P2 (Triple n m d)) :
    ‖φ θ₁ μ₁ - φ θ₂ μ₂‖ₑ ≤ ENNReal.ofReal L * (‖θ₁ - θ₂‖ₑ + wasserstein2 μ₁ μ₂) := by
  have h1 := h θ₁ θ₂ μ₁ hμ₁ μ₂ hμ₂
  have hw : ENNReal.ofReal (wasserstein2 μ₁ μ₂).toReal = wasserstein2 μ₁ μ₂ :=
    ENNReal.ofReal_toReal (wasserstein2_lt_top hμ₁ hμ₂).ne
  rw [← ofReal_norm, ← ofReal_norm, ← hw, ← ENNReal.ofReal_add (norm_nonneg _)
    ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

variable {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

/-- **The difference of a Lipschitz coefficient along two triples, at a time.** If `φ` is
Lipschitz with constant `L ≥ 0` almost surely and the six components are square integrable at
`s ∈ [0, T]`, then `𝔼|φ(s, Θ_s, ℙ_{Θ_s}) - φ(s, Θ'_s, ℙ_{Θ'_s})|² ≤ 4 L² 𝔼|Θ_s - Θ'_s|²`. -/
lemma integral_norm_alongSol_sub_sq_le {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    {L : ℝ} (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hΘ : MemLp (tripleProcess X Y Z s) 2 P)
    (hΘ' : MemLp (tripleProcess X' Y' Z' s) 2 P) :
    ∫ ω, ‖alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω‖ ^ 2 ∂P
      ≤ 4 * L ^ 2 * ∫ ω, ‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2 ∂P := by
  set w := (wasserstein2 (law P (tripleProcess X Y Z s))
    (law P (tripleProcess X' Y' Z' s))).toReal with hw
  have hw2 : w ^ 2 ≤ ∫ ω, ‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2 ∂P :=
    toReal_wasserstein2_law_sq_le hΘ hΘ'
  have hint : Integrable (fun ω => ‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hΘ.sub hΘ').1).1 (hΘ.sub hΘ')
  have hpt : ∀ᵐ ω ∂P, ‖alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω‖ ^ 2
      ≤ 2 * L ^ 2 * (‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2 + w ^ 2) := by
    filter_upwards [hlip] with ω hω
    have h1 := hω s hs (tripleProcess X Y Z s ω) (tripleProcess X' Y' Z' s ω) _
      (law_mem_P2 hΘ) _ (law_mem_P2 hΘ')
    have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
    have h2 : ‖alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω‖ ^ 2
        ≤ (L * (‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ + w)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ - w),
      sq_nonneg L]
  calc ∫ ω, ‖alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω‖ ^ 2 ∂P
      ≤ ∫ ω, 2 * L ^ 2 * (‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2 + w ^ 2)
          ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
          ((hint.add (integrable_const _)).const_mul _) hpt
    _ = 2 * L ^ 2 * (∫ ω, ‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2 ∂P
          + w ^ 2) := by
        rw [integral_const_mul, integral_add hint (integrable_const _), integral_const]
        simp
    _ ≤ 4 * L ^ 2 * ∫ ω, ‖tripleProcess X Y Z s ω - tripleProcess X' Y' Z' s ω‖ ^ 2 ∂P := by
        nlinarith [sq_nonneg L]

/-- The difference of a Lipschitz coefficient along two triples is square integrable at a time
where it is almost everywhere strongly measurable and the six components are square
integrable. -/
lemma memLp_alongSol_sub {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hΘ : MemLp (tripleProcess X Y Z s) 2 P)
    (hΘ' : MemLp (tripleProcess X' Y' Z' s) 2 P)
    (hm : AEStronglyMeasurable (fun ω => alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω) P) :
    MemLp (fun ω => alongSol P φ X Y Z s ω - alongSol P φ X' Y' Z' s ω) 2 P := by
  set w := (wasserstein2 (law P (tripleProcess X Y Z s))
    (law P (tripleProcess X' Y' Z' s))).toReal with hw
  refine ((((hΘ.sub hΘ').norm).add (memLp_const w)).const_mul L).of_le hm ?_
  filter_upwards [hlip] with ω hω
  have h1 := hω s hs (tripleProcess X Y Z s ω) (tripleProcess X' Y' Z' s ω) _
    (law_mem_P2 hΘ) _ (law_mem_P2 hΘ')
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  refine h1.trans (le_of_eq ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  rfl

end Coefficients

section Product

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ m0}
  {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}

open MVFBSDE.ItoStep

/-- `(a + b)² ≤ 2 (a² + b²)` in `[0, ∞]`. -/
lemma ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast add_sq_le (a := a) (b := b)

/-- The triple of three `ℳ²` processes is square integrable for `P ⊗ dt` on `[0, T]`. -/
lemma memLp_prod_tripleProcess (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) :
    MemLp (fun p : Ω × ℝ => tripleProcess X Y Z p.2 p.1) 2
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  have h := Triple.mkL.comp_memLp'
    (f := fun p : Ω × ℝ => (X p.2 p.1, Y p.2 p.1, Z p.2 p.1))
    (MemLp.of_fst_snd ⟨hX.memLp_prod, MemLp.of_fst_snd ⟨hY.memLp_prod, hZ.memLp_prod⟩⟩)
  exact h

/-- On `[0, T]` the triple is its extension by zero, `P ⊗ dt`-almost everywhere. -/
lemma ae_tripleProcess_eq_tripleExt (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      tripleProcess X Y Z p.2 p.1 = tripleExt T X Y Z p := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
    with p hp
  exact tripleProcess_eq_tripleExt X Y Z hp p.1

/-- The second moment of the difference of two triples of `ℳ²` processes, for `P ⊗ dt` on
`[0, T]`, is finite. -/
lemma meanSq_prod_tripleExt_sub_lt_top (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : InM2 P 𝓕 T Z) (hX' : InM2 P 𝓕 T X') (hY' : InM2 P 𝓕 T Y') (hZ' : InM2 P 𝓕 T Z') :
    meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))
      (fun p => tripleExt T X Y Z p - tripleExt T X' Y' Z' p) < ∞ := by
  have h := (memLp_prod_tripleProcess hX hY hZ).sub (memLp_prod_tripleProcess hX' hY' hZ')
  have hae : (fun p : Ω × ℝ => tripleProcess X Y Z p.2 p.1 - tripleProcess X' Y' Z' p.2 p.1)
      =ᵐ[P.prod (volume.restrict (Set.Icc (0 : ℝ) T))]
        fun p => tripleExt T X Y Z p - tripleExt T X' Y' Z' p := by
    filter_upwards [ae_tripleProcess_eq_tripleExt (P := P) (T := T) X Y Z,
      ae_tripleProcess_eq_tripleExt (P := P) (T := T) X' Y' Z'] with p h1 h2
    rw [h1, h2]
  rw [meanSq_eq_eLpNorm_sq]
  exact ENNReal.pow_lt_top (h.ae_eq hae).2

/-- The second moment of a slice of a function on `Ω × ℝ`, integrated in time, is its second
moment for `P ⊗ dt`. -/
lemma lintegral_meanSq_slice {F : Ω × ℝ → Triple n m d} (hF : Measurable F)
    (ν : Measure ℝ) [SFinite ν] :
    ∫⁻ p, ∫⁻ ω, ‖F (ω, p.2)‖ₑ ^ 2 ∂P ∂(P.prod ν) = meanSq (P.prod ν) F := by
  have hm : Measurable fun s => ∫⁻ ω, ‖F (ω, s)‖ₑ ^ 2 ∂P :=
    (hF.enorm.pow_const 2).lintegral_prod_left'
  rw [lintegral_prod (f := fun p : Ω × ℝ => ∫⁻ ω, ‖F (ω, p.2)‖ₑ ^ 2 ∂P)
    (hm.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  unfold meanSq
  rw [lintegral_prod_symm' _ (hF.enorm.pow_const 2)]

/-- **The pointwise bound of a Lipschitz coefficient along two triples.** Outside a
`P ⊗ dt`-null subset of `Ω × [0, T]`,
`|φ(s, Θ_s, ℙ_{Θ_s}) - φ(s, Θ'_s, ℙ_{Θ'_s})|² ≤ 2 L² |Θ_s - Θ'_s|² + 2 L² 𝔼|Θ_s - Θ'_s|²`, the
triples read through their extensions by zero. -/
lemma ae_enorm_alongSol_sub_sq_le {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    {L : ℝ} (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) (hX' : InM2 P 𝓕 T X')
    (hY' : InM2 P 𝓕 T Y') (hZ' : InM2 P 𝓕 T Z') :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      ‖alongSol P φ X Y Z p.2 p.1 - alongSol P φ X' Y' Z' p.2 p.1‖ₑ ^ 2
        ≤ 2 * ENNReal.ofReal L ^ 2 * ‖tripleExt T X Y Z p - tripleExt T X' Y' Z' p‖ₑ ^ 2
          + 2 * ENNReal.ofReal L ^ 2
            * ∫⁻ ω, ‖tripleExt T X Y Z (ω, p.2) - tripleExt T X' Y' Z' (ω, p.2)‖ₑ ^ 2 ∂P := by
  have hgood : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ∈ Set.Icc 0 T ∧
      MemLp (tripleProcess X Y Z s) 2 P ∧ MemLp (tripleProcess X' Y' Z' s) 2 P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hX.ae_memLp, hY.ae_memLp, hZ.ae_memLp,
      hX'.ae_memLp, hY'.ae_memLp, hZ'.ae_memLp] with s hs h1 h2 h3 h4 h5 h6
    exact ⟨hs, memLp_tripleProcess h1 h2 h3, memLp_tripleProcess h4 h5 h6⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlip,
    Measure.quasiMeasurePreserving_snd.ae hgood] with p hω hp
  obtain ⟨hs, hΘ, hΘ'⟩ := hp
  have heq : ∀ ω, tripleExt T X Y Z (ω, p.2) - tripleExt T X' Y' Z' (ω, p.2)
      = tripleProcess X Y Z p.2 ω - tripleProcess X' Y' Z' p.2 ω := fun ω => by
    rw [tripleProcess_eq_tripleExt X Y Z hs, tripleProcess_eq_tripleExt X' Y' Z' hs]
  have h1 := (hω p.2 hs).enorm_sub_le (θ₁ := tripleProcess X Y Z p.2 p.1)
    (θ₂ := tripleProcess X' Y' Z' p.2 p.1) (law_mem_P2 hΘ) (law_mem_P2 hΘ')
  have hW := wasserstein2_law_sq_le hΘ.1.aemeasurable hΘ'.1.aemeasurable
  have hM : meanSq P (fun ω => tripleProcess X Y Z p.2 ω - tripleProcess X' Y' Z' p.2 ω)
      = ∫⁻ ω, ‖tripleExt T X Y Z (ω, p.2) - tripleExt T X' Y' Z' (ω, p.2)‖ₑ ^ 2 ∂P := by
    unfold meanSq
    simp_rw [heq]
  rw [← hM, heq p.1]
  set c := ENNReal.ofReal L
  calc ‖alongSol P φ X Y Z p.2 p.1 - alongSol P φ X' Y' Z' p.2 p.1‖ₑ ^ 2
      ≤ (c * (‖tripleProcess X Y Z p.2 p.1 - tripleProcess X' Y' Z' p.2 p.1‖ₑ
          + wasserstein2 (law P (tripleProcess X Y Z p.2))
            (law P (tripleProcess X' Y' Z' p.2)))) ^ 2 := pow_le_pow_left₀ bot_le h1 2
    _ = c ^ 2 * (‖tripleProcess X Y Z p.2 p.1 - tripleProcess X' Y' Z' p.2 p.1‖ₑ
          + wasserstein2 (law P (tripleProcess X Y Z p.2))
            (law P (tripleProcess X' Y' Z' p.2))) ^ 2 := mul_pow _ _ _
    _ ≤ c ^ 2 * (2 * (‖tripleProcess X Y Z p.2 p.1 - tripleProcess X' Y' Z' p.2 p.1‖ₑ ^ 2
          + wasserstein2 (law P (tripleProcess X Y Z p.2))
            (law P (tripleProcess X' Y' Z' p.2)) ^ 2)) := by gcongr; exact ennreal_add_sq_le _ _
    _ ≤ c ^ 2 * (2 * (‖tripleProcess X Y Z p.2 p.1 - tripleProcess X' Y' Z' p.2 p.1‖ₑ ^ 2
          + meanSq P (fun ω => tripleProcess X Y Z p.2 ω - tripleProcess X' Y' Z' p.2 ω))) := by
        gcongr
    _ = _ := by ring

/-- **The difference of a Lipschitz coefficient along two triples of `ℳ²` processes is square
integrable for `P ⊗ dt` on `[0, T]`**, when it is almost everywhere strongly measurable. -/
lemma memLp_prod_alongSol_sub {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    {L : ℝ} (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) (hX' : InM2 P 𝓕 T X')
    (hY' : InM2 P 𝓕 T Y') (hZ' : InM2 P 𝓕 T Z')
    (hm : AEStronglyMeasurable (fun p : Ω × ℝ =>
      alongSol P φ X Y Z p.2 p.1 - alongSol P φ X' Y' Z' p.2 p.1)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))) :
    MemLp (fun p : Ω × ℝ => alongSol P φ X Y Z p.2 p.1 - alongSol P φ X' Y' Z' p.2 p.1) 2
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  set G : Ω × ℝ → Triple n m d := fun p => tripleExt T X Y Z p - tripleExt T X' Y' Z' p
    with hGdef
  have hGm : Measurable G := (measurable_tripleExt hX.measurable hY.measurable hZ.measurable).sub
    (measurable_tripleExt hX'.measurable hY'.measurable hZ'.measurable)
  have hG := meanSq_prod_tripleExt_sub_lt_top hX hY hZ hX' hY' hZ'
  refine memLp_of_meanSq_lt_top hm ?_
  have hb := ae_enorm_alongSol_sub_sq_le hlip hX hY hZ hX' hY' hZ'
  set c := ENNReal.ofReal L
  have hm1 : Measurable fun p : Ω × ℝ => 2 * c ^ 2 * ‖G p‖ₑ ^ 2 :=
    (hGm.enorm.pow_const 2).const_mul _
  calc meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))
        (fun p : Ω × ℝ => alongSol P φ X Y Z p.2 p.1 - alongSol P φ X' Y' Z' p.2 p.1)
      ≤ ∫⁻ p, (2 * c ^ 2 * ‖G p‖ₑ ^ 2 + 2 * c ^ 2 * ∫⁻ ω, ‖G (ω, p.2)‖ₑ ^ 2 ∂P)
          ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := lintegral_mono_ae hb
    _ = 2 * c ^ 2 * meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) G
          + 2 * c ^ 2 * meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) G := by
        rw [lintegral_add_left hm1, lintegral_const_mul _ (hGm.enorm.pow_const 2),
          lintegral_const_mul' _ _ (by finiteness), lintegral_meanSq_slice hGm]
        rfl
    _ < ∞ := by finiteness

/-- **Vanishing of the difference of a Lipschitz coefficient.** If two triples of `ℳ²` processes
agree `P ⊗ dt`-almost everywhere on `Ω × [0, T]`, so do the values of a Lipschitz coefficient
along them. -/
lemma ae_alongSol_sub_eq_zero {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    {L : ℝ} (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) (hX' : InM2 P 𝓕 T X')
    (hY' : InM2 P 𝓕 T Y') (hZ' : InM2 P 𝓕 T Z')
    (h0 : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      tripleExt T X Y Z p = tripleExt T X' Y' Z' p) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      alongSol P φ X Y Z p.2 p.1 = alongSol P φ X' Y' Z' p.2 p.1 := by
  have hs := LevyStochCalc.Ito.FiniteHorizon.ae_ae_eq_slice_of_ae_eq_prod h0
  have hs' : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∫⁻ ω, ‖tripleExt T X Y Z (ω, s) - tripleExt T X' Y' Z' (ω, s)‖ₑ ^ 2 ∂P = 0 := by
    filter_upwards [hs] with s hs
    rw [lintegral_congr_ae (g := fun _ => 0) (hs.mono fun ω hω => by simp [hω])]
    simp
  filter_upwards [ae_enorm_alongSol_sub_sq_le hlip hX hY hZ hX' hY' hZ', h0,
    Measure.quasiMeasurePreserving_snd.ae hs'] with p hb hp hp'
  rw [hp, sub_self, enorm_zero, hp'] at hb
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    nonpos_iff_eq_zero, pow_eq_zero_iff, enorm_eq_zero, sub_eq_zero] at hb
  exact hb

/-- **A Lipschitz coefficient with an `ℳ²` value at the origin, along an `ℳ²` triple.** If
`φ(·, ·, 0, δ₀) ∈ ℳ²` and `φ` is Lipschitz almost surely, then
`𝔼 ∫_0^T |φ(s, Θ_s, ℙ_{Θ_s})|² ds < ∞`. -/
lemma lintegral_alongSol_sq_lt_top {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {L : ℝ}
    (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (h0 : InM2 P 𝓕 T fun t ω => φ ω t 0 (Measure.dirac 0)) (hX : InM2 P 𝓕 T X)
    (hY : InM2 P 𝓕 T Y) (hZ : InM2 P 𝓕 T Z) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖alongSol P φ X Y Z s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  set Θe : Ω × ℝ → Triple n m d := tripleExt T X Y Z with hΘe
  have hΘm : Measurable Θe := measurable_tripleExt hX.measurable hY.measurable hZ.measurable
  set φ0 : Ω × ℝ → E := fun p => extendByZero T (fun t ω => φ ω t 0 (Measure.dirac 0)) p.2 p.1
    with hφ0
  have hφ0m : Measurable φ0 := h0.measurable
  set c := ENNReal.ofReal L
  set B : Ω × ℝ → ℝ≥0∞ := fun p => 2 * ‖φ0 p‖ₑ ^ 2
    + 4 * c ^ 2 * (‖Θe p‖ₑ ^ 2 + ∫⁻ ω, ‖Θe (ω, p.2)‖ₑ ^ 2 ∂P) with hB
  have hBm : Measurable B := by
    refine ((hφ0m.enorm.pow_const 2).const_mul _).add (Measurable.const_mul ?_ _)
    exact (hΘm.enorm.pow_const 2).add
      ((hΘm.enorm.pow_const 2).lintegral_prod_left'.comp measurable_snd)
  have hgood : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ∈ Set.Icc 0 T ∧
      MemLp (tripleProcess X Y Z s) 2 P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hX.ae_memLp, hY.ae_memLp, hZ.ae_memLp]
      with s hs h1 h2 h3
    exact ⟨hs, memLp_tripleProcess h1 h2 h3⟩
  have hpt : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ‖alongSol P φ X Y Z s ω‖ₑ ^ 2 ≤ B (ω, s) := by
    filter_upwards [hlip] with ω hω
    filter_upwards [hgood] with s hs
    obtain ⟨hs, hΘ⟩ := hs
    have h1 := (hω s hs).enorm_sub_le (θ₁ := tripleProcess X Y Z s ω) (θ₂ := 0)
      (law_mem_P2 hΘ) dirac_zero_mem_P2
    have hW := wasserstein2_law_dirac_zero_sq (P := P) hΘ.1.aemeasurable
    have hΘs : ∀ ω', tripleProcess X Y Z s ω' = Θe (ω', s) := fun ω' =>
      tripleProcess_eq_tripleExt X Y Z hs ω'
    have hM : meanSq P (tripleProcess X Y Z s) = ∫⁻ ω', ‖Θe (ω', s)‖ₑ ^ 2 ∂P := by
      unfold meanSq
      simp_rw [hΘs]
    have hφ0s : φ0 (ω, s) = φ ω s 0 (Measure.dirac 0) := by
      simp [hφ0, extendByZero, Set.indicator_of_mem hs]
    rw [sub_zero] at h1
    have htri : ‖alongSol P φ X Y Z s ω‖ₑ ≤ ‖φ0 (ω, s)‖ₑ
        + c * (‖tripleProcess X Y Z s ω‖ₑ
          + wasserstein2 (law P (tripleProcess X Y Z s)) (Measure.dirac 0)) := by
      rw [hφ0s]
      calc ‖alongSol P φ X Y Z s ω‖ₑ
          = ‖φ ω s 0 (Measure.dirac 0)
              + (alongSol P φ X Y Z s ω - φ ω s 0 (Measure.dirac 0))‖ₑ := by
            rw [add_sub_cancel]
        _ ≤ ‖φ ω s 0 (Measure.dirac 0)‖ₑ
            + ‖alongSol P φ X Y Z s ω - φ ω s 0 (Measure.dirac 0)‖ₑ := enorm_add_le _ _
        _ ≤ _ := by gcongr; exact h1
    calc ‖alongSol P φ X Y Z s ω‖ₑ ^ 2
        ≤ (‖φ0 (ω, s)‖ₑ + c * (‖tripleProcess X Y Z s ω‖ₑ
          + wasserstein2 (law P (tripleProcess X Y Z s)) (Measure.dirac 0))) ^ 2 :=
          pow_le_pow_left₀ bot_le htri 2
      _ ≤ 2 * (‖φ0 (ω, s)‖ₑ ^ 2 + (c * (‖tripleProcess X Y Z s ω‖ₑ
          + wasserstein2 (law P (tripleProcess X Y Z s)) (Measure.dirac 0))) ^ 2) :=
          ennreal_add_sq_le _ _
      _ ≤ 2 * (‖φ0 (ω, s)‖ₑ ^ 2 + c ^ 2 * (2 * (‖tripleProcess X Y Z s ω‖ₑ ^ 2
          + wasserstein2 (law P (tripleProcess X Y Z s)) (Measure.dirac 0) ^ 2))) := by
          rw [mul_pow]; gcongr; exact ennreal_add_sq_le _ _
      _ = B (ω, s) := by
          rw [hW, hM, hΘs ω]
          simp only [hB]
          ring
  calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖alongSol P φ X Y Z s ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, B (ω, s) ∂volume ∂P :=
        lintegral_mono_ae (hpt.mono fun ω hω => lintegral_mono_ae hω)
    _ = ∫⁻ p, B p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
        (lintegral_prod _ hBm.aemeasurable).symm
    _ < ∞ := by
        have hΘfin : meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) Θe < ∞ := by
          have h := (memLp_prod_tripleProcess hX hY hZ).ae_eq
            (ae_tripleProcess_eq_tripleExt (P := P) (T := T) X Y Z)
          rw [meanSq_eq_eLpNorm_sq]
          exact ENNReal.pow_lt_top h.2
        have hφfin : meanSq (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) φ0 < ∞ := by
          have hae : (fun p : Ω × ℝ => φ p.1 p.2 0 (Measure.dirac 0))
              =ᵐ[P.prod (volume.restrict (Set.Icc (0 : ℝ) T))] φ0 := by
            filter_upwards [Measure.quasiMeasurePreserving_snd.ae
              (ae_restrict_mem measurableSet_Icc)] with p hp
            simp [hφ0, extendByZero, Set.indicator_of_mem hp]
          have h := h0.memLp_prod.ae_eq hae
          rw [meanSq_eq_eLpNorm_sq]
          exact ENNReal.pow_lt_top h.2
        have hm2 : Measurable fun p : Ω × ℝ => ‖Θe p‖ₑ ^ 2 := hΘm.enorm.pow_const 2
        have hm3 : Measurable fun p : Ω × ℝ => ∫⁻ ω, ‖Θe (ω, p.2)‖ₑ ^ 2 ∂P :=
          hm2.lintegral_prod_left'.comp measurable_snd
        rw [lintegral_add_left ((hφ0m.enorm.pow_const 2).const_mul _),
          lintegral_const_mul _ (hφ0m.enorm.pow_const 2),
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num)
            (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)),
          lintegral_add_left hm2, lintegral_meanSq_slice hΘm]
        have h1 := hΘfin.ne
        have h2 := hφfin.ne
        unfold meanSq at h1 h2 ⊢
        finiteness

end Product

section Solution

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {ξ₀ ξ₀' : Ω → Vec n} {X X' : ℝ → Ω → Vec n} {Y Y' : ℝ → Ω → Vec m}
  {Z Z' : ℝ → Ω → Mat m d}

/-- The time integral of a process square integrable for `P ⊗ dt` on `[0, t]` is square
integrable. -/
lemma memLp_setIntegral_of_memLp_prod {k : ℕ} {f : ℝ → Ω → Vec k} {t : ℝ} (ht : 0 ≤ t)
    (hf : MemLp (fun p : Ω × ℝ => f p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) t)))) :
    MemLp (fun ω => ∫ s in Set.Icc (0 : ℝ) t, f s ω) 2 P := by
  have hFm := hf.1.stronglyMeasurable_mk
  have hFeq := hf.1.ae_eq_mk
  have h1 := LevyStochCalc.Ito.FiniteHorizon.memLp_setIntegral
    (f := fun s ω => hf.1.mk _ (ω, s)) hFm (hf.ae_eq hFeq) ht
  refine h1.ae_eq ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hFeq.symm] with ω hω
  exact integral_congr_ae hω

namespace PaperSolutionAE

/-- **The forward equation of a solution in `PaperSolutionAE`.** The diffusion along the
solution has an `ℳ²` version `D`, and there are Itô integrals `J_t = ∫_0^t D dW` on `[0, T]` with
`X_t = ξ₀ + ∫_0^t b(s, Θ_s, ℙ_{Θ_s}) ds + J_t` almost surely for every `t ∈ [0, T]`. -/
theorem exists_forward (h : PaperSolutionAE S ξ₀ gen X Y Z) :
    ∃ D : ℝ → Ω → Mat n d, InM2 P S.filtration T D ∧ AeEqOn P T D (alongSol P gen.σ X Y Z) ∧
      ∃ J : ℝ → Ω → Vec n,
        (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W D t (J t)) ∧
        ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ₀ ω
          + (∫ s in Set.Icc 0 t, alongSol P gen.b X Y Z s ω) + J t ω := by
  obtain ⟨D, hD, hDσ⟩ := h.σ_mem
  have hfw := h.forward_of_aeEqOn (D := D) hDσ
  choose! J hJ hXJ using hfw
  exact ⟨D, hD, hDσ, J, hJ, hXJ⟩

/-- **The backward equation of a solution in `PaperSolutionAE`, written forward in time.** There
are Itô integrals `J_t = ∫_0^t Z dW` on `[0, T]` with
`Y_t = Y_0 - ∫_0^t f(s, Θ_s, ℙ_{Θ_s}) ds + J_t` almost surely for every `t ∈ [0, T]`, and
`Y_T = g(X_T, ℙ_{X_T})` almost surely. -/
theorem exists_backward (hT : 0 < T) (h : PaperSolutionAE S ξ₀ gen X Y Z) :
    ∃ J : ℝ → Ω → Vec m,
      (∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z t (J t)) ∧
      (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => Y 0 ω
        - (∫ s in Set.Icc 0 t, alongSol P gen.f X Y Z s ω) + J t ω) ∧
      Y T =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T)) := by
  choose! JT Jt hJT hJt hY using h.backward
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  refine ⟨Jt, hJt, fun t ht => ?_, ?_⟩
  · have e1 := S.isMatItoIntegralAt_unique hT h.Z_mem hTI (hJT t ht) (hJT 0 h0)
    have e2 := S.ae_eq_zero_of_isMatItoIntegralAt_zero hT h.Z_mem (hJt 0 h0)
    filter_upwards [hY t ht, hY 0 h0, e1, e2, h.f_integrable] with ω h1 h2 h3 h4 h5
    have hdisj : Disjoint (Set.Icc (0 : ℝ) t) (Set.Ioc t T) :=
      Set.disjoint_left.2 fun x hx1 hx2 => absurd hx1.2 (not_le.2 hx2.1)
    have hsplit : (∫ s in Set.Icc 0 T, gen.f ω s (tripleProcess X Y Z s ω)
          (law P (tripleProcess X Y Z s)))
        = (∫ s in Set.Icc 0 t, gen.f ω s (tripleProcess X Y Z s ω)
            (law P (tripleProcess X Y Z s)))
          + ∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω)
            (law P (tripleProcess X Y Z s)) := by
      rw [integral_Icc_eq_integral_Ioc (x := t), ← setIntegral_union hdisj measurableSet_Ioc
        (h5.mono_set (Set.Icc_subset_Icc le_rfl ht.2))
        (h5.mono_set fun x hx => ⟨ht.1.trans hx.1.le, hx.2⟩), Set.Icc_union_Ioc_eq_Icc ht.1 ht.2]
    simp only [alongSol]
    rw [h1, h2, h3, h4, hsplit]
    simp only [Pi.zero_apply]
    abel
  · filter_upwards [hY T hTI, S.isMatItoIntegralAt_unique hT h.Z_mem hTI (hJT T hTI)
      (hJt T hTI)] with ω h1 h2
    rw [h1, h2, Set.Icc_self, integral_singleton]
    simp [Measure.real]

end PaperSolutionAE

/-- **The difference of the forward components of two solutions is an Itô process.** For two
solutions of (1.1) in `PaperSolutionAE` with initial values `ξ₀, ξ₀' ∈ L²(𝓕_0)`, the
representations of `exists_forward`, and a difference of the drifts along the solutions that is
square integrable for `P ⊗ dt` on `[0, T]` and adapted at almost every time, `X - X'` is a
square-integrable Itô process on `[0, T]` with initial value `ξ₀ - ξ₀'`, drift
`b(·, Θ, ℙ_Θ) - b(·, Θ', ℙ_{Θ'})` and martingale part `J - J'`. -/
theorem isL2ItoProcessOn_sub_forward (hT : 0 < T)
    (h : PaperSolutionAE S ξ₀ gen X Y Z) (h' : PaperSolutionAE S ξ₀' gen X' Y' Z')
    (hξ : MemL2At P (S.filtration 0) ξ₀) (hξ' : MemL2At P (S.filtration 0) ξ₀')
    {D D' : ℝ → Ω → Mat n d} (hD : InM2 P S.filtration T D) (hD' : InM2 P S.filtration T D')
    {J J' : ℝ → Ω → Vec n}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W D t (J t))
    (hJ' : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W D' t (J' t))
    (hXJ : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ₀ ω
      + (∫ s in Set.Icc 0 t, alongSol P gen.b X Y Z s ω) + J t ω)
    (hXJ' : ∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] fun ω => ξ₀' ω
      + (∫ s in Set.Icc 0 t, alongSol P gen.b X' Y' Z' s ω) + J' t ω)
    (hb : MemLp (fun p : Ω × ℝ => alongSol P gen.b X Y Z p.2 p.1
      - alongSol P gen.b X' Y' Z' p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hba : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), AEStronglyMeasurable[S.filtration s]
      (fun ω => alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω) P) :
    LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn S.filtration P T
      (fun t ω => X t ω - X' t ω) (fun ω => ξ₀ ω - ξ₀' ω)
      (fun s ω => alongSol P gen.b X Y Z s ω - alongSol P gen.b X' Y' Z' s ω)
      (fun t ω => J t ω - J' t ω) where
  initial_aestronglyMeasurable := (hξ.1.sub hξ'.1).aestronglyMeasurable
  initial_memLp := hξ.2.sub hξ'.2
  drift_memLp := hb
  drift_adapted := hba
  martingale := S.hasOrthogonalIncrementsOn_sub hT hD hD' hJ hJ'
  decomposition t ht0 htT := by
    filter_upwards [hXJ t ⟨ht0, htT⟩, hXJ' t ⟨ht0, htT⟩, h.b_integrable, h'.b_integrable]
      with ω h1 h2 h3 h4
    simp only [alongSol] at h1 h2 ⊢
    rw [h1, h2, integral_sub (h3.mono_set (Set.Icc_subset_Icc le_rfl htT))
      (h4.mono_set (Set.Icc_subset_Icc le_rfl htT))]
    abel

/-- **The difference of the backward components of two solutions is an Itô process.** For two
solutions of (1.1) in `PaperSolutionAE`, the representations of `exists_backward`, a square
integrable `Y_0 - Y'_0`, and a difference of the drivers along the solutions that is square
integrable for `P ⊗ dt` on `[0, T]` and adapted at almost every time, `Y - Y'` is a
square-integrable Itô process on `[0, T]` with initial value `Y_0 - Y'_0`, drift
`-(f(·, Θ, ℙ_Θ) - f(·, Θ', ℙ_{Θ'}))` and martingale part `J - J'`. -/
theorem isL2ItoProcessOn_sub_backward (hT : 0 < T)
    (h : PaperSolutionAE S ξ₀ gen X Y Z) (h' : PaperSolutionAE S ξ₀' gen X' Y' Z')
    {J J' : ℝ → Ω → Vec m}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z t (J t))
    (hJ' : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z' t (J' t))
    (hYJ : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => Y 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen.f X Y Z s ω) + J t ω)
    (hYJ' : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] fun ω => Y' 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen.f X' Y' Z' s ω) + J' t ω)
    (hY0 : MemLp (fun ω => Y 0 ω - Y' 0 ω) 2 P)
    (hf : MemLp (fun p : Ω × ℝ => alongSol P gen.f X Y Z p.2 p.1
      - alongSol P gen.f X' Y' Z' p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hfa : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), AEStronglyMeasurable[S.filtration s]
      (fun ω => alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω) P) :
    LevyStochCalc.Ito.FiniteHorizon.IsL2ItoProcessOn S.filtration P T
      (fun t ω => Y t ω - Y' t ω) (fun ω => Y 0 ω - Y' 0 ω)
      (fun s ω => -(alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω))
      (fun t ω => J t ω - J' t ω) where
  initial_aestronglyMeasurable :=
    ((h.Y_mem.adapted 0 ⟨le_rfl, hT.le⟩).sub
      (h'.Y_mem.adapted 0 ⟨le_rfl, hT.le⟩)).aestronglyMeasurable
  initial_memLp := hY0
  drift_memLp := hf.neg
  drift_adapted := hfa.mono fun _ hs => hs.neg
  martingale := S.hasOrthogonalIncrementsOn_sub hT h.Z_mem h'.Z_mem hJ hJ'
  decomposition t ht0 htT := by
    filter_upwards [hYJ t ⟨ht0, htT⟩, hYJ' t ⟨ht0, htT⟩, h.f_integrable, h'.f_integrable]
      with ω h1 h2 h3 h4
    simp only [alongSol] at h1 h2 ⊢
    rw [h1, h2, integral_neg, integral_sub (h3.mono_set (Set.Icc_subset_Icc le_rfl htT))
      (h4.mono_set (Set.Icc_subset_Icc le_rfl htT))]
    abel

/-- The initial value of the difference of the backward components is square integrable when the
difference of the terminal values and the difference of the drivers are. -/
theorem memLp_sub_initial_backward (hT : 0 < T)
    (h : PaperSolutionAE S ξ₀ gen X Y Z) (h' : PaperSolutionAE S ξ₀' gen X' Y' Z')
    {J J' : ℝ → Ω → Vec m}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z t (J t))
    (hJ' : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W Z' t (J' t))
    (hYJ : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => Y 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen.f X Y Z s ω) + J t ω)
    (hYJ' : ∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] fun ω => Y' 0 ω
      - (∫ s in Set.Icc 0 t, alongSol P gen.f X' Y' Z' s ω) + J' t ω)
    (hYT : Y T =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T)))
    (hYT' : Y' T =ᵐ[P] fun ω => gen.g ω (X' T ω) (law P (X' T)))
    (hg : MemLp (fun ω => gen.g ω (X T ω) (law P (X T)) - gen.g ω (X' T ω) (law P (X' T))) 2 P)
    (hf : MemLp (fun p : Ω × ℝ => alongSol P gen.f X Y Z p.2 p.1
      - alongSol P gen.f X' Y' Z' p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T)))) :
    MemLp (fun ω => Y 0 ω - Y' 0 ω) 2 P := by
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hF := memLp_setIntegral_of_memLp_prod (k := m)
    (f := fun s ω => alongSol P gen.f X Y Z s ω - alongSol P gen.f X' Y' Z' s ω) hT.le hf
  have hJT := S.memLp_of_isMatItoIntegralAt hT h.Z_mem hTI (hJ T hTI)
  have hJT' := S.memLp_of_isMatItoIntegralAt hT h'.Z_mem hTI (hJ' T hTI)
  refine ((hg.add hF).sub (hJT.sub hJT')).ae_eq ?_
  filter_upwards [hYJ T hTI, hYJ' T hTI, hYT, hYT', h.f_integrable, h'.f_integrable]
    with ω h1 h2 h3 h4 h5 h6
  simp only [alongSol, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
  rw [integral_sub h5 h6]
  rw [h3] at h1
  rw [h4] at h2
  rw [h1, h2]
  abel

end Solution

section Moments

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {ξ₀ : Ω → Vec n} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- A coefficient that is measurable for `𝓕_s ⊗ 𝓑` in `(ω, θ)` at time `s` and the law of
`Θ_s`, evaluated along `𝓕_s`-measurable `X_s, Y_s, Z_s`, is `𝓕_s`-measurable. -/
lemma stronglyMeasurable_alongSol {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} (𝓕 : Filtration ℝ m0) {s : ℝ}
    (hφ : Measurable[(𝓕 s).prod inferInstance]
      fun p : Ω × Triple n m d => φ p.1 s p.2 (law P (tripleProcess X Y Z s)))
    (hX : StronglyMeasurable[𝓕 s] (X s)) (hY : StronglyMeasurable[𝓕 s] (Y s))
    (hZ : StronglyMeasurable[𝓕 s] (Z s)) :
    StronglyMeasurable[𝓕 s] (alongSol P φ X Y Z s) := by
  have hΘ : Measurable[𝓕 s] (tripleProcess X Y Z s) :=
    Triple.continuous_mk.measurable.comp (hX.measurable.prodMk (hY.measurable.prodMk hZ.measurable))
  have h2 : Measurable[𝓕 s] fun ω => φ ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s)) := hφ.comp ((@measurable_id Ω (𝓕 s)).prodMk hΘ)
  exact h2.stronglyMeasurable

/-- The difference of a Lipschitz terminal function along two square-integrable random vectors
is square integrable. -/
lemma memLp_g_sub {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω))
    (hgm : ∀ ν ∈ P2 (Vec n), Measurable fun p : Ω × Vec n => gen.g p.1 p.2 ν)
    {U U' : Ω → Vec n} (hU : MemLp U 2 P) (hU' : MemLp U' 2 P) :
    MemLp (fun ω => gen.g ω (U ω) (law P U) - gen.g ω (U' ω) (law P U')) 2 P := by
  set w := (wasserstein2 (law P U) (law P U')).toReal with hw
  have hm1 : AEStronglyMeasurable (fun ω => gen.g ω (U ω) (law P U)) P :=
    ((hgm _ (law_mem_P2 hU)).comp_aemeasurable
      (aemeasurable_id.prodMk hU.1.aemeasurable)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω => gen.g ω (U' ω) (law P U')) P :=
    ((hgm _ (law_mem_P2 hU')).comp_aemeasurable
      (aemeasurable_id.prodMk hU'.1.aemeasurable)).aestronglyMeasurable
  refine ((((hU.sub hU').norm).add (memLp_const w)).const_mul L).of_le (hm1.sub hm2) ?_
  filter_upwards [hlip] with ω hω
  have h1 := hω (U ω) (U' ω) _ (law_mem_P2 hU) _ (law_mem_P2 hU')
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  refine h1.trans (le_of_eq ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  rfl

open MVFBSDE.PathReg in
/-- **The forward component of a solution is square integrable at every time** when the drift
along the solution is square integrable for `P ⊗ dt` on `[0, T]` (in `[0, ∞]`). -/
theorem PaperSolutionAE.memLp_X (hT : 0 < T) (h : PaperSolutionAE S ξ₀ gen X Y Z)
    (hξ : MemLp ξ₀ 2 P)
    (hb : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖alongSol P gen.b X Y Z s ω‖ₑ ^ 2 ∂volume ∂P < ∞)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : MemLp (X t) 2 P := by
  obtain ⟨D, hD, -, J, hJ, hXJ⟩ := h.exists_forward
  set Dt : Ω → Vec n := fun ω => ∫ s in Set.Icc 0 t, alongSol P gen.b X Y Z s ω with hDdef
  have hI2 := S.memLp_of_isMatItoIntegralAt hT hD ht (hJ t ht)
  have hDae : Dt =ᵐ[P] fun ω => X t ω - ξ₀ ω - J t ω := by
    filter_upwards [hXJ t ht] with ω hω
    rw [hω]
    simp only [hDdef]
    abel
  have hDm : AEStronglyMeasurable Dt P :=
    ((((h.X_mem.adapted t ht).mono (S.filtration.le t)).aestronglyMeasurable.sub hξ.1).sub
      hI2.1).congr hDae.symm
  have hDsq : meanSq P Dt < ∞ := by
    refine (meanSq_setIntegral_le (a := 0) (b := t) h.b_integrable le_rfl ht.2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc le_rfl ht.2)) hb
  refine ((hξ.add (memLp_of_meanSq_lt_top hDm hDsq)).add hI2).ae_eq ?_
  filter_upwards [hXJ t ht] with ω hω
  rw [hω]
  rfl

end Moments

end MVFBSDE
