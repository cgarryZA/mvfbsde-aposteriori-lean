/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.CuckerSmale
import MVFBSDEContinuous.TimeError.ItoIso
import MVFBSDEContinuous.TimeError.Estimator

/-!
# The first adjoint of (5.8) vanishes for `β = 0`

For `β = 0` the kernel (5.9) is `κ(x, v, x', v') = v' - v`, which does not depend on the
positions, so the first half of the driver of (5.8) and of its terminal function vanish. The
first half `Y¹` of the backward component of a solution is then minus the increment of an Itô
integral, so `Y¹ = 0`, and the Itô isometry gives `Z¹ = 0`.

* `BrownianSetting.martingale_itoIntegral_apply`: each coordinate of `t ↦ ∫_0^t H dW` is a
  martingale for the filtration of the setting.
* `BrownianSetting.lintegral_sq_itoIntegral_apply`: the Itô isometry for one coordinate.
* `csGenerator_f_castAdd`: the first half of the driver of (5.8) vanishes for `β = 0`.
* `cs_Y1_eq_zero`, `cs_Z1_eq_zero`: `Y¹ = 0` and `Z¹ = 0` for every solution.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A finite sum of martingales is a martingale. -/
lemma martingale_finset_sum' {ι : Type*} (𝓕 : Filtration ℝ m0) (s : Finset ι)
    (f : ι → ℝ → Ω → ℝ) (h : ∀ j, Martingale (f j) 𝓕 P) :
    Martingale (fun t ω => ∑ j ∈ s, f j t ω) 𝓕 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact martingale_zero ℝ 𝓕 P
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a).add ih

namespace BrownianSetting

variable {d : ℕ} (S : BrownianSetting P d) {T : ℝ} {k : ℕ} {H : ℝ → Ω → Mat k d}

/-- Each coordinate of `t ↦ ∫_0^t H_s dW_s` is a martingale for the filtration of the
setting. -/
theorem martingale_itoIntegral_apply (hH : IsItoIntegrand P S.filtration T H) (a : Fin k) :
    Martingale (fun t ω => S.itoIntegral hH t ω a) S.filtration P := by
  have hrc : S.filtration.rightCont = S.filtration := by
    haveI := S.isRightContinuous_filtration
    exact Filtration.IsRightContinuous.eq
  have h : ∀ l : Fin d, Martingale (stochasticIntegralBrownian (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l))
      S.filtration P := fun l => by
    have := martingale_rightCont_stochasticIntegralBrownian (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l)
    rwa [hrc] at this
  exact martingale_finset_sum' S.filtration Finset.univ _ h

/-- The Itô isometry for one coordinate: `𝔼|(∫_0^t H dW)_a|² = ∑_l 𝔼 ∫_0^t |H^{al}_s|² ds`
(with `H` extended by zero after `T`), for `t > 0`. -/
theorem lintegral_sq_itoIntegral_apply (hH : IsItoIntegrand P S.filtration T H) (a : Fin k)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, (‖S.itoIntegral hH t ω a‖₊ : ℝ≥0∞) ^ 2 ∂P
      = ∑ l : Fin d, ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t,
          (‖extendByZero T H s ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
  let I : Fin d → Ω → ℝ := fun l => stochasticIntegralBrownian (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t
  have he : ∀ ω, S.itoIntegral hH t ω a = ∑ l, I l ω := fun ω => rfl
  simp_rw [he]
  rw [ItoStep.lintegral_sq_sum_of_orthogonal I
    (fun l => stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ t)
    (fun l l' hll' => Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero
      S.motion hll' S.isBrownianFiltration _ _ _ _ _ _ ht.le)]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact itoIsometry (S.motion.W l) S.filtration (S.isBrownianFiltration l) _ t ht _ _ _

end BrownianSetting

/-- For `β = 0` the kernel (5.9) is `v' - v`. -/
lemma csKernel_zero {n : ℕ} (x v x' v' : Vec n) : csKernel 0 x v x' v' = v' - v := by
  simp [csKernel]

/-- For `β = 0` the first half of the driver of (5.8) vanishes. -/
lemma csGenerator_f_castAdd {n : ℕ} (γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) (ω : Ω) (s : ℝ)
    (θ : Triple (n + n) (n + n) n) (μ : Measure (Triple (n + n) (n + n) n)) (i : Fin n) :
    (csGenerator Ω n 0 γ σ).f ω s θ μ (Fin.castAdd n i) = 0 := by
  simp [csGenerator, csKernel_zero, pairVec, gradient_fun_const]

/-- For `β = 0` the first half of the terminal function of (5.8) vanishes. -/
lemma csGenerator_g_castAdd {n : ℕ} (γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) (ω : Ω)
    (x : Vec (n + n)) (ν : Measure (Vec (n + n))) (i : Fin n) :
    (csGenerator Ω n 0 γ σ).g ω x ν (Fin.castAdd n i) = 0 := by
  simp [csGenerator, pairVec]

/-- A coordinate of a set integral of a function whose coordinate vanishes is zero. -/
lemma setIntegral_apply_eq_zero {ι : Type*} [Fintype ι] {F : ℝ → EuclideanSpace ℝ ι}
    {A : Set ℝ} {k : ι} (h : ∀ s, F s k = 0) : (∫ s in A, F s) k = 0 := by
  by_cases hF : Integrable F (volume.restrict A)
  · have := (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm hF
    have e : (∫ s in A, F s) k = ∫ s in A, F s k := this.symm
    rw [e]
    simp [h]
  · rw [integral_undef hF]
    rfl

variable {n : ℕ} {T γ : ℝ} {σ : Matrix (Fin n) (Fin n) ℝ} {S : BrownianSetting P n}
  {x0 v0 : Ω → Vec n} {X Y : ℝ → Ω → Vec (n + n)} {Z : ℝ → Ω → Mat (n + n) n}

/-- For `β = 0`, the first half of `Y_t` is minus the increment of the Itô integral of `Z` on
`[t, T]`. -/
lemma cs_Y1_eq_neg_increment
    (hsol : SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (i : Fin n) :
    (fun ω => Y t ω (Fin.castAdd n i)) =ᵐ[P] fun ω =>
      -(S.itoIntegral hsol.Z_mem T ω (Fin.castAdd n i)
        - S.itoIntegral hsol.Z_mem t ω (Fin.castAdd n i)) := by
  filter_upwards [hsol.backward t ht] with ω hω
  rw [hω, PiLp.sub_apply, PiLp.add_apply, csGenerator_g_castAdd,
    setIntegral_apply_eq_zero (fun s => csGenerator_f_castAdd γ σ ω s _ _ i), PiLp.sub_apply]
  ring

/-- For `β = 0`, every solution of (5.8) has `Y¹_t = 0` almost surely, for `t ∈ [0, T]`. -/
theorem cs_Y1_eq_zero
    (hsol : SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (i : Fin n) :
    (fun ω => Y t ω (Fin.castAdd n i)) =ᵐ[P] 0 := by
  set M := fun u ω => S.itoIntegral hsol.Z_mem u ω (Fin.castAdd n i)
  have hM := S.martingale_itoIntegral_apply hsol.Z_mem (Fin.castAdd n i)
  have hY := cs_Y1_eq_neg_increment hsol ht i
  have hint : Integrable (fun ω => -(M T ω - M t ω)) P :=
    ((hM.integrable T).sub (hM.integrable t)).neg
  have hsm : StronglyMeasurable[S.filtration t] fun ω => Y t ω (Fin.castAdd n i) :=
    (EuclideanSpace.proj (Fin.castAdd n i) : Vec (n + n) →L[ℝ] ℝ).continuous
      |>.comp_stronglyMeasurable (hsol.Y_mem.adapted t ht)
  have h1 : P[fun ω => Y t ω (Fin.castAdd n i) | S.filtration t]
      = fun ω => Y t ω (Fin.castAdd n i) :=
    condExp_of_stronglyMeasurable (S.filtration.le t) hsm (hint.congr hY.symm)
  have h2 : P[fun ω => -(M T ω - M t ω) | S.filtration t] =ᵐ[P] 0 := by
    have hneg := condExp_neg (μ := P) (fun ω => M T ω - M t ω) (S.filtration t)
    have hsub := condExp_sub (m := S.filtration t) (hM.integrable T) (hM.integrable t)
    have hT' := hM.condExp_ae_eq ht.2
    have ht' : P[M t | S.filtration t] = M t :=
      condExp_of_stronglyMeasurable (S.filtration.le t) (hM.1 t) (hM.integrable t)
    filter_upwards [hneg, hsub, hT'] with ω e1 e2 e3
    change P[-(fun ω => M T ω - M t ω) | S.filtration t] ω = (0 : Ω → ℝ) ω
    rw [e1, Pi.neg_apply]
    change -(P[M T - M t | S.filtration t] ω) = 0
    rw [e2, Pi.sub_apply, e3, ht', sub_self, neg_zero]
  have h3 := condExp_congr_ae (m := S.filtration t) hY
  rw [h1] at h3
  exact h3.trans h2

/-- For `β = 0`, every solution of (5.8) has `Z¹ = 0`, `dt ⊗ dP`-almost everywhere on
`[0, T] × Ω`. -/
theorem cs_Z1_eq_zero (hT : 0 < T)
    (hsol : SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z) (i k : Fin n) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))), Z p.2 p.1 (Fin.castAdd n i, k) = 0 := by
  set M := fun u ω => S.itoIntegral hsol.Z_mem u ω (Fin.castAdd n i)
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  -- `M_T = 0` almost surely
  have hMT : M T =ᵐ[P] 0 := by
    have hY := cs_Y1_eq_neg_increment hsol h0T i
    have hY0 := cs_Y1_eq_zero hsol h0T i
    have hM0 := ItoStep.itoIntegral_zero_ae S hsol.Z_mem
    filter_upwards [hY, hY0, hM0] with ω e1 e2 e3
    have e3' : S.itoIntegral hsol.Z_mem 0 ω (Fin.castAdd n i) = 0 := by
      rw [e3]; rfl
    simp only [Pi.zero_apply] at e2 ⊢
    rw [e2, e3'] at e1
    change S.itoIntegral hsol.Z_mem T ω (Fin.castAdd n i) = 0
    linarith
  -- the isometry
  have hiso := S.lintegral_sq_itoIntegral_apply hsol.Z_mem (Fin.castAdd n i) hT
  have hzero : ∫⁻ ω, (‖S.itoIntegral hsol.Z_mem T ω (Fin.castAdd n i)‖₊ : ℝ≥0∞) ^ 2 ∂P = 0 := by
    rw [lintegral_congr_ae (g := 0)]
    · simp
    · filter_upwards [hMT] with ω e
      change (‖M T ω‖₊ : ℝ≥0∞) ^ 2 = 0
      rw [e]; simp
  rw [hzero] at hiso
  have hk := (Finset.sum_eq_zero_iff.1 hiso.symm) k (Finset.mem_univ _)
  -- from the iterated integral to the product measure
  set F : Ω × ℝ → ℝ≥0∞ := fun p => (‖extendByZero T Z p.2 p.1 (Fin.castAdd n i, k)‖₊ : ℝ≥0∞) ^ 2
  have hFm : Measurable F :=
    ((EuclideanSpace.proj (Fin.castAdd n i, k) : Mat (n + n) n →L[ℝ] ℝ).continuous.measurable.comp
      hsol.Z_mem.measurable).nnnorm.coe_nnreal_ennreal.pow_const 2
  have hprod : ∫⁻ p, F p ∂(P.prod (volume.restrict (Set.Icc 0 T))) = 0 := by
    rw [lintegral_prod _ hFm.aemeasurable]
    exact hk
  have hF0 := (lintegral_eq_zero_iff hFm).1 hprod
  have hmem : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))), p.2 ∈ Set.Icc 0 T := by
    rw [ae_iff]
    have : {p : Ω × ℝ | ¬ p.2 ∈ Set.Icc 0 T} = Set.univ ×ˢ (Set.Icc 0 T)ᶜ := by
      ext p; simp
    rw [this, Measure.prod_prod]
    simp
  filter_upwards [hF0, hmem] with p e hp
  simp only [F, Pi.zero_apply, extendByZero, Set.indicator_of_mem hp, pow_eq_zero_iff,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_eq_zero, nnnorm_eq_zero] at e
  exact e

end MVFBSDE
