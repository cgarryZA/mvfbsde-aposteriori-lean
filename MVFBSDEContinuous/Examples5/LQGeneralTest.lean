/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.CuckerSmaleY1

/-!
# Solutions of the MV-FBSDE (1.1) tested against events

For a solution `(X, Y, Z)` of (1.1), an event `A ∈ 𝓕_t` and a coordinate `a`, the functions
`u ↦ 𝔼[1_A X_u^a]` and `u ↦ 𝔼[1_A Y_u^a]` on `[t, T]` satisfy the integral equations of (1.1)
with the stochastic integrals removed, since the Itô integrals are martingales and `A ∈ 𝓕_u`
for `u ≥ t`. This turns statements about linear examples into linear ordinary differential
equations.

* `driftAt P gen X Y Z s ω`, `driverAt P gen X Y Z s ω`: the coefficients `b`, `f` along the
  solution.
* `InM2.integrable_apply`: a coordinate of a process of `ℳ²(0, T)` is integrable on
  `Ω × [0, T]`.
* `SolvesMVFBSDE.setIntegral_forward`, `SolvesMVFBSDE.setIntegral_backward`: the tested
  forward and backward equations.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ}

/-- The drift `b(s, Θ_s, ℙ_{Θ_s})` along a triple of processes. -/
def driftAt (P : Measure Ω) (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) (s : ℝ) (ω : Ω) : Vec n :=
  gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))

/-- The driver `f(s, Θ_s, ℙ_{Θ_s})` along a triple of processes. -/
def driverAt (P : Measure Ω) (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) (s : ℝ) (ω : Ω) : Vec m :=
  gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))

omit [IsProbabilityMeasure P] in
lemma ae_snd_mem_Icc (T : ℝ) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))), p.2 ∈ Icc 0 T := by
  rw [ae_iff]
  have : {p : Ω × ℝ | ¬ p.2 ∈ Icc 0 T} = univ ×ˢ (Icc 0 T)ᶜ := by ext p; simp
  rw [this, Measure.prod_prod]
  simp

/-- A function integrable on `Ω × [0, T]` is integrable on `A × B` for `B ⊆ [0, T]`. -/
lemma integrable_prod_restrict {T : ℝ} {F : Ω × ℝ → ℝ}
    (hF : Integrable F (P.prod (volume.restrict (Icc (0 : ℝ) T)))) {A : Set Ω} {B : Set ℝ}
    (hB : B ⊆ Icc 0 T) : Integrable F ((P.restrict A).prod (volume.restrict B)) := by
  refine hF.mono_measure ?_
  rw [Measure.prod_restrict, ← Measure.restrict_univ (μ := P), Measure.prod_restrict,
    Measure.restrict_univ]
  exact Measure.restrict_mono (prod_mono (subset_univ _) hB) le_rfl

/-- A coordinate of a process of `ℳ²(0, T)` is integrable on `Ω × [0, T]`. -/
lemma InM2.integrable_apply {𝓕 : Filtration ℝ m0} {T : ℝ} {k : ℕ} {U : ℝ → Ω → Vec k}
    (hU : InM2 P 𝓕 T U) (a : Fin k) :
    Integrable (fun p : Ω × ℝ => U p.2 p.1 a) (P.prod (volume.restrict (Icc 0 T))) := by
  set μ := P.prod (volume.restrict (Icc (0 : ℝ) T))
  set F : Ω × ℝ → ℝ := fun p => extendByZero T U p.2 p.1 a
  have hFm : Measurable F :=
    (EuclideanSpace.proj a : Vec k →L[ℝ] ℝ).continuous.measurable.comp hU.measurable
  have hFeq : F =ᵐ[μ] fun p => U p.2 p.1 a := by
    filter_upwards [ae_snd_mem_Icc T] with p hp
    simp [F, extendByZero, Set.indicator_of_mem hp]
  refine Integrable.congr ?_ hFeq
  have hlt : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ < ∞ := by
    rw [lintegral_prod _ (hFm.enorm.pow_const 2).aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hU.sq_integrable
    refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
    simp only [F, extendByZero, Set.indicator_of_mem hv]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (U v ω) a)
  have hmem : MemLp F 2 μ := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  exact hmem.integrable one_le_two

variable {S : BrownianSetting P d} {T : ℝ} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
  {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- Fubini on `A × (t, u]`. -/
lemma setIntegral_intervalIntegral_swap {F : ℝ → Ω → ℝ}
    (hF : Integrable (fun p : Ω × ℝ => F p.2 p.1) (P.prod (volume.restrict (Icc (0 : ℝ) T))))
    {A : Set Ω} {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ T) :
    ∫ ω in A, (∫ v in t..u, F v ω) ∂P = ∫ v in t..u, ∫ ω in A, F v ω ∂P := by
  simp only [intervalIntegral.integral_of_le htu]
  exact integral_integral_swap (f := fun ω v => F v ω)
    (integrable_prod_restrict hF (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht hu)))

/-- The forward equation of (1.1) tested against events: a coordinate of `X_u` is integrable for
`u ∈ [0, T]`, and for `0 ≤ t ≤ u ≤ T` and `A ∈ 𝓕_t`,
`𝔼[1_A X_u^a] = 𝔼[1_A X_t^a] + ∫_t^u 𝔼[1_A b^a_v] dv`. -/
theorem SolvesMVFBSDE.setIntegral_forward (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) (a : Fin n)
    (hξ : Integrable (fun ω => ξ₀ ω a) P)
    (hb : Integrable (fun p : Ω × ℝ => driftAt P gen X Y Z p.2 p.1 a)
      (P.prod (volume.restrict (Icc 0 T)))) :
    (∀ u ∈ Icc 0 T, Integrable (fun ω => X u ω a) P) ∧
      ∀ t u, 0 ≤ t → t ≤ u → u ≤ T → ∀ A, MeasurableSet[S.filtration t] A →
        ∫ ω in A, X u ω a ∂P
          = ∫ ω in A, X t ω a ∂P + ∫ v in t..u, ∫ ω in A, driftAt P gen X Y Z v ω a ∂P := by
  set M : ℝ → Ω → ℝ := fun u ω => S.itoIntegral hsol.σ_mem u ω a
  have hM : Martingale M S.filtration P := S.martingale_itoIntegral_apply hsol.σ_mem a
  set B : ℝ → Ω → ℝ := fun u ω => ∫ v in Icc 0 u, driftAt P gen X Y Z v ω a
  have hkey : ∀ u ∈ Icc 0 T, (fun ω => X u ω a) =ᵐ[P] fun ω => ξ₀ ω a + B u ω + M u ω := by
    intro u hu
    filter_upwards [hsol.forward u hu, hsol.b_integrable] with ω h1 h2
    rw [h1]
    simp only [PiLp.add_apply, B, M]
    congr 2
    exact ((EuclideanSpace.proj a : Vec n →L[ℝ] ℝ).integral_comp_comm
      (h2.mono_set (Icc_subset_Icc le_rfl hu.2))).symm
  have hBi : ∀ u ∈ Icc 0 T, Integrable (B u) P := fun u hu => by
    have := (integrable_prod_restrict (A := univ) hb
      (Icc_subset_Icc le_rfl hu.2)).integral_prod_left
    rwa [Measure.restrict_univ] at this
  have hXi : ∀ u ∈ Icc 0 T, Integrable (fun ω => X u ω a) P := fun u hu =>
    (((hξ.add (hBi u hu)).add (hM.integrable u))).congr (hkey u hu).symm
  refine ⟨hXi, fun t u ht htu hu A hA => ?_⟩
  have hu' : u ∈ Icc 0 T := ⟨ht.trans htu, hu⟩
  have ht' : t ∈ Icc 0 T := ⟨ht, htu.trans hu⟩
  have hAm : MeasurableSet A := S.filtration.le t _ hA
  have hsplit : ∀ r ∈ Icc 0 T, ∫ ω in A, X r ω a ∂P
      = ∫ ω in A, ξ₀ ω a ∂P + ∫ ω in A, B r ω ∂P + ∫ ω in A, M r ω ∂P := fun r hr => by
    rw [integral_congr_ae (ae_restrict_of_ae (hkey r hr)), integral_add, integral_add]
    · exact hξ.integrableOn
    · exact (hBi r hr).integrableOn
    · exact (hξ.add (hBi r hr)).integrableOn
    · exact (hM.integrable r).integrableOn
  have hmart : ∫ ω in A, M t ω ∂P = ∫ ω in A, M u ω ∂P := hM.setIntegral_eq htu hA
  have hB : (fun ω => B u ω) =ᵐ[P.restrict A] fun ω => B t ω
      + ∫ v in t..u, driftAt P gen X Y Z v ω a := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hsol.b_integrable] with ω h2
    have hI : IntervalIntegrable (fun v => driftAt P gen X Y Z v ω a) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.trans (htu.trans hu))).2
        (((EuclideanSpace.proj a : Vec n →L[ℝ] ℝ).integrable_comp h2))
    simp only [B, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_of_le (ht.trans htu)]
    have hT0 : 0 ≤ T := ht.trans (htu.trans hu)
    have h1 : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl (htu.trans hu)
    have h2 : uIcc t u ⊆ uIcc 0 T := by
      rw [uIcc_of_le htu, uIcc_of_le hT0]; exact Icc_subset_Icc ht hu
    rw [intervalIntegral.integral_add_adjacent_intervals (hI.mono_set h1) (hI.mono_set h2)]
  have hBint : ∫ ω in A, B u ω ∂P
      = ∫ ω in A, B t ω ∂P + ∫ v in t..u, ∫ ω in A, driftAt P gen X Y Z v ω a ∂P := by
    rw [integral_congr_ae hB, integral_add (hBi t ht').integrableOn,
      setIntegral_intervalIntegral_swap hb ht htu hu]
    have := (integrable_prod_restrict (A := univ) hb
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht hu))).integral_prod_left
    rw [Measure.restrict_univ] at this
    refine (this.congr (ae_of_all _ fun ω => ?_)).integrableOn
    exact (intervalIntegral.integral_of_le htu).symm
  rw [hsplit u hu', hsplit t ht', hBint, ← hmart]
  ring

/-- The backward equation of (1.1) tested against events: a coordinate of `Y_u` is integrable
for `u ∈ [0, T]`, and for `0 ≤ t ≤ u ≤ T` and `A ∈ 𝓕_t`,
`𝔼[1_A Y_u^a] = 𝔼[1_A g^a(X_T, ℙ_{X_T})] + ∫_u^T 𝔼[1_A f^a_v] dv`. -/
theorem SolvesMVFBSDE.setIntegral_backward (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) (a : Fin m)
    (hg : Integrable (fun ω => gen.g ω (X T ω) (law P (X T)) a) P)
    (hf : Integrable (fun p : Ω × ℝ => driverAt P gen X Y Z p.2 p.1 a)
      (P.prod (volume.restrict (Icc 0 T)))) :
    (∀ u ∈ Icc 0 T, Integrable (fun ω => Y u ω a) P) ∧
      ∀ t u, 0 ≤ t → t ≤ u → u ≤ T → ∀ A, MeasurableSet[S.filtration t] A →
        ∫ ω in A, Y u ω a ∂P = ∫ ω in A, gen.g ω (X T ω) (law P (X T)) a ∂P
          + ∫ v in u..T, ∫ ω in A, driverAt P gen X Y Z v ω a ∂P := by
  set M : ℝ → Ω → ℝ := fun u ω => S.itoIntegral hsol.Z_mem u ω a
  have hM : Martingale M S.filtration P := S.martingale_itoIntegral_apply hsol.Z_mem a
  set F : ℝ → Ω → ℝ := fun u ω => ∫ v in u..T, driverAt P gen X Y Z v ω a
  have hkey : ∀ u ∈ Icc 0 T, (fun ω => Y u ω a) =ᵐ[P]
      fun ω => gen.g ω (X T ω) (law P (X T)) a + F u ω - (M T ω - M u ω) := by
    intro u hu
    filter_upwards [hsol.backward u hu, hsol.f_integrable] with ω h1 h2
    rw [h1]
    simp only [PiLp.add_apply, PiLp.sub_apply, F, M]
    congr 2
    refine (((EuclideanSpace.proj a : Vec m →L[ℝ] ℝ).integral_comp_comm
      (h2.mono_set (Icc_subset_Icc hu.1 le_rfl))).symm).trans ?_
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu.2]
    rfl
  have hFi : ∀ u ∈ Icc 0 T, Integrable (F u) P := fun u hu => by
    have := (integrable_prod_restrict (A := univ) hf
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 le_rfl))).integral_prod_left
    rw [Measure.restrict_univ] at this
    exact this.congr (ae_of_all _ fun ω => (intervalIntegral.integral_of_le hu.2).symm)
  have hYi : ∀ u ∈ Icc 0 T, Integrable (fun ω => Y u ω a) P := fun u hu =>
    ((hg.add (hFi u hu)).sub ((hM.integrable T).sub (hM.integrable u))).congr (hkey u hu).symm
  refine ⟨hYi, fun t u ht htu hu A hA => ?_⟩
  have hu' : u ∈ Icc 0 T := ⟨ht.trans htu, hu⟩
  have hAu : MeasurableSet[S.filtration u] A := S.filtration.mono htu _ hA
  have hmart : ∫ ω in A, M u ω ∂P = ∫ ω in A, M T ω ∂P := hM.setIntegral_eq hu hAu
  rw [integral_congr_ae (ae_restrict_of_ae (hkey u hu')), integral_sub, integral_add,
    integral_sub, ← hmart, sub_self, sub_zero]
  · simp only [F]
    rw [setIntegral_intervalIntegral_swap hf hu'.1 hu le_rfl]
  · exact (hM.integrable T).integrableOn
  · exact (hM.integrable u).integrableOn
  · exact hg.integrableOn
  · exact (hFi u hu').integrableOn
  · exact (hg.add (hFi u hu')).integrableOn
  · exact ((hM.integrable T).sub (hM.integrable u)).integrableOn

end MVFBSDE
