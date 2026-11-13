/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.CuckerSmaleReduction

/-!
# The decoupling field of the reduced system of (5.8)

For every solution `(V, Y, Z)` of the reduced linear MV-FBSDE `csReduced` (arXiv v3,
lines 4006–4013) and every solution `a` of the Riccati problem of (5.11),
`Y_t = a_t (V_t - 𝔼[V_t])` almost surely, for `t ∈ [0, T]`.

Tested against an event `A ∈ 𝓕_t` (`SolvesMVFBSDE.setIntegral_forward`,
`SolvesMVFBSDE.setIntegral_backward`), a coordinate of the system becomes a linear two-point
problem: with `A = Ω`, `𝔼[Y] = 0` and `𝔼[V]` is constant; for general `A`,
`u = 𝔼[1_A V] - ℙ(A) 𝔼[V]` and `y = 𝔼[1_A Y]` solve the problem of `cs_linear_decouple`.

* `csReduced_decouple`: the decoupling field.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {T γ : ℝ} {σ : Matrix (Fin n) (Fin n) ℝ} {S : BrownianSetting P n} {v0 : Ω → Vec n}
  {V Y : ℝ → Ω → Vec n} {Z : ℝ → Ω → Mat n n}

omit [IsProbabilityMeasure P] in
lemma integral_apply_of_integrable {F : Ω → Vec n} (hF : ∀ i, Integrable (fun ω => F ω i) P)
    (i : Fin n) : (∫ ω, F ω ∂P) i = ∫ ω, F ω i ∂P :=
  eval_integral_piLp hF i

variable (hsol : SolvesMVFBSDE S T v0 (csReduced Ω n γ σ) V Y Z)
include hsol

/-- The tested equations of `csReduced`, for the coordinate `i`. -/
theorem csReduced_tested (hv0 : MemL2At P (S.filtration 0) v0) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc 0 T) {A : Set Ω} (hA : MeasurableSet[S.filtration t] A) :
    (∀ u ∈ Icc t T, ∫ ω in A, V u ω i ∂P = ∫ ω in A, V t ω i ∂P
      + ∫ v in t..u, (P.real A * ∫ ω, V v ω i ∂P - ∫ ω in A, V v ω i ∂P
        - (∫ ω in A, Y v ω i ∂P) / (2 * γ))) ∧
    (∀ u ∈ Icc t T, ∫ ω in A, Y u ω i ∂P
      = 2 * (∫ ω in A, V T ω i ∂P - P.real A * ∫ ω, V T ω i ∂P)
        + ∫ v in u..T, (-(∫ ω in A, Y v ω i ∂P) + P.real A * ∫ ω, Y v ω i ∂P
          + 2 * (∫ ω in A, V v ω i ∂P - P.real A * ∫ ω, V v ω i ∂P))) ∧
    IntervalIntegrable (fun v => ∫ ω in A, Y v ω i ∂P) volume t T ∧
    IntervalIntegrable (fun v => ∫ ω in A, V v ω i ∂P) volume t T ∧
    (∀ u ∈ Icc 0 T, ∀ j, Integrable (fun ω => V u ω j) P) ∧
    (∀ u ∈ Icc 0 T, ∀ j, Integrable (fun ω => Y u ω j) P) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hVp := hsol.X_mem.integrable_prod
  have hYp := hsol.Y_mem.integrable_prod
  set proj : Vec n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hmV : Integrable (fun v => (∫ ω, V v ω ∂P) i) (volume.restrict (Icc 0 T)) :=
    proj.integrable_comp hVp.integral_prod_right
  have hmY : Integrable (fun v => (∫ ω, Y v ω ∂P) i) (volume.restrict (Icc 0 T)) :=
    proj.integrable_comp hYp.integral_prod_right
  have hdrift : ∀ v ∈ Icc 0 T, ∀ ω, ∀ j, driftAt P (csReduced Ω n γ σ) V Y Z v ω j
      = (∫ ω', V v ω' ∂P) j - V v ω j - Y v ω j / (2 * γ) := by
    intro v hv ω j
    simp only [driftAt, csReduced]
    rw [integral_x_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hv]
    simp [tripleProcess, div_eq_inv_mul]
  have hdriver : ∀ v ∈ Icc 0 T, ∀ ω, ∀ j, driverAt P (csReduced Ω n γ σ) V Y Z v ω j
      = -Y v ω j + (∫ ω', Y v ω' ∂P) j + 2 * (V v ω j - (∫ ω', V v ω' ∂P) j) := by
    intro v hv ω j
    simp only [driverAt, csReduced]
    rw [integral_x_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hv,
      integral_y_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hv]
    simp [tripleProcess]
  have hb : ∀ j, Integrable (fun p : Ω × ℝ => driftAt P (csReduced Ω n γ σ) V Y Z p.2 p.1 j)
      (P.prod (volume.restrict (Icc 0 T))) := by
    intro j
    have hmVj : Integrable (fun v => (∫ ω, V v ω ∂P) j) (volume.restrict (Icc 0 T)) :=
      (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).integrable_comp hVp.integral_prod_right
    refine (((hmVj.comp_snd P).sub (hsol.X_mem.integrable_apply j)).sub
      ((hsol.Y_mem.integrable_apply j).div_const (2 * γ))).congr ?_
    filter_upwards [ae_snd_mem_Icc T] with p hp
    rw [hdrift p.2 hp p.1 j]; rfl
  have hξ : ∀ j, Integrable (fun ω => v0 ω j) P := fun j =>
    (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).integrable_comp
      (hv0.2.integrable one_le_two)
  have hfw := fun j => hsol.setIntegral_forward j (hξ j) (hb j)
  have hVi : ∀ u ∈ Icc 0 T, ∀ j, Integrable (fun ω => V u ω j) P := fun u hu j =>
    (hfw j).1 u hu
  have hmVeq : ∀ v ∈ Icc 0 T, (∫ ω', V v ω' ∂P) i = ∫ ω', V v ω' i ∂P := fun v hv =>
    integral_apply_of_integrable (hVi v hv) i
  have hf : ∀ j, Integrable (fun p : Ω × ℝ => driverAt P (csReduced Ω n γ σ) V Y Z p.2 p.1 j)
      (P.prod (volume.restrict (Icc 0 T))) := by
    intro j
    have hmVj : Integrable (fun v => (∫ ω, V v ω ∂P) j) (volume.restrict (Icc 0 T)) :=
      (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).integrable_comp hVp.integral_prod_right
    have hmYj : Integrable (fun v => (∫ ω, Y v ω ∂P) j) (volume.restrict (Icc 0 T)) :=
      (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).integrable_comp hYp.integral_prod_right
    refine (((hsol.Y_mem.integrable_apply j).neg.add (hmYj.comp_snd P)).add
      (((hsol.X_mem.integrable_apply j).sub (hmVj.comp_snd P)).const_mul 2)).congr ?_
    filter_upwards [ae_snd_mem_Icc T] with p hp
    rw [hdriver p.2 hp p.1 j]; rfl
  have hg : ∀ j, Integrable (fun ω => (csReduced Ω n γ σ).g ω (V T ω) (law P (V T)) j) P := by
    intro j
    simp only [csReduced, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact ((hVi T ⟨hT, le_rfl⟩ j).sub (integrable_const _)).const_mul 2
  have hbw := fun j => hsol.setIntegral_backward j (hg j) (hf j)
  have hYi : ∀ u ∈ Icc 0 T, ∀ j, Integrable (fun ω => Y u ω j) P := fun u hu j =>
    (hbw j).1 u hu
  have hmYeq : ∀ v ∈ Icc 0 T, (∫ ω', Y v ω' ∂P) i = ∫ ω', Y v ω' i ∂P := fun v hv =>
    integral_apply_of_integrable (hYi v hv) i
  have hAm : MeasurableSet A := S.filtration.le t _ hA
  have hsub : ∀ {u}, u ∈ Icc t T → ∀ v ∈ uIcc t u, v ∈ Icc 0 T := fun hu v hv => by
    rw [uIcc_of_le hu.1] at hv; exact ⟨ht.1.trans hv.1, hv.2.trans hu.2⟩
  have hsub' : ∀ {u}, u ∈ Icc t T → ∀ v ∈ uIcc u T, v ∈ Icc 0 T := fun hu v hv => by
    rw [uIcc_of_le hu.2] at hv; exact ⟨ht.1.trans (hu.1.trans hv.1), hv.2⟩
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_, ?_, hVi, hYi⟩
  · rw [(hfw i).2 t u ht.1 hu.1 hu.2 A hA]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hv' := hsub hu v hv
    simp only [hdrift v hv']
    rw [integral_sub, integral_sub, setIntegral_const, smul_eq_mul, hmVeq v hv',
      integral_div]
    · exact (integrable_const _).integrableOn
    · exact (hVi v hv' i).integrableOn
    · exact ((integrable_const _).sub (hVi v hv' i)).integrableOn
    · exact ((hYi v hv' i).div_const _).integrableOn
  · rw [(hbw i).2 t u ht.1 hu.1 hu.2 A hA]
    have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    congr 1
    · simp only [csReduced, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [integral_law (measurable_of_inM2 hsol.X_mem hT').aemeasurable (φ := fun x => x)
        continuous_id, integral_const_mul, integral_sub (hVi T hT' i).integrableOn
        (integrable_const _).integrableOn, setIntegral_const, smul_eq_mul, hmVeq T hT']
    · refine intervalIntegral.integral_congr fun v hv => ?_
      have hv' := hsub' hu v hv
      simp only [hdriver v hv']
      rw [integral_add, integral_add, integral_neg, setIntegral_const, smul_eq_mul,
        integral_const_mul, integral_sub, setIntegral_const, smul_eq_mul, hmVeq v hv',
        hmYeq v hv']
      · exact (hVi v hv' i).integrableOn
      · exact (integrable_const _).integrableOn
      · exact (hYi v hv' i).neg.integrableOn
      · exact (integrable_const _).integrableOn
      · exact ((hYi v hv' i).neg.add (integrable_const _)).integrableOn
      · exact (((hVi v hv' i).sub (integrable_const _)).const_mul 2).integrableOn
  · have := (integrable_prod_restrict (A := A) (hsol.Y_mem.integrable_apply i)
      (Icc_subset_Icc ht.1 le_rfl)).integral_prod_right
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2 this
  · have := (integrable_prod_restrict (A := A) (hsol.X_mem.integrable_apply i)
      (Icc_subset_Icc ht.1 le_rfl)).integral_prod_right
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2 this

/-- The decoupling field of the reduced system of (5.8): for a solution `a` of the Riccati
problem of (5.11), every solution of `csReduced` satisfies `Y_t = a_t (V_t - 𝔼[V_t])` almost
surely, for `t ∈ [0, T]`. -/
theorem csReduced_decouple (hv0 : MemL2At P (S.filtration 0) v0) {a : ℝ → ℝ}
    (ha : IsCsRiccati γ T a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Y t ω = a t • (V t ω - ∫ ω', V t ω' ∂P) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hT' : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hcoord : ∀ i, ∀ᵐ ω ∂P, Y t ω i = a t * (V t ω i - ∫ ω', V t ω' i ∂P) := by
    intro i
    -- the means
    obtain ⟨hF0, hB0, -, -, hVi, hYi⟩ := csReduced_tested hsol hv0 i hT' (A := univ)
      MeasurableSet.univ
    simp only [setIntegral_univ, probReal_univ, one_mul] at hF0 hB0
    have hmY : ∀ u ∈ Icc 0 T, ∫ ω, Y u ω i ∂P = 0 := by
      intro u hu
      rw [hB0 u hu]
      simp
    have hmV : ∀ u ∈ Icc 0 T, ∫ ω, V u ω i ∂P = ∫ ω, V 0 ω i ∂P := by
      intro u hu
      rw [hF0 u hu]
      have : ∫ v in (0 : ℝ)..u, (∫ ω, V v ω i ∂P - ∫ ω, V v ω i ∂P
          - (∫ ω, Y v ω i ∂P) / (2 * γ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => by
          rw [uIcc_of_le hu.1] at hv
          simp [hmY v ⟨hv.1, hv.2.trans hu.2⟩]]
        simp
      rw [this, add_zero]
    -- tested against events of `𝓕_t`
    have key : ∀ A, MeasurableSet[S.filtration t] A → ∫ ω in A, Y t ω i ∂P
        = ∫ ω in A, a t * (V t ω i - ∫ ω', V t ω' i ∂P) ∂P := by
      intro A hA
      obtain ⟨hF, hB, hIY, hIV, -, -⟩ := csReduced_tested hsol hv0 i ht hA
      set m0 := ∫ ω, V 0 ω i ∂P
      have hsub : ∀ v ∈ Icc t T, v ∈ Icc 0 T := fun v hv => ⟨ht.1.trans hv.1, hv.2⟩
      have hd := cs_linear_decouple (γ := γ) (a := a)
        (u := fun v => ∫ ω in A, V v ω i ∂P - P.real A * m0)
        (y := fun v => ∫ ω in A, Y v ω i ∂P) ht.2
        (fun s hs => (ha.1 s ⟨ht.1.trans hs.1.le, hs.2.le⟩).hasDerivAt
          (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2))
        (fun s hs => (ha.1 s (hsub s hs)).continuousWithinAt.mono (Icc_subset_Icc ht.1 le_rfl))
        ha.2 hIY (hIV.sub intervalIntegrable_const)
        (fun s hs => by
          have e : ∫ v in t..s, (P.real A * ∫ ω, V v ω i ∂P - ∫ ω in A, V v ω i ∂P
              - (∫ ω in A, Y v ω i ∂P) / (2 * γ)) = ∫ v in t..s,
                (-(∫ ω in A, V v ω i ∂P - P.real A * m0) - (∫ ω in A, Y v ω i ∂P) / (2 * γ)) :=
            intervalIntegral.integral_congr fun v hv => by
              rw [uIcc_of_le hs.1] at hv
              simp only [hmV v (hsub v ⟨hv.1, hv.2.trans hs.2⟩), m0]
              ring
          rw [hF s hs, e]
          ring)
        (fun s hs => by
          rw [hB s hs]
          congr 1
          · rw [hmV T ⟨hT, le_rfl⟩]
          · refine intervalIntegral.integral_congr fun v hv => ?_
            rw [uIcc_of_le hs.2] at hv
            have hv' : v ∈ Icc 0 T := ⟨ht.1.trans (hs.1.trans hv.1), hv.2⟩
            simp only [hmV v hv', hmY v hv', m0]
            ring)
      simp only at hd
      rw [hd, integral_const_mul, integral_sub (hVi t ht i).integrableOn
        (integrable_const _).integrableOn, setIntegral_const, smul_eq_mul, hmV t ht]
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (S.filtration.le t)
      (fun A _ _ => (hYi t ht i).integrableOn)
      (fun A _ _ => (((hVi t ht i).sub (integrable_const _)).const_mul _).integrableOn)
      (fun A hA _ => key A hA) ?_ ?_
    · exact ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        (hsol.Y_mem.adapted t ht)).aestronglyMeasurable
    · exact ((((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        (hsol.X_mem.adapted t ht)).sub stronglyMeasurable_const).const_mul _).aestronglyMeasurable
  filter_upwards [ae_all_iff.2 hcoord] with ω hω
  ext i
  obtain ⟨-, -, -, -, hVi, -⟩ := csReduced_tested hsol hv0 i ht (A := univ) MeasurableSet.univ
  rw [hω i]
  simp [integral_apply_of_integrable (hVi t ht) i]

end MVFBSDE
