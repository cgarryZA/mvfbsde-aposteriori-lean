/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.LemmaA3Literal

/-!
# The generators of the refutations of Lemma A.3 are not adapted at any level

For every level `K ≥ 1` the coefficients of `a3Gen S K` and of `meanClipGen S K` are not adapted
to the augmented Brownian filtration. With `N = 64^K` and `m = (64^K - 32^K) / 2`, the odd grid
time `t = (2m + 1) / N` lies in the window `[1 - 2^{-K}, 1 - 2^{-(K+1)})` of level `K`, where the
field of level `K` is `2^{-K} sgn⁺(B_{(2m+2)/N} - B_{(2m+1)/N})`: a sign of a Brownian increment
after `t`, which no function measurable for `𝔽_t` equals almost surely.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open Bridges

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### An odd grid time in the window of each level -/

/-- The index `m = 32 · 64^{K'} - 16 · 32^{K'} = (64^K - 32^K) / 2` of the first pair of steps
of the window of level `K = K' + 1`. -/
def oddIdx (K' : ℕ) : ℤ := 32 * 64 ^ K' - 16 * 32 ^ K'

/-- The odd grid time `(2m + 1) / 64^K` of level `K = K' + 1`, `m = oddIdx K'`. -/
def oddTime (K' : ℕ) : ℝ := (2 * (oddIdx K' : ℝ) + 1) / lvlN (K' + 1)

/-- The grid time `(2m + 2) / 64^K` that follows `oddTime K'`. -/
def oddNext (K' : ℕ) : ℝ := (2 * (oddIdx K' : ℝ) + 2) / lvlN (K' + 1)

lemma two_oddIdx (K' : ℕ) :
    2 * (oddIdx K' : ℝ) = (64 : ℝ) ^ (K' + 1) - 32 ^ (K' + 1) := by
  unfold oddIdx; push_cast; ring

lemma inLevel_oddTime (K' : ℕ) : InLevel (K' + 1) (oddTime K') := by
  have hN := lvlN_pos (K' + 1)
  have h32 : (1 : ℝ) ≤ 32 ^ K' := one_le_pow₀ (by norm_num)
  refine ⟨by omega, ?_, ?_⟩
  · unfold oddTime
    rw [le_div_iff₀ hN, lvlLo_mul_lvlN, two_oddIdx]
    linarith
  · unfold oddTime
    rw [div_lt_iff₀ hN, lvlLo_succ_mul_lvlN, two_oddIdx]
    rw [pow_succ (32 : ℝ) K']
    linarith

lemma oddTime_nonneg (K' : ℕ) : 0 ≤ oddTime K' := by
  have h := (inLevel_oddTime K').2.1
  have : 0 ≤ lvlLo (K' + 1) := by
    unfold lvlLo
    have : (1 / 2 : ℝ) ^ (K' + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  linarith

lemma oddTime_le_one (K' : ℕ) : oddTime K' ≤ 1 :=
  ((inLevel_oddTime K').2.2.trans (lvlLo_lt_one _)).le

lemma oddTime_lt_oddNext (K' : ℕ) : oddTime K' < oddNext K' := by
  unfold oddTime oddNext
  exact div_lt_div_of_pos_right (by linarith) (lvlN_pos _)

/-- At `oddTime K'` the field of level `K = K' + 1` is
`2^{-K} sgn⁺(B_{oddNext K'} - B_{oddTime K'})`. -/
lemma levelPart_oddTime (S : BrownianSetting P 1) (K' : ℕ) (ω : Ω) :
    S.levelPart (K' + 1) ω (oddTime K')
      = lvlAmp (K' + 1) * S.incSign (oddTime K') (oddNext K') ω := by
  have hN := lvlN_pos (K' + 1)
  have hlev := level_eq (inLevel_oddTime K')
  rw [S.levelPart_of_level (by omega) hlev]
  have hval : lvlN (K' + 1) * oddTime K' / 2 = (oddIdx K' : ℝ) + 1 / 2 := by
    unfold oddTime; field_simp
  have ht : tri (K' + 1) (oddTime K') = 1 := by
    unfold tri
    rw [hval, show Real.pi * ((oddIdx K' : ℝ) + 1 / 2)
        = Real.pi / 2 + ((oddIdx K' : ℤ) : ℝ) * Real.pi by ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
    simp
  have hc : cellIdx (K' + 1) (oddTime K') = oddIdx K' := by
    unfold cellIdx
    rw [hval, Int.floor_eq_iff]
    constructor <;> linarith
  rw [ht, hc, mul_one]
  rfl

/-! ### Not adapted at any level -/

section NotAdapted

variable (S : BrownianSetting P 1)

/-- For every level `K ≥ 1` the coefficients of `a3Gen S K` are not adapted: at the odd grid time
`t` of the window of level `K`, `σ(·, t, x = -1, y = z = 0, δ₀)` is
`-2^{-K} sgn⁺(B_{t + 1/64^K} - B_t)`, which no function measurable for `𝔽_t` equals almost
surely. -/
theorem not_a3Gen_isAdapted_of_one_le {K : ℕ} (hK : 1 ≤ K) :
    ¬ (a3Gen S K).IsAdapted S.filtration 1 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  intro h
  set t : ℝ := oddTime K'
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨oddTime_nonneg K', oddTime_le_one K'⟩
  have hA := lvlAmp_pos (K' + 1)
  have hm := (h.σ t ht (Measure.dirac 0) dirac_zero_mem_P2).comp
    (measurable_prodMk_right (m := S.filtration t) (y := Triple.mk ((-1 : ℝ) • dcE) 0 0))
  have hF : Measurable[S.filtration t] fun ω =>
      -(lvlAmp (K' + 1))⁻¹
        * ((a3Gen S (K' + 1)).σ ω t (Triple.mk ((-1 : ℝ) • dcE) 0 0) (Measure.dirac 0)) (0, 0) :=
    (((EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) :
      Mat 1 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        hm.stronglyMeasurable).measurable).const_mul _
  refine S.not_aeEq_incSign (s := t) (t := oddNext K') (u := t) (oddTime_nonneg K')
    (oddTime_lt_oddNext K') le_rfl hF (ae_of_all _ fun ω => ?_)
  have hσ : ((a3Gen S (K' + 1)).σ ω t (Triple.mk ((-1 : ℝ) • dcE) 0 0) (Measure.dirac 0)) (0, 0)
      = -S.levelPart (K' + 1) ω t := by
    rw [a3Gen_σ_mk, smul_dcE_apply, clip_of_le_neg_one le_rfl]
    simp [Mat.identity]
  simp only [hσ, t, levelPart_oddTime]
  field_simp

/-- For every level `K ≥ 1` the coefficients of `meanClipGen S K` are not adapted: at the odd grid
time `t` of the window of level `K`, `σ(·, t, 0, μ)` with `𝔼_μ[y] = -1` is
`-2^{-K} sgn⁺(B_{t + 1/64^K} - B_t)`, which no function measurable for `𝔽_t` equals almost
surely. -/
theorem not_meanClipGen_isAdapted_of_one_le {K : ℕ} (hK : 1 ≤ K) :
    ¬ (meanClipGen S K).IsAdapted S.filtration 1 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  intro h
  set t : ℝ := oddTime K'
  set μ₀ : Measure (Triple 1 1 1) := Measure.dirac (Triple.mk 0 ((-1 : ℝ) • dcE) 0)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨oddTime_nonneg K', oddTime_le_one K'⟩
  have hA := lvlAmp_pos (K' + 1)
  have hm := (h.σ t ht μ₀ (dirac_mem_P2 _)).comp
    (measurable_prodMk_right (m := S.filtration t) (y := (0 : Triple 1 1 1)))
  have hF : Measurable[S.filtration t] fun ω =>
      -(lvlAmp (K' + 1))⁻¹ * ((meanClipGen S (K' + 1)).σ ω t 0 μ₀) (0, 0) :=
    (((EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) :
      Mat 1 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        hm.stronglyMeasurable).measurable).const_mul _
  refine S.not_aeEq_incSign (s := t) (t := oddNext K') (u := t) (oddTime_nonneg K')
    (oddTime_lt_oddNext K') le_rfl hF (ae_of_all _ fun ω => ?_)
  have hσ : ((meanClipGen S (K' + 1)).σ ω t 0 μ₀) (0, 0) = -S.levelPart (K' + 1) ω t := by
    change (-(0 : Triple 1 1 1).z + (S.levelPart (K' + 1) ω t * clip ((∫ θ', θ'.y ∂μ₀) 0))
      • Mat.identity 1) (0, 0) = _
    rw [integral_y_dirac, Triple.y_mk, smul_dcE_apply, clip_of_le_neg_one le_rfl]
    simp [Mat.identity]
  simp only [hσ, t, levelPart_oddTime]
  field_simp

end NotAdapted

/-! ### The settings with every level -/

/-- The counterexamples of `a_prior_time_error_admissible` lie in the paper's class at every
level. The space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is
the completed Brownian filtration; for every level `K ≥ 1` the coefficients of `a3Gen S K` are
not adapted, are measurable jointly in `(ω, t, θ, μ)` and satisfy (H.1) with the initial value
`-1` and (H.2), a deterministic triple solves (1.1), the Brownian grid is a driving martingale
and the scheme (2.1) has a solution in `𝒮_N` on `π_{64^K}`. -/
theorem lemmaA3_printed_setting_all :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ∀ K : ℕ, 1 ≤ K →
        ¬ (a3Gen S K).IsAdapted S.filtration 1 ∧
        ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (a3Gen S K).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (a3Gen S K).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (a3Gen S K).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => (a3Gen S K).g p.1 p.2.1 p.2.2)) ∧
        AssumptionH1 P S.filtration 1 (fun _ => a3X0) (a3Gen S K) 1 1 0 (3 / 4) 2 ∧
        TimeRegularity P 1 (a3Gen S K) (a3Modulus K) ∧
        SolvesMVFBSDE S 1 (fun _ => a3X0) (a3Gen S K) (a3X K) (a3Y K) (fun _ _ => 0) ∧
        IsDrivingMartingale P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K)) ∧
        IsSolution P S.filtration 1 (64 ^ K) (fun _ => a3X0) (a3Gen S K)
          (S.gridW 1 (64 ^ K)) (a3Tuple S K) := by
  obtain ⟨Ω, _, P, _, S, hc, hnull, hrc, hfilt, -, hall⟩ := lemmaA3_printed_setting
  exact ⟨Ω, _, P, _, S, hc, hnull, hrc, hfilt, fun K hK =>
    ⟨not_a3Gen_isAdapted_of_one_le S hK, hall K hK⟩⟩

/-- The counterexamples of `a_prior_time_error_literal_admissible` lie in the paper's class at
every level. The space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous
and is the completed Brownian filtration; `𝔼 S_N ≥ 2` from some level on; for every level
`K ≥ 1` the coefficients of `meanClipGen S K` are not adapted, are measurable jointly in
`(ω, t, θ, μ)` and satisfy (H.1) with the initial value `0` and (H.2), the zero triple solves
(1.1), and, once `𝔼 S_N ≥ 2`, the scheme (2.1) on `π_{64^K}` has a solution whose step extension,
with `M = 0`, is a member of the literal `𝒮_N` for the Brownian motion. -/
theorem lemmaA3_literal_setting_all :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      (∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 2 ≤ a3mu S K) ∧
      ∀ K : ℕ, 1 ≤ K →
        ¬ (meanClipGen S K).IsAdapted S.filtration 1 ∧
        ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (meanClipGen S K).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (meanClipGen S K).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (meanClipGen S K).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
            (meanClipGen S K).g p.1 p.2.1 p.2.2)) ∧
        AssumptionH1 P S.filtration 1 0 (meanClipGen S K) 1 0 (1 / 2) 0 1 ∧
        TimeRegularity P 1 (meanClipGen S K) levelModulus ∧
        SolvesMVFBSDE S 1 0 (meanClipGen S K) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
        (2 ≤ a3mu S K →
          LiteralInSN P S.filtration 1 (64 ^ K) S.W (stepExtension 1 (64 ^ K) (mcTuple S K).X)
            (stepExtension 1 (64 ^ K) (mcTuple S K).Y)
            (stepExtension 1 (64 ^ K) (Fin.snoc (mcTuple S K).Z 0))
            (stepExtension 1 (64 ^ K) (mcTuple S K).M) ∧
          SolvesScheme P 1 (64 ^ K) 0 (meanClipGen S K) (S.gridW 1 (64 ^ K))
            (literalTuple 1 (64 ^ K) (stepExtension 1 (64 ^ K) (mcTuple S K).X)
              (stepExtension 1 (64 ^ K) (mcTuple S K).Y)
              (stepExtension 1 (64 ^ K) (Fin.snoc (mcTuple S K).Z 0))
              (stepExtension 1 (64 ^ K) (mcTuple S K).M))) := by
  obtain ⟨Ω, _, P, _, S, hc, hnull, hrc, hfilt, -, hμ, hall⟩ := lemmaA3_literal_setting
  exact ⟨Ω, _, P, _, S, hc, hnull, hrc, hfilt, hμ, fun K hK =>
    ⟨not_meanClipGen_isAdapted_of_one_le S hK, hall K hK⟩⟩

end MVFBSDE.Acceptance
