/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContLinearCaseOneGen

/-!
# The base case of the continuation method in the first case of (H.1)(1)

`linear_fbsde_solvable_caseOne`: for `0 < β₁` and `G` of rank `m`, the coupled linear reference
system `dX = (-β₁ G^* Y + φ) dt + (-β₁ G^* Z + ψ) dW`, `-dY = (β₂ G X + γ) dt - Z dW`,
`Y_T = G X_T + η` has a solution in `ℳ²` for every initial value and admissible source.

The constants `G, 0, β₁, 0` satisfy the conditions of (H.1)(1), and two continuations with them
reach the reference system.

* Along `refGen G β₁ 0 0` (`b = -β₁ G^* y`, `σ = -β₁ G^* z`, `f = g = 0`) the interpolated
  system at `λ = 1` is decoupled: `-dY = γ dt - Z dW`, `Y_T = η` is solved by the martingale
  representation, and then `X` explicitly (`solvable_one`). The continuation runs from `λ = 1`
  down to `λ = 0`, where the system is the reference system with `β₂ = 0`.
* Along `refGen G β₁ β₂ 1` (`f = β₂ G x`, `g = G x`) the interpolated system with the constants
  `G, 0, β₁, 0` at `λ = 0` is the same system, and at `λ = 1` it is the reference system with
  `β₂`.

The steps of both continuations are `exists_solution_shift`, with the stability constant of
`cont_stability`; `iterate_down` and `iterate_up` chain them.

* `fbsde_exists_M2`: existence for (1.1) under (H.1), with `fbsde_exists_M2_of_caseOne`.
* `fbsde_wellposed_M2`: well-posedness for (1.1) under (H.1), with `fbsde_unique_measurable`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContLinearCaseOne

set_option linter.unusedSectionVars false

section Iterate

/-- A property of `λ` that passes from `λ₀ ∈ [0, 1]` to `λ₀ + δ ∈ [0, 1]` whenever `|δ| ≤ c`,
`c > 0`, passes from `λ = 1` to `λ = 0`. -/
theorem iterate_down {Solv : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hstep : ∀ lam₀ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, |δ| ≤ c → lam₀ + δ ∈ Set.Icc (0 : ℝ) 1 →
      Solv lam₀ → Solv (lam₀ + δ))
    (h1 : Solv 1) : Solv 0 := by
  have hk : ∀ k : ℕ, Solv (max 0 (1 - k * c)) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      set l₀ := max (0 : ℝ) (1 - k * c) with hl₀
      set l₁ := max (0 : ℝ) (1 - ((k + 1 : ℕ) : ℝ) * c) with hl₁
      have hl₀I : l₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by
          have : (0 : ℝ) ≤ k * c := by positivity
          linarith)⟩
      have hl₁I : l₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * c := by positivity
          linarith)⟩
      have hle : l₁ ≤ l₀ := max_le_max le_rfl (by push_cast; nlinarith)
      have hcast : ((k + 1 : ℕ) : ℝ) * c = k * c + c := by push_cast; ring
      have hge : l₀ - c ≤ l₁ := by
        have h₁ : 1 - ((k + 1 : ℕ) : ℝ) * c ≤ l₁ := le_max_right _ _
        have h₂ : (0 : ℝ) ≤ l₁ := le_max_left _ _
        rcases le_total (1 - k * c) 0 with h | h
        · rw [hl₀, max_eq_left h]
          linarith
        · rw [hl₀, max_eq_right h]
          linarith
      have e : l₀ + (l₁ - l₀) = l₁ := by ring
      have h := hstep l₀ hl₀I (l₁ - l₀) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [e]; exact hl₁I) ih
      rwa [e] at h
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / c)
  have hK1 : 1 ≤ (K : ℝ) * c := by
    have := mul_le_mul_of_nonneg_right hK hc.le
    rwa [div_mul_cancel₀ _ hc.ne'] at this
  have := hk K
  rwa [max_eq_left (by linarith)] at this

/-- A property of `λ` that passes from `λ₀ ∈ [0, 1]` to `λ₀ + δ ∈ [0, 1]` whenever `|δ| ≤ c`,
`c > 0`, passes from `λ = 0` to `λ = 1`. -/
theorem iterate_up {Solv : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hstep : ∀ lam₀ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, |δ| ≤ c → lam₀ + δ ∈ Set.Icc (0 : ℝ) 1 →
      Solv lam₀ → Solv (lam₀ + δ))
    (h0 : Solv 0) : Solv 1 := by
  have h' := iterate_down (Solv := fun l => Solv (1 - l)) hc (fun l hl δ hδ hlδ h => by
    have e : 1 - (l + δ) = (1 - l) + -δ := by ring
    rw [e]
    exact hstep (1 - l) ⟨by linarith [hl.2], by linarith [hl.1]⟩ (-δ) (by rwa [abs_neg])
      ⟨by linarith [hlδ.2], by linarith [hlδ.1]⟩ h) (by simpa using h0)
  simpa using h'

end Iterate

section Step

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ} {ξ₀ : Ω → Vec n}

/-- Solvability of the interpolated system at `λ` from `ξ₀` for every admissible source. -/
def Solv (S : Bridges.BrownianSettingOn P T d) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (lam : ℝ) : Prop :=
  ∀ src : ContSources Ω n m d, src.Admissible P S.filtration T →
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z

/-- **The two-sided continuation step.** Under the hypotheses of `cont_step`, there is `c > 0`
such that solvability of the interpolated system from `ξ₀` at `λ₀ ∈ [0, 1]` passes to every
`λ₀ + δ ∈ [0, 1]` with `|δ| ≤ c`. -/
theorem exists_step (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (hT : 0 < T)
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (hAd : gen.IsAdapted S.filtration T)
    (hσm : gen.SigmaMeasurableW2 T) (hbm : gen.DriftMeasurableW2 T)
    (hfm : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)))
    (hσ0 : InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)))
    (hf0 : InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0))) :
    ∃ c : ℝ, 0 < c ∧ ∀ lam₀ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, |δ| ≤ c →
      lam₀ + δ ∈ Set.Icc (0 : ℝ) 1 → Solv S G β₁ β₂ ξ₀ gen lam₀ →
      Solv S G β₁ β₂ ξ₀ gen (lam₀ + δ) := by
  have hξ₀ := hH.integrable.init
  obtain ⟨C, hC, hst⟩ := cont_stability n m d hn hm hd T hT G α β₁ β₂ L
  set M := ContStep.contM G d β₁ β₂ L with hMdef
  have hM := ContStep.contM_nonneg G d β₁ β₂ L
  set A : ℝ := (T + 2) * (C + 1) * 8 * (M + 1) with hA
  have hA1 : 1 ≤ A := by
    have p1 : 1 ≤ (T + 2) * (C + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have p2 : 1 ≤ (T + 2) * (C + 1) * 8 := one_le_mul_of_one_le_of_one_le p1 (by norm_num)
    exact one_le_mul_of_one_le_of_one_le p2 (by linarith)
  refine ⟨1 / (4 * A), by positivity, ?_⟩
  intro lam₀ hlam₀ δ hδ _ hsolv src hsrc
  have hq : (T + 2) * C * (2 * δ ^ 2) * (4 * M) ≤ 1 / 4 := by
    have e1 : (T + 2) * C * (2 * δ ^ 2) * (4 * M) = ((T + 2) * C * 8 * M) * δ ^ 2 := by ring
    have e2 : (T + 2) * C * 8 * M ≤ A := by
      have : A - (T + 2) * C * 8 * M = 8 * (T + 2) * (C + M + 1) := by rw [hA]; ring
      have h0 : 0 ≤ 8 * (T + 2) * (C + M + 1) := by positivity
      linarith
    have e3 : δ ^ 2 ≤ (1 / (4 * A)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    have hA0 : 0 < A := by linarith
    have e4 : A * (1 / (4 * A)) ^ 2 = 1 / (16 * A) := by
      field_simp
      ring
    have e5 : 1 / (16 * A) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (T + 2) * C * (2 * δ ^ 2) * (4 * M) = ((T + 2) * C * 8 * M) * δ ^ 2 := e1
      _ ≤ A * δ ^ 2 := mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
      _ ≤ A * (1 / (4 * A)) ^ 2 := mul_le_mul_of_nonneg_left e3 hA0.le
      _ = 1 / (16 * A) := e4
      _ ≤ 1 / 4 := e5
  have hstab : ContStep.StabAt S G β₁ β₂ lam₀ C ξ₀ gen :=
    fun s s' hs hs' X X' Y Y' Z Z' h h' t ht => hst Ω P S ξ₀ ξ₀ gen hH hξ₀ hAd hσm hbm hfm
      hb0 lam₀ hlam₀ s s' hs hs' X X' Y Y' Z Z' h h' t ht
  exact ContStep.exists_solution_shift hT hH hξ₀ hAd hσm hbm hfm hb0 hσ0 hf0 hC hq hstab hsolv
    hsrc

end Step

section Decoupled

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ}

set_option maxHeartbeats 1000000 in
-- one context carries the explicit solution and its two equations
/-- **The decoupled end of the reverse continuation.** The interpolated system along
`refGen G β₁ 0 0` with the constants `G, β₁, 0` at `λ = 1`,
`dX = (-β₁ G^* Y + φ) dt + (-β₁ G^* Z + ψ) dW`, `-dY = γ dt - Z dW`, `Y_T = η`, has a solution in
`ℳ²` for every initial value in `L²(𝓕_0)` and every admissible source. -/
theorem solvable_one (hm : 0 < m) (hd : 0 < d) (hT : 0 < T) (S : Bridges.BrownianSettingOn P T d)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ : ℝ) {ξ₀ : Ω → Vec n} (hξ₀ : MemL2At P (S.filtration 0) ξ₀)
    {src : ContSources Ω n m d} (hsrc : src.Admissible P S.filtration T) :
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ 0 1 ξ₀ (refGen Ω G d β₁ 0 0) src X Y Z := by
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  let A : Vec m →L[ℝ] Vec n := opGt G
  let B : Mat m d →L[ℝ] Mat n d := Mat.leftMulL G.transpose
  -- the backward equation
  set R : Ω → Vec m := fun ω => src.η ω + ∫ s in Set.Icc 0 T, src.γ s ω with hRdef
  have hR : MemL2At P (S.filtration T) R :=
    ⟨hsrc.η.1.add (ContStep.stronglyMeasurable_setIntegral_of_inM2 S hsrc.γ hTI),
      hsrc.η.2.add (memLp_setIntegral_of_memLp_prod hT.le hsrc.γ.memLp_prod)⟩
  obtain ⟨Z, hZ, JR, hJR, hRe⟩ := martingale_representation_cited m d hm hd T hT Ω P S R hR
  obtain ⟨K, hK, hKi⟩ := itoIntegral_exists_on m d T hT Ω P S Z hZ
  set cR : Ω → Vec m := P[R | S.filtration 0] with hcRdef
  have hcR : MemL2At P (S.filtration 0) cR :=
    ⟨stronglyMeasurable_condExp, hR.2.condExp one_le_two⟩
  set Y : ℝ → Ω → Vec m := fun t ω => cR ω + K t ω - ∫ s in Set.Icc 0 t, src.γ s ω with hYdef
  have hY : InM2 P S.filtration T Y :=
    ((ContStep.inM2_const_time hcR).add' hK).sub' (ContStep.inM2_setIntegral S hT.le hsrc.γ)
  -- the forward equation
  set a : ℝ → Ω → Vec n := fun s ω => (-(β₁ • A)) (Y s ω) + src.φ s ω with hadef
  have ha : InM2 P S.filtration T a := (hY.clm (-(β₁ • A))).add' hsrc.φ
  set D : ℝ → Ω → Mat n d := fun s ω => (-(β₁ • B)) (Z s ω) + src.ψ s ω with hDdef
  have hD : InM2 P S.filtration T D := (hZ.clm (-(β₁ • B))).add' hsrc.ψ
  obtain ⟨J, hJ, hJi⟩ := itoIntegral_exists_on n d T hT Ω P S D hD
  set X : ℝ → Ω → Vec n := fun t ω => ξ₀ ω + (∫ s in Set.Icc 0 t, a s ω) + J t ω with hXdef
  have hX : InM2 P S.filtration T X :=
    ((ContStep.inM2_const_time hξ₀).add' (ContStep.inM2_setIntegral S hT.le ha)).add' hJ
  let gen₁ := (refGen Ω G d β₁ 0 0).interp G β₁ 0 1 src
  have cb : ∀ ω s θ μ, gen₁.b ω s θ μ = (-(β₁ • A)) θ.y + src.φ s ω := by
    intro ω s θ μ
    simp [gen₁, Generator.interp, refGen, A]
  have cσ : ∀ ω s θ μ, gen₁.σ ω s θ μ = (-(β₁ • B)) θ.z + src.ψ s ω := by
    intro ω s θ μ
    simp [gen₁, Generator.interp, refGen, B]
  have cf : ∀ ω s θ μ, gen₁.f ω s θ μ = src.γ s ω := by
    intro ω s θ μ
    simp [gen₁, Generator.interp, refGen]
  have cg : ∀ ω x ν, gen₁.g ω x ν = src.η ω := by
    intro ω x ν
    simp [gen₁, Generator.interp, refGen]
  have hKT : K T =ᵐ[P] JR := S.isMatItoIntegralAt_unique hT hZ hTI (hKi T hTI) hJR
  have hint : ∀ᵐ ω ∂P, IntegrableOn (fun s => src.γ s ω) (Set.Icc 0 T) :=
    LevyStochCalc.Ito.FiniteHorizon.ae_integrableOn_of_memLp hsrc.γ.memLp_prod
  refine ⟨X, Y, Z, ?_⟩
  change PaperSolutionAE S ξ₀ gen₁ X Y Z
  refine ⟨hX, hY, hZ, ⟨D, hD, Eventually.of_forall fun ω =>
    Eventually.of_forall fun s => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [cσ]
    rfl
  · filter_upwards [LevyStochCalc.Ito.FiniteHorizon.ae_integrableOn_of_memLp
      ha.memLp_prod] with ω hω
    simp only [cb]
    exact hω
  · filter_upwards [hint] with ω hω
    simp only [cf]
    exact hω
  · intro t ht
    refine ⟨J t, ?_, Eventually.of_forall fun ω => ?_⟩
    · simp only [cσ]
      exact hJi t ht
    · simp only [cb]
      rfl
  · intro t ht
    refine ⟨K T, K t, hKi T hTI, hKi t ht, ?_⟩
    filter_upwards [hKT, hRe, hint] with ω e1 e2 e3
    simp only [cg, cf]
    have hsplit : ∫ s in Set.Icc t T, src.γ s ω
        = (∫ s in Set.Icc 0 T, src.γ s ω) - ∫ s in Set.Icc 0 t, src.γ s ω := by
      have h1 := setIntegral_Icc_sub_eq e3 ht
      rw [setIntegral_Icc_eq_intervalIntegral ht.1]
      rw [sub_eq_iff_eq_add] at h1
      rw [h1]
      abel
    have hR' : src.η ω + ∫ s in Set.Icc 0 T, src.γ s ω = cR ω + K T ω := by
      rw [e1]
      exact e2
    have key : src.η ω = cR ω + K T ω - ∫ s in Set.Icc 0 T, src.γ s ω := by
      rw [← hR']
      abel
    rw [hsplit, key]
    simp only [Y]
    abel

end Decoupled

section Interp

variable {Ω : Type*} {n m d : ℕ}

/-- At `λ = 0` the interpolated generator does not depend on the generator. -/
lemma interp_zero_eq (gen gen' : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ : ℝ) (src : ContSources Ω n m d) :
    gen.interp G β₁ β₂ 0 src = gen'.interp G β₁ β₂ 0 src := by
  simp [Generator.interp]

/-- The interpolated system along `refGen G β₁ β₂ 1` with the constants `G, β₁, 0` at `λ = 1` is
the interpolated system at `λ = 0` with the constants `G, β₁, β₂`. -/
lemma interp_refGen_one (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (src : ContSources Ω n m d) :
    (refGen Ω G d β₁ β₂ 1).interp G β₁ 0 1 src = gen.interp G β₁ β₂ 0 src := by
  simp [Generator.interp, refGen]

end Interp

end ContLinearCaseOne

open ContLinearCaseOne in
/-- **The base case in the first case of (H.1)(1).** For `0 < β₁` and `G` of rank `m`, the
linear reference system `dX = (-β₁ G^* Y + φ) dt + (-β₁ G^* Z + ψ) dW`,
`-dY = (β₂ G X + γ) dt - Z dW`, `Y_T = G X_T + η` has a solution in `ℳ²` for every initial value
in `L²(𝓕_0)` and every admissible source. -/
theorem linear_fbsde_solvable_caseOne : PaperSpec.linear_fbsde_solvable_caseOne := by
  intro n m d hn hm hd T hT G α β₁ β₂ hc hβ₁ hrk Ω _ P _ S gen ξ₀ src hξ₀ hsrc
  have hk := monotonicityConstants_caseOne hc hβ₁ hrk
  have hβ₂ := hc.beta₂_nonneg
  -- the reverse continuation along `refGen G β₁ 0 0`
  have hH₁ := refGen_assumptionH1 (d := d) P S.filtration T hξ₀ hk (le_refl (0 : ℝ))
    (le_refl (0 : ℝ))
  obtain ⟨c₁, hc₁, hst₁⟩ := exists_step hn hm hd hT hH₁ (refGen_isAdapted _ T)
    (refGen_sigmaMeasurableW2 T) (refGen_driftMeasurableW2 T) (refGen_driverMeasurableW2 T)
    (refGen_b0 _ T) (refGen_σ0 _ T) (refGen_f0 _ T)
  have hA0 : Solv S G β₁ 0 ξ₀ (refGen Ω G d β₁ 0 0) 0 :=
    iterate_down hc₁ hst₁ (fun s hs => solvable_one hm hd hT S G β₁ hξ₀ hs)
  -- the forward continuation along `refGen G β₁ β₂ 1`
  have hH₂ := refGen_assumptionH1 (d := d) P S.filtration T hξ₀ hk hβ₂ zero_le_one
  obtain ⟨c₂, hc₂, hst₂⟩ := exists_step hn hm hd hT hH₂ (refGen_isAdapted _ T)
    (refGen_sigmaMeasurableW2 T) (refGen_driftMeasurableW2 T) (refGen_driverMeasurableW2 T)
    (refGen_b0 _ T) (refGen_σ0 _ T) (refGen_f0 _ T)
  have hB0 : Solv S G β₁ 0 ξ₀ (refGen Ω G d β₁ β₂ 1) 0 := fun s hs => by
    obtain ⟨X, Y, Z, h⟩ := hA0 s hs
    refine ⟨X, Y, Z, ?_⟩
    have h' : PaperSolutionAE S ξ₀ ((refGen Ω G d β₁ 0 0).interp G β₁ 0 0 s) X Y Z := h
    change PaperSolutionAE S ξ₀ ((refGen Ω G d β₁ β₂ 1).interp G β₁ 0 0 s) X Y Z
    rwa [interp_zero_eq (refGen Ω G d β₁ β₂ 1) (refGen Ω G d β₁ 0 0)]
  obtain ⟨X, Y, Z, h⟩ := iterate_up hc₂ hst₂ hB0 src hsrc
  refine ⟨X, Y, Z, ?_⟩
  have h' : PaperSolutionAE S ξ₀ ((refGen Ω G d β₁ β₂ 1).interp G β₁ 0 1 src) X Y Z := h
  change PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ 0 src) X Y Z
  rwa [interp_refGen_one gen] at h'

/-- **Existence for (1.1) under (H.1)**, with adapted coefficients, the joint measurability of
`b`, `σ`, `f` and (H.1)(3) read in `ℳ²`. -/
theorem fbsde_exists_M2 : PaperSpec.fbsde_exists_M2 :=
  fbsde_exists_M2_of_caseOne linear_fbsde_solvable_caseOne

/-- **Well-posedness of (1.1) under (H.1)**, with adapted coefficients, the joint measurability
of `b`, `σ`, `f` and (H.1)(3) read in `ℳ²`: a solution in `ℳ²` exists and any two agree. -/
theorem fbsde_wellposed_M2 : PaperSpec.fbsde_wellposed_M2 :=
  ⟨fbsde_exists_M2, fbsde_unique_measurable⟩

end Acceptance

end MVFBSDE
