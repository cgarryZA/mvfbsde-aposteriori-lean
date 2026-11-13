/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ProgressiveVersion
import MVFBSDEContinuous.TimeError.Estimator
import MVFBSDEContinuous.Error
import LevyStochCalc.Brownian.ItoLocalityStrict

/-!
# Solutions of (1.1) with adapted integrands

The paper's solutions of (1.1) (arXiv v3, lines 353–367 and 2380–2385) lie in `ℳ²`: adapted,
jointly measurable and square integrable. The stochastic integral of such an integrand is the
Itô integral of any of its progressively measurable versions (`InM2.exists_isItoIntegrand_ae_eq`),
which depends only on the `dt ⊗ dP`-class of the integrand (`BrownianSetting.itoIntegral_congr_ae`).

* `BrownianSetting.itoIntegralM2 S hH t` is `∫_0^t H_s dW_s` for `H ∈ ℳ²`.
* `SolvesMVFBSDEM2 S T ξ₀ gen X Y Z`: `X, Y, Z` and `σ(·, Θ, ℙ_Θ)` lie in `ℳ²`, the drift and
  driver are almost surely integrable, and for every `t ∈ [0, T]`, almost surely, the two
  equations of (1.1) hold with these stochastic integrals.
* `SolvesMVFBSDE.solvesMVFBSDEM2`: every solution of `SolvesMVFBSDE` is one of `SolvesMVFBSDEM2`.
* `SolvesMVFBSDEM2.solvesMVFBSDE`: a solution `(X, Y, Z)` of `SolvesMVFBSDEM2` and a progressive
  version `Z'` of `Z` along which the evaluated diffusion is an Itô integrand give a solution
  `(X, Y, Z')` of `SolvesMVFBSDE`, with the same `X` and `Y`.
* `zBar_congr_ae`, `errGrid_congr`, `errCont_congr`, `pathRegularity_congr`: the quantities of
  Section 4 do not change when `Z` is replaced by a process equal to it `dt ⊗ dP`-almost
  everywhere on `[0, T]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ}

/-- Two processes agree `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
def AeEqOn (P : Measure Ω) (T : ℝ) {E : Type*} (U V : ℝ → Ω → E) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), U s ω = V s ω

namespace BrownianSetting

variable (S : BrownianSetting P d)

/-- The Itô integral at `t ∈ [0, T]` depends only on the `dt ⊗ dP`-class of the integrand on
`[0, T]`. -/
theorem itoIntegral_congr_ae {T : ℝ} {k : ℕ} {H₁ H₂ : ℝ → Ω → Mat k d}
    (h₁ : IsItoIntegrand P S.filtration T H₁) (h₂ : IsItoIntegrand P S.filtration T H₂)
    (hae : AeEqOn P T H₁ H₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    S.itoIntegral h₁ t =ᵐ[P] S.itoIntegral h₂ t := by
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    filter_upwards [ItoStep.itoIntegral_zero_ae S h₁, ItoStep.itoIntegral_zero_ae S h₂]
      with ω ha hb
    rw [ha, hb]
  · have hc : ∀ a l, stochasticIntegralBrownian (S.motion.W l) S.filtration
        (S.isBrownianFiltration l) (fun ω s => extendByZero T H₁ s ω (a, l))
        (h₁.measurable_entry a l) (h₁.progressive_entry a l) (h₁.lintegral_entry_lt_top a l) t
        =ᵐ[P] stochasticIntegralBrownian (S.motion.W l) S.filtration
        (S.isBrownianFiltration l) (fun ω s => extendByZero T H₂ s ω (a, l))
        (h₂.measurable_entry a l) (h₂.progressive_entry a l) (h₂.lintegral_entry_lt_top a l) t :=
      fun a l => by
        refine stochasticIntegralBrownian_congr_ae _ _ _ _ _ _ _ _ _ hpos ?_
        filter_upwards [hae] with ω hω
        rw [ae_restrict_iff' measurableSet_Icc] at hω ⊢
        filter_upwards [hω] with s hs hst
        have hsT : s ∈ Set.Icc 0 T := ⟨hst.1, hst.2.trans ht.2⟩
        simp only [extendByZero, Set.indicator_of_mem hsT, hs hsT]
    filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hc a)] with ω hω
    ext a
    simp only [BrownianSetting.itoIntegral, MultidimBrownianMotion.stochasticIntegral]
    exact Finset.sum_congr rfl fun l _ => hω a l

/-- The Itô integral `∫_0^t H_s dW_s` of `H ∈ ℳ²(0, T)`: the integral of a progressively
measurable version of `H` (`InM2.exists_isItoIntegrand_ae_eq`). -/
def itoIntegralM2 {T : ℝ} {k : ℕ} {H : ℝ → Ω → Mat k d} (hH : InM2 P S.filtration T H)
    (t : ℝ) : Ω → Vec k :=
  S.itoIntegral hH.exists_isItoIntegrand_ae_eq.choose_spec.1 t

/-- The Itô integral of `H ∈ ℳ²` is, at each `t ∈ [0, T]`, almost surely the Itô integral of any
integrand equal to `H` `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
theorem itoIntegralM2_ae_eq {T : ℝ} {k : ℕ} {H V : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) (hV : IsItoIntegrand P S.filtration T V)
    (hae : AeEqOn P T V H) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    S.itoIntegralM2 hH t =ᵐ[P] S.itoIntegral hV t := by
  have hspec := hH.exists_isItoIntegrand_ae_eq.choose_spec
  refine S.itoIntegral_congr_ae hspec.1 hV ?_ ht
  filter_upwards [hspec.2, hae] with ω h1 h2
  filter_upwards [h1, h2] with s hs1 hs2
  rw [hs1, hs2]

end BrownianSetting

omit [IsProbabilityMeasure P] in
/-- A progressively measurable process is adapted: an Itô integrand on `[0, T]` lies in
`ℳ²(0, T)`. -/
theorem IsItoIntegrand.inM2 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {𝓕 : Filtration ℝ m0} {T : ℝ} {H : ℝ → Ω → E} (hH : IsItoIntegrand P 𝓕 T H) :
    InM2 P 𝓕 T H := by
  refine ⟨fun t ht => ?_, hH.measurable, hH.sq_integrable⟩
  have hp := hH.progressive t ht
  letI : MeasurableSpace Ω := 𝓕 t
  have h1 := hp.comp_measurable (measurable_prodMk_right (y := t))
  have h2 : (fun ω => (Set.Icc 0 t).indicator (fun s => H s ω) t) = H t := by
    funext ω
    rw [Set.indicator_of_mem (show t ∈ Set.Icc 0 t from ⟨ht.1, le_rfl⟩)]
  rw [← h2]
  exact h1

/-- A solution of (1.1) on `[0, T]` in the paper's class: `X, Y, Z ∈ ℳ²`, the evaluated
diffusion `σ(·, Θ, ℙ_Θ)` lies in `ℳ²`, `b(·, Θ, ℙ_Θ)` and `f(·, Θ, ℙ_Θ)` are almost surely
integrable on `[0, T]`, and for every `t ∈ [0, T]`, almost surely,
`X_t = ξ₀ + ∫_0^t b(s, Θ_s, ℙ_{Θ_s}) ds + ∫_0^t σ(s, Θ_s, ℙ_{Θ_s}) dW_s` and
`Y_t = g(X_T, ℙ_{X_T}) + ∫_t^T f(s, Θ_s, ℙ_{Θ_s}) ds - (∫_0^T Z_s dW_s - ∫_0^t Z_s dW_s)`, with
the stochastic integrals of `ℳ²` integrands (`BrownianSetting.itoIntegralM2`). -/
structure SolvesMVFBSDEM2 (S : BrownianSetting P d) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    Prop where
  X_mem : InM2 P S.filtration T X
  Y_mem : InM2 P S.filtration T Y
  Z_mem : InM2 P S.filtration T Z
  σ_mem : InM2 P S.filtration T fun s ω =>
    gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))
  b_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  f_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  forward : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ₀ ω
    + (∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    + S.itoIntegralM2 σ_mem t ω
  backward : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T))
    + (∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    - (S.itoIntegralM2 Z_mem T ω - S.itoIntegralM2 Z_mem t ω)

/-- Every solution of `SolvesMVFBSDE` is a solution in the paper's class. -/
theorem SolvesMVFBSDE.solvesMVFBSDEM2 {S : BrownianSetting P d} {T : ℝ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : SolvesMVFBSDE S T ξ₀ gen X Y Z) : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z := by
  have hσ := fun t ht => S.itoIntegralM2_ae_eq h.σ_mem.inM2 h.σ_mem
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) (t := t) ht
  have hZ := fun t ht => S.itoIntegralM2_ae_eq h.Z_mem.inM2 h.Z_mem
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) (t := t) ht
  refine ⟨h.X_mem, h.Y_mem, h.Z_mem.inM2, h.σ_mem.inM2, h.b_integrable, h.f_integrable,
    fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [h.forward t ht, hσ t ht] with ω h1 h2
    rw [h1, h2]
  · have hT : T ∈ Set.Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
    filter_upwards [h.backward t ht, hZ t ht, hZ T hT] with ω h1 h2 h3
    rw [h1, h2, h3]

section Invariance

variable {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d} {T : ℝ}

omit [IsProbabilityMeasure P] in
/-- Processes equal `dt ⊗ dP`-almost everywhere on `[0, T]` and jointly measurable are, for almost
every `s ∈ [0, T]`, almost surely equal at time `s`. -/
lemma AeEqOn.ae_ae_swap [SFinite P] (hZm : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1)
    (hZ'm : Measurable fun p : Ω × ℝ => extendByZero T Z' p.2 p.1) (h : AeEqOn P T Z' Z) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), Z' s =ᵐ[P] Z s := by
  have hset : MeasurableSet {p : Ω × ℝ | extendByZero T Z' p.2 p.1 = extendByZero T Z p.2 p.1} :=
    measurableSet_eq_fun hZ'm hZm
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      extendByZero T Z' s ω = extendByZero T Z s ω := by
    filter_upwards [h] with ω hω
    filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsI
    simp only [extendByZero, Set.indicator_of_mem hsI, hs]
  have h2 := (Measure.ae_ae_comm (μ := P) (ν := volume.restrict (Set.Icc (0 : ℝ) T)) hset).1 h1
  filter_upwards [h2, ae_restrict_mem measurableSet_Icc] with s hs hsI
  filter_upwards [hs] with ω hω
  simpa only [extendByZero, Set.indicator_of_mem hsI] using hω

omit [IsProbabilityMeasure P] in
/-- A coefficient `c(ω, s, Θ_s, ℙ_{Θ_s})` evaluated along `(X, Y, Z')` and along `(X, Y, Z)` agrees
`dt ⊗ dP`-almost everywhere on `[0, T]` when `Z' = Z` does: the states agree, and the laws agree
for almost every time. -/
lemma AeEqOn.coeff [SFinite P] {F : Type*} (c : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hZm : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1)
    (hZ'm : Measurable fun p : Ω × ℝ => extendByZero T Z' p.2 p.1) (h : AeEqOn P T Z' Z) :
    AeEqOn P T (fun s ω => c ω s (tripleProcess X Y Z' s ω) (law P (tripleProcess X Y Z' s)))
      (fun s ω => c ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) := by
  have hlaw : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      law P (tripleProcess X Y Z' s) = law P (tripleProcess X Y Z s) := by
    filter_upwards [h.ae_ae_swap hZm hZ'm] with s hs
    refine Measure.map_congr ?_
    filter_upwards [hs] with ω hω
    simp only [tripleProcess, hω]
  filter_upwards [h] with ω hω
  filter_upwards [hω, hlaw] with s h1 h2
  simp only [tripleProcess, h1, h2]

omit [IsProbabilityMeasure P] in
/-- The conditional averages `Z̄_i` are almost surely unchanged when `Z` is replaced by a process
equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`. -/
lemma zBar_congr_ae (𝓕 : Filtration ℝ m0) (hT : 0 ≤ T) {N : ℕ} (h : AeEqOn P T Z' Z)
    (i : Fin N) : zBar P 𝓕 T N Z' i =ᵐ[P] zBar P 𝓕 T N Z i := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hsub : Set.Icc (gridTime T N i) (gridTime T N (i + 1)) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (gridTime_mem_Icc hT hN i.2.le).1 (gridTime_mem_Icc hT hN i.2).2
  have hint : (fun ω => ∫ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), Z' s ω)
      =ᵐ[P] fun ω => ∫ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), Z s ω :=
    h.mono fun ω hω => integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hω)
  filter_upwards [condExp_congr_ae (m := 𝓕 (gridTime T N i)) hint] with ω hω
  simp only [zBar, hω]

omit [IsProbabilityMeasure P] in
/-- `ERR_π` is unchanged when `Z` is replaced by a process equal to it `dt ⊗ dP`-almost
everywhere on `[0, T]`. -/
lemma errGrid_congr (𝓕 : Filtration ℝ m0) (hT : 0 ≤ T) {N : ℕ} (h : AeEqOn P T Z' Z)
    (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) :
    errGrid P 𝓕 T N X Y Z' Xh Yh Zh = errGrid P 𝓕 T N X Y Z Xh Yh Zh := by
  unfold errGrid
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold meanSq
  exact lintegral_congr_ae ((zBar_congr_ae 𝓕 hT h i).mono fun ω hω => by simp only [hω])

omit [IsProbabilityMeasure P] in
/-- `ERR` is unchanged when `Z` is replaced by a process equal to it `dt ⊗ dP`-almost everywhere
on `[0, T]`. -/
lemma errCont_congr (hT : 0 ≤ T) {N : ℕ} (h : AeEqOn P T Z' Z)
    (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) :
    errCont P T N X Y Z' Xh Yh Zh = errCont P T N X Y Z Xh Yh Zh := by
  unfold errCont
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hsub : Set.Icc (gridTime T N i) (gridTime T N (i + 1)) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (gridTime_mem_Icc hT hN i.2.le).1 (gridTime_mem_Icc hT hN i.2).2
  refine lintegral_congr_ae (h.mono fun ω hω => lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hω] with t ht
  simp only [ht]

omit [IsProbabilityMeasure P] in
/-- `R_π` is unchanged when `Z` is replaced by a process equal to it `dt ⊗ dP`-almost everywhere
on `[0, T]`. -/
lemma pathRegularity_congr (𝓕 : Filtration ℝ m0) (hT : 0 ≤ T) {N : ℕ} (h : AeEqOn P T Z' Z) :
    pathRegularity P 𝓕 T N X Y Z' = pathRegularity P 𝓕 T N X Y Z := by
  unfold pathRegularity
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hsub : Set.Icc (gridTime T N i) (gridTime T N (i + 1)) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (gridTime_mem_Icc hT hN i.2.le).1 (gridTime_mem_Icc hT hN i.2).2
  refine lintegral_congr_ae ?_
  filter_upwards [h, zBar_congr_ae 𝓕 hT h i] with ω hω hz
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hω] with t ht
  simp only [ht, hz]

end Invariance

/-- A solution `(X, Y, Z)` of (1.1) in the paper's class, and a progressively measurable version
`Z'` of `Z` along which the evaluated diffusion `σ(·, X, Y, Z', ℙ_{(X, Y, Z')})` is an integrand
of the Itô integral, give a solution `(X, Y, Z')` of `SolvesMVFBSDE`, with the same `X` and
`Y`. -/
theorem SolvesMVFBSDEM2.solvesMVFBSDE {S : BrownianSetting P d} {T : ℝ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}
    (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) (hZ' : IsItoIntegrand P S.filtration T Z')
    (hZZ' : AeEqOn P T Z' Z)
    (hσ' : IsItoIntegrand P S.filtration T fun s ω =>
      gen.σ ω s (tripleProcess X Y Z' s ω) (law P (tripleProcess X Y Z' s))) :
    SolvesMVFBSDE S T ξ₀ gen X Y Z' := by
  have hb := hZZ'.coeff (X := X) (Y := Y) gen.b h.Z_mem.measurable hZ'.measurable
  have hσ := hZZ'.coeff (X := X) (Y := Y) gen.σ h.Z_mem.measurable hZ'.measurable
  have hf := hZZ'.coeff (X := X) (Y := Y) gen.f h.Z_mem.measurable hZ'.measurable
  refine ⟨h.X_mem, h.Y_mem, hZ', hσ', ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [h.b_integrable, hb] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [h.f_integrable, hf] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [h.forward t ht, S.itoIntegralM2_ae_eq h.σ_mem hσ' hσ ht, hb]
      with ω h1 h2 h3
    rw [h1, h2, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc le_rfl ht.2) h3)]
  · have hT : T ∈ Set.Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
    filter_upwards [h.backward t ht, S.itoIntegralM2_ae_eq h.Z_mem hZ' hZZ' ht,
      S.itoIntegralM2_ae_eq h.Z_mem hZ' hZZ' hT, hf] with ω h1 h2 h3 h4
    rw [h1, h2, h3, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc ht.1 le_rfl) h4)]

end MVFBSDE
