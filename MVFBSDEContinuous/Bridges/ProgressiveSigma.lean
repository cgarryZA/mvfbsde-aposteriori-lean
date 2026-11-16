/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ProgressiveClosure
import MVFBSDEContinuous.PathRegularity.Solution
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# The diffusion along a solution in the paper's class

`SolvesMVFBSDE` asks the diffusion evaluated along the solution,
`(ω, s) ↦ σ(ω, s, Θ_s(ω), ℙ_{Θ_s})`, to be progressively measurable. Along progressive
processes this follows from `Generator.IsMeasurableLawσ`: the diffusion is measurable in all its
arguments jointly (the measurability of the preamble of (H.1), read on laws in `𝒫₂`), and at
each fixed time `t ∈ [0, T]` it is `𝓕_t ⊗ 𝓑 ⊗ 𝒢`-measurable in `(ω, θ, μ)` on `𝒫₂`
(`Generator.IsAdapted`, jointly in the law). With the time modulus of (H.2), the diffusion is the
limit of its values at dyadic times `≤ t`, outside one null set of `ω`; on that null set,
joint measurability suffices, since the filtration contains the null sets. The laws along the
solution must lie in `𝒫₂` at every time, which (H.1) gives for the right-continuous
modifications of `ProgressiveClosure`.

`Generator.IsProgressiveσ` implies `Generator.IsMeasurableLawσ`, and not conversely: a diffusion
may be changed at laws outside `𝒫₂` into a function that is not measurable in time.

* `Generator.IsMeasurableLawσ`, `Generator.IsProgressiveσ.isMeasurableLawσ`,
  `Generator.not_isProgressiveσ_offP2`.
* `isItoIntegrand_σ_of_isMeasurableLawσ`: along progressive processes with laws in `𝒫₂`, the
  evaluated diffusion is an Itô integrand.
* `SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE_of_isMeasurableLawσ`: a solution in the
  paper's class has a modification that solves `SolvesMVFBSDE`.
* `PaperSpec.time_error_adapted.of_solvesMVFBSDEM2_isMeasurableLawσ`,
  `PaperSpec.a_posterior_conts_errGrid_adapted.of_solvesMVFBSDEM2_isMeasurableLawσ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal Cardinal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

/-- The laws in `𝒫₂` of a triple, with the σ-algebra induced by that of the evaluations
`μ ↦ μ(A)`. -/
abbrev P2Law (n m d : ℕ) : Type := {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}

/-- The measurability of the diffusion used for the stochastic integral of (1.1): the map
`(ω, s, θ, μ) ↦ 1_{[0, T]}(s) σ(ω, s, θ, μ)` is measurable on `Ω × ℝ × Triple × 𝒫₂`, and for
every `t ∈ [0, T]` the map `(ω, θ, μ) ↦ σ(ω, t, θ, μ)` is `𝓕_t ⊗ 𝓑 ⊗ 𝒢`-measurable on
`Ω × Triple × 𝒫₂`. -/
structure Generator.IsMeasurableLawσ (𝓕 : Filtration ℝ m0) (T : ℝ) (gen : Generator Ω n m d) :
    Prop where
  adapted : ∀ t ∈ Set.Icc 0 T, Measurable[((𝓕 t).prod inferInstance).prod inferInstance]
    fun q : (Ω × Triple n m d) × P2Law n m d => gen.σ q.1.1 t q.1.2 q.2.1
  joint : Measurable fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
    (Set.Icc 0 T).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2.1) q.1.2

lemma prod_le_prod_left' {α β : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ ≤ m₂)
    (mβ : MeasurableSpace β) : m₁.prod mβ ≤ m₂.prod mβ :=
  sup_le_sup_right (MeasurableSpace.comap_mono h) _

/-- A progressively measurable diffusion satisfies `Generator.IsMeasurableLawσ`. -/
theorem Generator.IsProgressiveσ.isMeasurableLawσ {𝓕 : Filtration ℝ m0} {T : ℝ}
    {gen : Generator Ω n m d} (h : gen.IsProgressiveσ 𝓕 T) (hT : 0 ≤ T) :
    gen.IsMeasurableLawσ 𝓕 T := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have hg : Measurable[((𝓕 t).prod inferInstance).prod inferInstance,
        ((𝓕 t).prod inferInstance).prod inferInstance]
        fun q : (Ω × Triple n m d) × P2Law n m d => ((q.1.1, t), (q.1.2, q.2.1)) :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
    have heq : (fun q : (Ω × Triple n m d) × P2Law n m d => gen.σ q.1.1 t q.1.2 q.2.1) =
        (fun q : (Ω × ℝ) × (Triple n m d × Measure (Triple n m d)) =>
          (Set.Icc 0 t).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2) q.1.2) ∘
        fun q : (Ω × Triple n m d) × P2Law n m d => ((q.1.1, t), (q.1.2, q.2.1)) := by
      funext q
      simp only [Function.comp, Set.indicator_of_mem (show t ∈ Set.Icc 0 t from ⟨ht.1, le_rfl⟩)]
    rw [heq]
    exact (h t ht).comp hg
  · have h1 := (h T ⟨hT, le_rfl⟩).mono (prod_le_prod_left' (prod_le_prod_left' (𝓕.le T) _) _)
      le_rfl
    have hg : Measurable fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
        (q.1, (q.2.1, q.2.2.1)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
    exact h1.comp hg

section NullSets

/-- When `𝓖` contains the measurable `P`-null sets, a jointly measurable function vanishing
outside `N × β`, for a measurable `P`-null set `N`, is `𝓖 ⊗ 𝓑`-measurable. -/
lemma measurable_indicator_null_prod {P : Measure Ω} {𝓖 : MeasurableSpace Ω}
    (hnull : ∀ s : Set Ω, MeasurableSet[m0] s → P s = 0 → MeasurableSet[𝓖] s) {N : Set Ω}
    (hN : MeasurableSet[m0] N) (hN0 : P N = 0) {β : Type*} [MeasurableSpace β] {E : Type*}
    [Zero E] [MeasurableSpace E] {F : Ω × β → E} (hF : Measurable[m0.prod inferInstance] F) :
    Measurable[𝓖.prod inferInstance] fun p => (N ×ˢ (Set.univ : Set β)).indicator F p := by
  have hNu : MeasurableSet[𝓖.prod inferInstance] (N ×ˢ (Set.univ : Set β)) := by
    letI : MeasurableSpace Ω := 𝓖
    exact (hnull N hN hN0).prod MeasurableSet.univ
  let M : MeasurableSpace (Ω × β) :=
    { MeasurableSet' := fun A => MeasurableSet[𝓖.prod inferInstance] (A ∩ N ×ˢ Set.univ)
      measurableSet_empty := by simp
      measurableSet_compl := fun A hA => by
        have : Aᶜ ∩ N ×ˢ (Set.univ : Set β) = (N ×ˢ Set.univ) \ (A ∩ N ×ˢ Set.univ) := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
        rw [this]
        exact hNu.diff hA
      measurableSet_iUnion := fun f hf => by
        rw [Set.iUnion_inter]
        exact MeasurableSet.iUnion hf }
  have hsub : ∀ A : Set Ω, MeasurableSet[m0] A → MeasurableSet[𝓖] (A ∩ N) := fun A hA =>
    hnull _ (hA.inter hN) (measure_mono_null Set.inter_subset_right hN0)
  have hle : (m0.prod (inferInstance : MeasurableSpace β)) ≤ M := by
    refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro A hA
      change MeasurableSet[𝓖.prod inferInstance] (Prod.fst ⁻¹' A ∩ N ×ˢ Set.univ)
      have : Prod.fst ⁻¹' A ∩ N ×ˢ (Set.univ : Set β) = (A ∩ N) ×ˢ Set.univ := by
        ext p; simp
      rw [this]
      letI : MeasurableSpace Ω := 𝓖
      exact (hsub A hA).prod MeasurableSet.univ
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro C hC
      change MeasurableSet[𝓖.prod inferInstance] (Prod.snd ⁻¹' C ∩ N ×ˢ Set.univ)
      have : Prod.snd ⁻¹' C ∩ N ×ˢ (Set.univ : Set β) = N ×ˢ C := by
        ext p; simp [and_comm]
      rw [this]
      letI : MeasurableSpace Ω := 𝓖
      exact (hnull N hN hN0).prod hC
  intro D hD
  rw [Set.indicator_preimage, Set.ite]
  refine MeasurableSet.union (hle _ (hF hD)) ?_
  by_cases h0 : (0 : E) ∈ D
  · have : (0 : Ω × β → E) ⁻¹' D = Set.univ := by ext; simp [h0]
    rw [this]
    exact MeasurableSet.univ.diff hNu
  · have : (0 : Ω × β → E) ⁻¹' D = ∅ := by ext; simp [h0]
    rw [this, Set.empty_sdiff]
    exact @MeasurableSet.empty (Ω × β) (𝓖.prod inferInstance)

end NullSets

section Strict

attribute [local instance] Classical.propDecidable

/-- `[0, T]` has a subset that is not Borel, for `T > 0`. -/
lemma exists_not_measurableSet_subset_Icc {T : ℝ} (hT : 0 < T) :
    ∃ A ⊆ Set.Icc (0 : ℝ) T, ¬MeasurableSet A := by
  by_contra! hall
  have hc : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
    have hcount : (⋃ a : ℚ, {Set.Iio (a : ℝ)}).Countable :=
      Set.countable_iUnion fun _ => Set.countable_singleton _
    have h1 := MeasurableSpace.cardinal_measurableSet_le_continuum
      (s := ⋃ a : ℚ, {Set.Iio (a : ℝ)})
      ((Cardinal.mk_le_aleph0_iff.2 hcount.to_subtype).trans Cardinal.aleph0_le_continuum)
    rw [← Real.borel_eq_generateFrom_Iio_rat] at h1
    convert h1 using 3
  have hinj : Function.Injective fun B : Set (Set.Icc (0 : ℝ) T) =>
      (⟨Subtype.val '' B, hall _ (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩ :
        {t : Set ℝ | MeasurableSet t}) := by
    intro B₁ B₂ h
    exact Subtype.val_injective.image_injective (congrArg Subtype.val h)
  have h2 := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set, Cardinal.mk_Icc_real hT] at h2
  exact (Cardinal.cantor 𝔠).not_ge (h2.trans hc)

/-- The generator `gen` with its diffusion replaced, at laws outside `𝒫₂`, by `1_A(s) M`. -/
def Generator.offP2 (gen : Generator Ω n m d) (A : Set ℝ) (M : Mat n d) : Generator Ω n m d :=
  { gen with
    σ := fun ω s θ μ => if μ ∈ P2 (Triple n m d) then gen.σ ω s θ μ else A.indicator (fun _ => M) s }

lemma Generator.offP2_σ_of_mem (gen : Generator Ω n m d) (A : Set ℝ) (M : Mat n d) {ω : Ω}
    {s : ℝ} {θ : Triple n m d} {μ : Measure (Triple n m d)} (hμ : μ ∈ P2 (Triple n m d)) :
    (gen.offP2 A M).σ ω s θ μ = gen.σ ω s θ μ := if_pos hμ

/-- Changing the diffusion at laws outside `𝒫₂` keeps `Generator.IsMeasurableLawσ` and
`Generator.IsAdapted`. -/
lemma Generator.IsMeasurableLawσ.offP2 {𝓕 : Filtration ℝ m0} {T : ℝ} {gen : Generator Ω n m d}
    (h : gen.IsMeasurableLawσ 𝓕 T) (A : Set ℝ) (M : Mat n d) :
    (gen.offP2 A M).IsMeasurableLawσ 𝓕 T := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have heq : (fun q : (Ω × Triple n m d) × P2Law n m d => (gen.offP2 A M).σ q.1.1 t q.1.2 q.2.1)
        = fun q => gen.σ q.1.1 t q.1.2 q.2.1 := by
      funext q; exact gen.offP2_σ_of_mem A M q.2.2
    rw [heq]; exact h.adapted t ht
  · have heq : (fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
        (Set.Icc 0 T).indicator (fun s => (gen.offP2 A M).σ q.1.1 s q.2.1 q.2.2.1) q.1.2)
        = fun q => (Set.Icc 0 T).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2.1) q.1.2 := by
      funext q
      congr 1
      funext s
      exact gen.offP2_σ_of_mem A M q.2.2.2
    rw [heq]; exact h.joint

lemma Generator.IsAdapted.offP2 {𝓕 : Filtration ℝ m0} {T : ℝ} {gen : Generator Ω n m d}
    (h : gen.IsAdapted 𝓕 T) (A : Set ℝ) (M : Mat n d) : (gen.offP2 A M).IsAdapted 𝓕 T := by
  refine ⟨h.b, fun t ht μ hμ => ?_, h.f, h.g⟩
  have heq : (fun p : Ω × Triple n m d => (gen.offP2 A M).σ p.1 t p.2 μ) =
      fun p => gen.σ p.1 t p.2 μ := by
    funext p; exact gen.offP2_σ_of_mem A M hμ
  rw [heq]; exact h.σ t ht μ hμ

/-- For a non-Borel `A ⊆ [0, T]` and `M ≠ 0`, the diffusion of `gen.offP2 A M` is not
progressively measurable. -/
theorem Generator.not_isProgressiveσ_offP2 [Nonempty Ω] {𝓕 : Filtration ℝ m0} {T : ℝ}
    (hT : 0 ≤ T) (gen : Generator Ω n m d) {A : Set ℝ} (hA : A ⊆ Set.Icc 0 T)
    (hAm : ¬MeasurableSet A) {M : Mat n d} (hM : M ≠ 0) :
    ¬(gen.offP2 A M).IsProgressiveσ 𝓕 T := by
  intro h
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have h0 : (0 : Measure (Triple n m d)) ∉ P2 (Triple n m d) := fun h0 => by
    have := h0.1.measure_univ
    simp at this
  have hφ : Measurable[inferInstance, ((𝓕 T).prod inferInstance).prod inferInstance]
      fun s : ℝ => ((ω₀, s), ((0 : Triple n m d), (0 : Measure (Triple n m d)))) :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  have hm := (h T ⟨hT, le_rfl⟩).comp hφ
  have heq : ((fun q : (Ω × ℝ) × (Triple n m d × Measure (Triple n m d)) =>
      (Set.Icc 0 T).indicator (fun s => (gen.offP2 A M).σ q.1.1 s q.2.1 q.2.2) q.1.2) ∘
      fun s : ℝ => ((ω₀, s), ((0 : Triple n m d), (0 : Measure (Triple n m d)))))
      = A.indicator fun _ => M := by
    funext s
    simp only [Function.comp, Generator.offP2, if_neg h0]
    by_cases hs : s ∈ Set.Icc 0 T
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h' => hs (hA h'))]
  rw [heq] at hm
  have hpre : (A.indicator fun _ => M) ⁻¹' {M} = A := by
    ext s
    by_cases hs : s ∈ A
    · simp [hs]
    · simp [hs, hM.symm]
  exact hAm (hpre ▸ hm (measurableSet_singleton M))

end Strict

section Progressive

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Along progressively measurable `X, Y, Z` whose laws lie in `𝒫₂` at every time of `[0, T]`,
a diffusion with `Generator.IsMeasurableLawσ` and the time modulus of (H.2) gives a progressively
measurable evaluated diffusion `s ↦ σ(s, Θ_s, ℙ_{Θ_s})`, which is an integrand of the Itô integral
when it is square integrable, when `𝓕_0` contains the measurable `P`-null sets. -/
theorem isItoIntegrand_σ_of_isMeasurableLawσ {𝓕 : Filtration ℝ m0}
    (hnull : ∀ s : Set Ω, MeasurableSet[m0] s → P s = 0 → MeasurableSet[𝓕 0] s)
    {T : ℝ} {gen : Generator Ω n m d} (hgen : gen.IsMeasurableLawσ 𝓕 T) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hX : ProgressiveOn 𝓕 T X) (hY : ProgressiveOn 𝓕 T Y)
    (hZ : ProgressiveOn 𝓕 T Z)
    (hP2 : ∀ s ∈ Set.Icc 0 T, law P (tripleProcess X Y Z s) ∈ P2 (Triple n m d))
    (hsq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P < ∞) :
    IsItoIntegrand P 𝓕 T fun s ω => gen.σ ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s)) := by
  obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hρ.ae)
  have hgood : ∀ ω, ω ∉ N → ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d),
        ‖gen.σ ω t θ μ - gen.σ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|) :=
    fun ω hω t ht s hs θ μ hμ => ((not_not.1 fun h => hω (hsubN h)) t ht s hs θ μ hμ).2.1
  have hprog : ProgressiveOn 𝓕 T fun s ω => gen.σ ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s)) := by
    intro t ht
    set Θt : Ω × ℝ → Triple n m d := fun p => Triple.mk
      ((Set.Icc 0 t).indicator (fun s => X s p.1) p.2)
      ((Set.Icc 0 t).indicator (fun s => Y s p.1) p.2)
      ((Set.Icc 0 t).indicator (fun s => Z s p.1) p.2) with hΘtdef
    have hΘt : Measurable[(𝓕 t).prod inferInstance] Θt :=
      Triple.continuous_mk.measurable.comp ((hX t ht).measurable.prodMk
        ((hY t ht).measurable.prodMk (hZ t ht).measurable))
    have hΘt0 : Measurable Θt := hΘt.mono (prod_le_prod_left' (𝓕.le t) _) le_rfl
    set ν : ℝ → Measure (Triple n m d) := fun s => law P fun ω => Θt (ω, s) with hνdef
    have hν : Measurable ν := measurable_law_section hΘt0
    have hΘs : ∀ s ∈ Set.Icc 0 t, (fun ω => Θt (ω, s)) = tripleProcess X Y Z s := by
      intro s hs
      funext ω
      simp only [hΘtdef, Set.indicator_of_mem hs, tripleProcess]
    have hνP2 : ∀ s, ν s ∈ P2 (Triple n m d) := by
      intro s
      by_cases hs : s ∈ Set.Icc 0 t
      · simp only [hνdef]
        rw [hΘs s hs]
        exact hP2 s ⟨hs.1, hs.2.trans ht.2⟩
      · have h0 : (fun ω => Θt (ω, s)) = fun _ => Triple.mk 0 0 0 := by
          funext ω
          simp only [hΘtdef, Set.indicator_of_notMem hs]
        simp only [hνdef]
        rw [h0]
        exact law_mem_P2 (memLp_const _)
    set νP : ℝ → P2Law n m d := fun s => ⟨ν s, hνP2 s⟩ with hνPdef
    have hνP : Measurable νP := hν.subtype_mk
    set G : Ω × ℝ → Mat n d := fun p =>
      (Set.Icc 0 t).indicator (fun s => gen.σ p.1 s (Θt (p.1, s)) (ν s)) p.2 with hGdef
    have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => gen.σ p.1 s
        (tripleProcess X Y Z s p.1) (law P (tripleProcess X Y Z s))) p.2) = G := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc 0 t
      · simp only [hGdef, Set.indicator_of_mem hp, hνdef]
        rw [hΘs p.2 hp, ← congrFun (hΘs p.2 hp) p.1]
      · simp only [hGdef, Set.indicator_of_notMem hp]
    -- joint measurability, used on the null set
    have hGm : Measurable G := by
      have hq : Measurable fun p : Ω × ℝ => (p, (Θt p, νP p.2)) :=
        measurable_id.prodMk (hΘt0.prodMk (hνP.comp measurable_snd))
      have h1 := hgen.joint.comp hq
      have hG' : G = (Prod.snd ⁻¹' Set.Icc (0 : ℝ) t).indicator
          ((fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
            (Set.Icc 0 T).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2.1) q.1.2) ∘
            fun p : Ω × ℝ => (p, (Θt p, νP p.2))) := by
        funext p
        by_cases hp : p.2 ∈ Set.Icc 0 t
        · have hpT : p.2 ∈ Set.Icc 0 T := ⟨hp.1, hp.2.trans ht.2⟩
          have hp' : p ∈ Prod.snd ⁻¹' Set.Icc (0 : ℝ) t := hp
          simp only [hGdef, Function.comp, Set.indicator_of_mem hp, Set.indicator_of_mem hpT,
            Set.indicator_of_mem hp', hνPdef, Prod.mk.eta]
        · have hp' : p ∉ Prod.snd ⁻¹' Set.Icc (0 : ℝ) t := hp
          simp only [hGdef, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
      rw [hG']
      exact h1.indicator (measurable_snd measurableSet_Icc)
    -- dyadic times below `t`, used off the null set
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono ht.1 _ (hnull N hNm hN0)
    set c : ℕ → ℤ → ℝ := fun k j => max 0 (min ((j : ℝ) / 2 ^ k) t) with hcdef
    have hc : ∀ k j, c k j ∈ Set.Icc 0 t := fun k j =>
      ⟨le_max_left _ _, max_le ht.1 (min_le_right _ _)⟩
    have hcT : ∀ k j, c k j ∈ Set.Icc 0 T := fun k j => ⟨(hc k j).1, (hc k j).2.trans ht.2⟩
    have hslice : ∀ k j, Measurable[(𝓕 t).prod inferInstance] fun p : Ω × ℝ =>
        gen.σ p.1 (c k j) (Θt p) (ν p.2) := by
      intro k j
      have h1 := (hgen.adapted (c k j) (hcT k j)).mono
        (prod_le_prod_left' (prod_le_prod_left' (𝓕.mono (hc k j).2) _) _) le_rfl
      have hq : Measurable[(𝓕 t).prod inferInstance,
          ((𝓕 t).prod inferInstance).prod inferInstance]
          fun p : Ω × ℝ => ((p.1, Θt p), νP p.2) :=
        (measurable_fst.prodMk hΘt).prodMk (hνP.comp measurable_snd)
      exact h1.comp hq
    set A : ℕ → Ω × ℝ → Mat n d := fun k => (Nᶜ ×ˢ Set.Icc (0 : ℝ) t).indicator
      (fun q => gen.σ q.1 (c k ⌈(2 : ℝ) ^ k * q.2⌉) (Θt q) (ν q.2)) with hAdef
    have hA : ∀ k, Measurable[(𝓕 t).prod inferInstance] (A k) := by
      intro k
      letI : MeasurableSpace Ω := 𝓕 t
      have hΦ : Measurable fun q : (Ω × ℝ) × ℤ =>
          gen.σ q.1.1 (c k q.2) (Θt q.1) (ν q.1.2) :=
        measurable_from_prod_countable_left fun j => hslice k j
      have h1 : Measurable fun q : Ω × ℝ =>
          gen.σ q.1 (c k ⌈(2 : ℝ) ^ k * q.2⌉) (Θt q) (ν q.2) :=
        hΦ.comp (measurable_id.prodMk
          (Int.measurable_ceil.comp (measurable_const.mul measurable_snd)))
      exact h1.indicator (hNt.compl.prod measurableSet_Icc)
    have hlim : ∀ p : Ω × ℝ, Tendsto (fun k => A k p) atTop
        (𝓝 ((N ×ˢ (Set.univ : Set ℝ))ᶜ.indicator G p)) := by
      rintro ⟨ω, s⟩
      by_cases hω : ω ∈ N
      · have h1 : ∀ k, A k (ω, s) = 0 := fun k =>
          Set.indicator_of_notMem (fun h => h.1 hω) _
        have h2 : (N ×ˢ (Set.univ : Set ℝ))ᶜ.indicator G (ω, s) = 0 :=
          Set.indicator_of_notMem (by simp [hω]) _
        simp only [h1, h2]
        exact tendsto_const_nhds
      · have hmem' : (ω, s) ∈ (N ×ˢ (Set.univ : Set ℝ))ᶜ := fun h => hω h.1
        rw [Set.indicator_of_mem hmem']
        by_cases hs : s ∈ Set.Icc 0 t
        · have hmem : (ω, s) ∈ Nᶜ ×ˢ Set.Icc (0 : ℝ) t := ⟨hω, hs⟩
          simp only [hAdef, Set.indicator_of_mem hmem, hGdef, Set.indicator_of_mem hs]
          have hceil : ∀ k : ℕ, c k ⌈(2 : ℝ) ^ k * s⌉ =
              LevyStochCalc.Probability.dyadicCeil k t s := by
            intro k
            have h0 : 0 ≤ LevyStochCalc.Probability.dyadicCeil k t s :=
              hs.1.trans (LevyStochCalc.Probability.le_dyadicCeil k hs.2)
            simp only [hcdef, LevyStochCalc.Probability.dyadicCeil] at h0 ⊢
            exact max_eq_right h0
          simp only [hceil]
          rw [tendsto_iff_edist_tendsto_0]
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hdT : ∀ k, LevyStochCalc.Probability.dyadicCeil k t s ∈ Set.Icc 0 T := fun k =>
            ⟨hs.1.trans (LevyStochCalc.Probability.le_dyadicCeil k hs.2),
              (LevyStochCalc.Probability.dyadicCeil_le k t s).trans ht.2⟩
          have hbound : ∀ k, edist (gen.σ ω (LevyStochCalc.Probability.dyadicCeil k t s)
              (Θt (ω, s)) (ν s)) (gen.σ ω s (Θt (ω, s)) (ν s))
              ≤ ρ (ENNReal.ofReal |LevyStochCalc.Probability.dyadicCeil k t s - s|) := by
            intro k
            rw [edist_eq_enorm_sub]
            exact hgood ω hω _ (hdT k) s hsT _ _ (hνP2 s)
          have hr : Tendsto (fun k : ℕ =>
              ρ (ENNReal.ofReal |LevyStochCalc.Probability.dyadicCeil k t s - s|))
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun k => LevyStochCalc.Probability.dyadicCeil k t s - s)
                atTop (𝓝 0) := by
              simpa using (LevyStochCalc.Probability.tendsto_dyadicCeil hs.2).sub_const s
            have h2 : Tendsto (fun k =>
                ENNReal.ofReal |LevyStochCalc.Probability.dyadicCeil k t s - s|)
                atTop (𝓝 0) := by
              have := ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto 0).comp h1
              simpa [Function.comp_def] using this
            have h3 := hρ.continuousAt_zero.tendsto.comp h2
            rwa [hρ.map_zero] at h3
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
            (fun _ => zero_le) hbound
        · have hnm : (ω, s) ∉ Nᶜ ×ˢ Set.Icc (0 : ℝ) t := fun h => hs h.2
          simp only [hAdef, Set.indicator_of_notMem hnm, hGdef, Set.indicator_of_notMem hs]
          exact tendsto_const_nhds
    have hpart2 : Measurable[(𝓕 t).prod inferInstance]
        ((N ×ˢ (Set.univ : Set ℝ))ᶜ.indicator G) := by
      letI : MeasurableSpace Ω := 𝓕 t
      exact measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.2 hlim)
    have hpart1 : Measurable[(𝓕 t).prod inferInstance]
        ((N ×ˢ (Set.univ : Set ℝ)).indicator G) :=
      measurable_indicator_null_prod (fun s hs h0 => 𝓕.mono ht.1 _ (hnull s hs h0)) hNm hN0 hGm
    have hsum : G = (N ×ˢ (Set.univ : Set ℝ)).indicator G
        + (N ×ˢ (Set.univ : Set ℝ))ᶜ.indicator G :=
      (Set.indicator_self_add_compl _ G).symm
    rw [heq, hsum]
    letI : MeasurableSpace Ω := 𝓕 t
    exact (hpart1.add hpart2).stronglyMeasurable
  refine ⟨?_, hprog, hsq⟩
  by_cases hT : 0 ≤ T
  · exact ((hprog T ⟨hT, le_rfl⟩).measurable).mono
      (sup_le_sup_right (MeasurableSpace.comap_mono (𝓕.le T)) _) le_rfl
  · have h0 : (fun p : Ω × ℝ => extendByZero T (fun s ω => gen.σ ω s
        (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) p.2 p.1) = fun _ => 0 := by
      funext p
      have : p.2 ∉ Set.Icc 0 T := fun h => hT (h.1.trans h.2)
      simp only [extendByZero, Set.indicator_of_notMem this]
    rw [h0]
    exact measurable_const

end Progressive

end MVFBSDE
