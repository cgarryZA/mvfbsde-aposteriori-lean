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
  `Generator.exists_isMeasurableLawσ_not_isProgressiveσ`.
* `SolvesMVFBSDEM2.memLp_X_Y`: under (H.1) and (H.2), `X_t, Y_t ∈ L²` at every `t ∈ [0, T]`.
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

/-- The product σ-algebra is monotone in its first factor. -/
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
    σ := fun ω s θ μ =>
      if μ ∈ P2 (Triple n m d) then gen.σ ω s θ μ else A.indicator (fun _ => M) s }

/-- At laws in `𝒫₂`, the diffusion of `gen.offP2 A M` is that of `gen`. -/
lemma Generator.offP2_σ_of_mem (gen : Generator Ω n m d) (A : Set ℝ) (M : Mat n d) {ω : Ω}
    {s : ℝ} {θ : Triple n m d} {μ : Measure (Triple n m d)} (hμ : μ ∈ P2 (Triple n m d)) :
    (gen.offP2 A M).σ ω s θ μ = gen.σ ω s θ μ := if_pos hμ

/-- Changing the diffusion at laws outside `𝒫₂` keeps `Generator.IsMeasurableLawσ`. -/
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

/-- Changing the diffusion at laws outside `𝒫₂` keeps `Generator.IsAdapted`. -/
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

/-- `Generator.IsMeasurableLawσ` is strictly weaker than `Generator.IsProgressiveσ`: for `T > 0`
and `n, d > 0`, every generator with `Generator.IsMeasurableLawσ` agrees, in its drift, driver,
terminal function and in its diffusion at every law in `𝒫₂`, with a generator that has
`Generator.IsMeasurableLawσ` and not `Generator.IsProgressiveσ`. -/
theorem Generator.exists_isMeasurableLawσ_not_isProgressiveσ [Nonempty Ω]
    {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 < T) (hn : 0 < n) (hd : 0 < d)
    {gen : Generator Ω n m d} (hgen : gen.IsMeasurableLawσ 𝓕 T) :
    ∃ gen' : Generator Ω n m d, gen'.b = gen.b ∧ gen'.f = gen.f ∧ gen'.g = gen.g ∧
      (∀ ω s θ, ∀ μ ∈ P2 (Triple n m d), gen'.σ ω s θ μ = gen.σ ω s θ μ) ∧
      gen'.IsMeasurableLawσ 𝓕 T ∧ ¬gen'.IsProgressiveσ 𝓕 T := by
  obtain ⟨A, hA, hAm⟩ := exists_not_measurableSet_subset_Icc hT
  set i : Fin n × Fin d := (⟨0, hn⟩, ⟨0, hd⟩)
  set M : Mat n d := EuclideanSpace.single i 1
  have hM : M ≠ 0 := by
    intro h
    have := congrArg (fun v : Mat n d => v i) h
    simp [M] at this
  exact ⟨gen.offP2 A M, rfl, rfl, rfl, fun ω s θ μ hμ => gen.offP2_σ_of_mem A M hμ,
    hgen.offP2 A M, gen.not_isProgressiveσ_offP2 hT.le hA hAm hM⟩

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

section Transfer

open MVFBSDE.ItoStep MVFBSDE.PathReg

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Itô integral at a time of `[0, T]` is square integrable. -/
lemma BrownianSetting.memLp_itoIntegral (S : BrownianSetting P d) {T : ℝ} {k : ℕ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : MemLp (S.itoIntegral hH t) 2 P := by
  have h1 := meanSq_itoIntegral_sub_le S hH le_rfl ht.1 ht.2
  have heq : (fun ω => S.itoIntegral hH t ω - S.itoIntegral hH 0 ω) =ᵐ[P] S.itoIntegral hH t := by
    filter_upwards [itoIntegral_zero_ae S hH] with ω hω
    simp [hω]
  refine memLp_of_meanSq_lt_top (measurable_itoIntegral S hH t).aestronglyMeasurable ?_
  rw [← meanSq_congr_ae heq]
  refine h1.trans_lt (ENNReal.mul_lt_top (by simp) ?_)
  exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
    (Set.Icc_subset_Icc le_rfl ht.2)) hH.sq_integrable

/-- Under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) in the paper's class,
`𝔼 ∫_0^T |b(s, Θ_s, ℙ_{Θ_s})|² ds` and `𝔼 ∫_0^T |f(s, Θ_s, ℙ_{Θ_s})|² ds` are finite. -/
lemma SolvesMVFBSDEM2.lintegral_drift_driver_lt_top {S : BrownianSetting P d} {T : ℝ}
    (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) {X : ℝ → Ω → Vec n}
    {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    (∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P < ∞) ∧
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.f ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P < ∞ := by
  set 𝓕 := S.filtration with h𝓕
  have hL : 0 ≤ L := hH.lipschitz.nonneg
  obtain ⟨Z₁, hZ₁, hZ₁ae'⟩ := h.Z_mem.exists_isItoIntegrand_ae_eq
  have hZ₁ae : AeEqOn P T Z₁ Z := hZ₁ae'
  have hgb : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) := by
    filter_upwards [hρ.ae, hH.lipschitz.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).1, fun t ht => (hl.1 t ht).1⟩
  have hgf : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) := by
    filter_upwards [hρ.ae, hH.lipschitz.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.2, fun t ht => (hl.1 t ht).2.2⟩
  obtain ⟨rb, hrb, βb, hβbm, hβbi, hbb⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgb
    (fun t ht => (hH.integrable.coeff.b t ht).1.mono (𝓕.le t))
    (fun t ht => (hH.integrable.coeff.b t ht).2)
  obtain ⟨rf, hrf, βf, hβfm, hβfi, hbf⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgf
    (fun t ht => (hH.integrable.coeff.f t ht).1.mono (𝓕.le t))
    (fun t ht => (hH.integrable.coeff.f t ht).2)
  have hΘn := (lintegral_tripleExt_lt_top h.X_mem h.Y_mem hZ₁).ne
  have hb1 := lintegral_coeff_sq_le hbb hβbm h.X_mem h.Y_mem hZ₁ le_rfl le_rfl
  have hf1 := lintegral_coeff_sq_le hbf hβfm h.X_mem h.Y_mem hZ₁ le_rfl le_rfl
  have hbe := hZ₁ae.coeff (X := X) (Y := Y) gen.b h.Z_mem.measurable hZ₁.measurable
  have hfe := hZ₁ae.coeff (X := X) (Y := Y) gen.f h.Z_mem.measurable hZ₁.measurable
  have hcongr : ∀ {F : Type _} [NormedAddCommGroup F] {U V : ℝ → Ω → F}, AeEqOn P T U V →
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P := fun hUV =>
    lintegral_congr_ae (hUV.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
      simp only [hs]))
  have hrb' := hrb.ne
  have hrf' := hrf.ne
  have hβbi' := hβbi.ne
  have hβfi' := hβfi.ne
  refine ⟨?_, ?_⟩
  · rw [hcongr hbe]
    refine hb1.trans_lt (lt_top_iff_ne_top.2 ?_)
    finiteness
  · rw [hcongr hfe]
    refine hf1.trans_lt (lt_top_iff_ne_top.2 ?_)
    finiteness

/-- Under (H.1) and (H.2), for a solution `(X, Y, Z)` of (1.1) in the paper's class, `X_t` and
`Y_t` are square integrable at every `t ∈ [0, T]`. -/
lemma SolvesMVFBSDEM2.memLp_X_Y {S : BrownianSetting P d} {T : ℝ}
    (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) {X : ℝ → Ω → Vec n}
    {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    (∀ t ∈ Set.Icc 0 T, MemLp (X t) 2 P) ∧ ∀ t ∈ Set.Icc 0 T, MemLp (Y t) 2 P := by
  set 𝓕 := S.filtration with h𝓕
  have hL : 0 ≤ L := hH.lipschitz.nonneg
  obtain ⟨hbint, hfint⟩ := h.lintegral_drift_driver_lt_top hT hH hρ
  have hspecσ := h.σ_mem.exists_isItoIntegrand_ae_eq.choose_spec
  have hspecZ := h.Z_mem.exists_isItoIntegrand_ae_eq.choose_spec
  have hIσ : ∀ t, S.itoIntegralM2 h.σ_mem t = S.itoIntegral hspecσ.1 t := fun t => rfl
  have hIZ : ∀ t, S.itoIntegralM2 h.Z_mem t = S.itoIntegral hspecZ.1 t := fun t => rfl
  have hξ : MemLp ξ₀ 2 P := hH.integrable.init.2
  have hξm : AEStronglyMeasurable ξ₀ P := hξ.1
  have hX2 : ∀ t ∈ Set.Icc 0 T, MemLp (X t) 2 P := by
    intro t ht
    set D : Ω → Vec n := fun ω => ∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s)) with hDdef
    have hI2 := S.memLp_itoIntegral hspecσ.1 ht
    have hDae : D =ᵐ[P] fun ω => X t ω - ξ₀ ω - S.itoIntegral hspecσ.1 t ω := by
      filter_upwards [h.forward t ht] with ω hω
      rw [hω, hIσ]
      simp only [hDdef]
      abel
    have hDm : AEStronglyMeasurable D P :=
      ((((h.X_mem.adapted t ht).mono (𝓕.le t)).aestronglyMeasurable.sub hξm).sub
        hI2.1).congr hDae.symm
    have hDsq : meanSq P D < ∞ := by
      refine (meanSq_setIntegral_le (a := 0) (b := t) h.b_integrable le_rfl ht.2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
        (Set.Icc_subset_Icc le_rfl ht.2)) hbint
    have hD2 : MemLp D 2 P := memLp_of_meanSq_lt_top hDm hDsq
    refine ((hξ.add hD2).add hI2).ae_eq ?_
    filter_upwards [h.forward t ht] with ω hω
    rw [hω, hIσ]
    rfl
  refine ⟨hX2, fun t ht => ?_⟩
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hXT := hX2 T hTI
  have hν : law P (X T) ∈ P2 (Vec n) := law_mem_P2 hXT
  set w : ℝ := (wasserstein2 (law P (X T)) (Measure.dirac 0)).toReal with hw
  set gT : Ω → Vec m := fun ω => gen.g ω (X T ω) (law P (X T)) with hgTdef
  have hgTm : AEStronglyMeasurable gT P := by
    have h1 := hH.measurable.g _ hν
    exact (h1.comp (measurable_id.prodMk
      ((h.X_mem.adapted T hTI).mono (𝓕.le T)).measurable)).aestronglyMeasurable
  have hg0 : MemLp (fun ω => gen.g ω 0 (Measure.dirac 0)) 2 P := hH.integrable.coeff.g.2
  have hgT2 : MemLp gT 2 P := by
    refine (hg0.norm.add ((hXT.norm.add (memLp_const w)).const_mul L)).of_le hgTm ?_
    filter_upwards [hH.lipschitz.ae] with ω hω
    have hlip := hω.2 (X T ω) 0 (law P (X T)) hν (Measure.dirac 0) dirac_zero_mem_P2
    have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
    have hpos : 0 ≤ ‖gen.g ω 0 (Measure.dirac 0)‖ + L * (‖X T ω‖ + w) := by positivity
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hpos]
    calc ‖gT ω‖ = ‖(gT ω - gen.g ω 0 (Measure.dirac 0)) + gen.g ω 0 (Measure.dirac 0)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖gT ω - gen.g ω 0 (Measure.dirac 0)‖ + ‖gen.g ω 0 (Measure.dirac 0)‖ :=
          norm_add_le _ _
      _ ≤ L * (‖X T ω - 0‖ + w) + ‖gen.g ω 0 (Measure.dirac 0)‖ := by gcongr
      _ = ‖gen.g ω 0 (Measure.dirac 0)‖ + L * (‖X T ω‖ + w) := by rw [sub_zero]; ring
  set F : Ω → Vec m := fun ω => ∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω)
    (law P (tripleProcess X Y Z s)) with hFdef
  have hIT := S.memLp_itoIntegral hspecZ.1 hTI
  have hIt := S.memLp_itoIntegral hspecZ.1 ht
  have hFae : F =ᵐ[P] fun ω => Y t ω - gT ω
      + (S.itoIntegral hspecZ.1 T ω - S.itoIntegral hspecZ.1 t ω) := by
    filter_upwards [h.backward t ht] with ω hω
    rw [hω, hIZ, hIZ]
    simp only [hFdef, hgTdef]
    abel
  have hFm : AEStronglyMeasurable F P :=
    ((((h.Y_mem.adapted t ht).mono (𝓕.le t)).aestronglyMeasurable.sub hgTm).add
      (hIT.1.sub hIt.1)).congr hFae.symm
  have hFsq : meanSq P F < ∞ := by
    refine (meanSq_setIntegral_le (a := t) (b := T) h.f_integrable ht.1 le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc ht.1 le_rfl)) hfint
  have hF2 : MemLp F 2 P := memLp_of_meanSq_lt_top hFm hFsq
  refine ((hgT2.add hF2).sub (hIT.sub hIt)).ae_eq ?_
  filter_upwards [h.backward t ht] with ω hω
  rw [hω, hIZ, hIZ]
  rfl

/-- A solution `(X, Y, Z)` of (1.1) in the paper's class, under (H.1), (H.2) and
`Generator.IsMeasurableLawσ`, has modifications `X'` of `X` and `Y'` of `Y` on `[0, T]` and a
version `Z'` of `Z` (equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`) such that
`(X', Y', Z')` solves `SolvesMVFBSDE`. -/
theorem SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE_of_isMeasurableLawσ
    {S : BrownianSetting P d} {T : ℝ} (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hgen : gen.IsMeasurableLawσ S.filtration T)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      (∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      AeEqOn P T Z' Z ∧ SolvesMVFBSDE S T ξ₀ gen X' Y' Z' := by
  have hT0 := hT.le
  obtain ⟨hX2, hY2⟩ := h.memLp_X_Y hT hH hρ
  obtain ⟨X', hX'ad, hX'rc, hX'ae⟩ := h.exists_rightCont_X hT0
  obtain ⟨Y', hY'ad, hY'rc, hY'ae⟩ := h.exists_rightCont_Y hT0
  obtain ⟨Z₁, hZ₁, hZ₁ae'⟩ := h.Z_mem.exists_isItoIntegrand_ae_eq
  have hZ₁ae : AeEqOn P T Z₁ Z := hZ₁ae'
  -- `Z₁` set to zero at the times where it is not square integrable
  set Gs : Set ℝ := {s | ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P < ∞} with hGsdef
  have hmeasG : Measurable fun s => ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P :=
    (hZ₁.measurable.enorm.pow_const 2).lintegral_prod_left'
  have hGs : MeasurableSet Gs := measurableSet_lt hmeasG measurable_const
  have hGae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), s ∈ Gs := by
    have hint := lintegral_meanSq_lt_top' (P := P) hZ₁.measurable hZ₁.sq_integrable
    have heq : ∀ s ∈ Set.Icc 0 T, meanSq P (Z₁ s) = ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P := by
      intro s hs; simp [meanSq, extendByZero, Set.indicator_of_mem hs]
    have hint' : ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖extendByZero T Z₁ s ω‖ₑ ^ 2 ∂P < ∞ := by
      rwa [← setLIntegral_congr_fun measurableSet_Icc heq]
    filter_upwards [ae_lt_top hmeasG hint'.ne] with s hs using hs
  set Z' : ℝ → Ω → Mat m d := fun s ω => Gs.indicator (fun s => Z₁ s ω) s with hZ'def
  have hZ' : IsItoIntegrand P S.filtration T Z' := by
    refine ⟨?_, fun t ht => ?_, ?_⟩
    · have heq : (fun p : Ω × ℝ => extendByZero T Z' p.2 p.1) =
          (Prod.snd ⁻¹' Gs).indicator fun p : Ω × ℝ => extendByZero T Z₁ p.2 p.1 := by
        funext p
        by_cases h1 : p.2 ∈ Set.Icc 0 T <;> by_cases h2 : p.2 ∈ Gs <;>
          simp [extendByZero, hZ'def, h1, h2]
      rw [heq]
      exact hZ₁.measurable.indicator (measurable_snd hGs)
    · have heq : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => Z' s p.1) p.2) =
          (Prod.snd ⁻¹' Gs).indicator
            fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => Z₁ s p.1) p.2 := by
        funext p
        by_cases h1 : p.2 ∈ Set.Icc 0 t <;> by_cases h2 : p.2 ∈ Gs <;>
          simp [hZ'def, h1, h2]
      rw [heq]
      letI : MeasurableSpace Ω := S.filtration t
      exact (hZ₁.progressive t ht).indicator (measurable_snd hGs)
    · refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => ?_) hZ₁.sq_integrable
      by_cases h2 : s ∈ Gs
      · simp [hZ'def, h2]
      · simp [hZ'def, h2]
  have hZae : AeEqOn P T Z' Z := by
    filter_upwards [hZ₁ae] with ω hω
    filter_upwards [hω, hGae] with s h1 h2
    simp only [hZ'def, Set.indicator_of_mem h2, h1]
  have hZ'2 : ∀ s ∈ Set.Icc 0 T, MemLp (Z' s) 2 P := by
    intro s hs
    by_cases h2 : s ∈ Gs
    · have heq : Z' s = fun ω => extendByZero T Z₁ s ω := by
        funext ω; simp [hZ'def, extendByZero, Set.indicator_of_mem h2, Set.indicator_of_mem hs]
      rw [heq]
      exact memLp_of_meanSq_lt_top
        (hZ₁.measurable.comp measurable_prodMk_right).aestronglyMeasurable h2
    · have heq : Z' s = fun _ => 0 := by
        funext ω; simp [hZ'def, Set.indicator_of_notMem h2]
      rw [heq]
      exact memLp_const 0
  -- the modified triple
  have hXp : ProgressiveOn S.filtration T X' :=
    progressiveOn_of_rightContinuous hX'ad fun ω t ht => hX'rc ω t ht.1
  have hYp : ProgressiveOn S.filtration T Y' :=
    progressiveOn_of_rightContinuous hY'ad fun ω t ht => hY'rc ω t ht.1
  have hXm := hXp.measurable_extendByZero hT0
  have hYm := hYp.measurable_extendByZero hT0
  have hXe : AeEqOn P T X' X := aeEqOn_of_forall_ae_eq hXm h.X_mem.measurable hX'ae
  have hYe : AeEqOn P T Y' Y := aeEqOn_of_forall_ae_eq hYm h.Y_mem.measurable hY'ae
  have hP2 : ∀ s ∈ Set.Icc 0 T, law P (tripleProcess X' Y' Z' s) ∈ P2 (Triple n m d) :=
    fun s hs => law_mem_P2 (memLp_tripleMk ((hX2 s hs).ae_eq (hX'ae s hs).symm)
      ((hY2 s hs).ae_eq (hY'ae s hs).symm) (hZ'2 s hs))
  have hlaw := law_tripleProcess_ae_eq hX'ae hY'ae h.Z_mem.measurable hZ'.measurable hZae
  have hb := AeEqOn.coeff₃ gen.b hXe hYe hZae hlaw
  have hσ := AeEqOn.coeff₃ gen.σ hXe hYe hZae hlaw
  have hf := AeEqOn.coeff₃ gen.f hXe hYe hZae hlaw
  have hsqX : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X' s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X' s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖X s ω‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hXe.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := h.X_mem.sq_integrable
  have hsqY : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y' s ω‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y' s ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Y s ω‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hYe.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := h.Y_mem.sq_integrable
  have hsqσ : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X' Y' Z' s ω)
      (law P (tripleProcess X' Y' Z' s))‖ₑ ^ 2 ∂volume ∂P < ∞ := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X' Y' Z' s ω)
          (law P (tripleProcess X' Y' Z' s))‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X Y Z s ω)
          (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P :=
          lintegral_congr_ae (hσ.mono fun ω hω => lintegral_congr_ae (hω.mono fun s hs => by
            simp only [hs]))
      _ < ∞ := h.σ_mem.sq_integrable
  have hσ' := isItoIntegrand_σ_of_isMeasurableLawσ
    (fun s hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hgen hρ hXp hYp
    hZ'.progressive hP2 hsqσ
  have hXT : X' T =ᵐ[P] X T := hX'ae T ⟨hT0, le_rfl⟩
  have hlawT : law P (X' T) = law P (X T) := Measure.map_congr hXT
  refine ⟨X', Y', Z', hX'ae, hY'ae, hZae, ⟨⟨hX'ad, hXm, hsqX⟩, ⟨hY'ad, hYm, hsqY⟩, hZ', hσ',
    ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · filter_upwards [h.b_integrable, hb] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [h.f_integrable, hf] with ω h1 h2
    exact h1.congr (h2.mono fun s hs => hs.symm)
  · filter_upwards [hX'ae t ht, h.forward t ht, S.itoIntegralM2_ae_eq h.σ_mem hσ' hσ ht, hb]
      with ω h0 h1 h2 h3
    rw [h0, h1, h2, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc le_rfl ht.2) h3)]
  · have hTI : T ∈ Set.Icc 0 T := ⟨hT0, le_rfl⟩
    filter_upwards [hY'ae t ht, h.backward t ht, S.itoIntegralM2_ae_eq h.Z_mem hZ' hZae ht,
      S.itoIntegralM2_ae_eq h.Z_mem hZ' hZae hTI, hf, hXT] with ω h0 h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, hlawT, h5, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc ht.1 le_rfl) h4)]

end Transfer

namespace PaperSpec

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients, as
`time_error_adapted` states it, holds for every solution of (1.1) in the paper's class, for
generators with `Generator.IsMeasurableLawσ`. -/
theorem time_error_adapted.of_solvesMVFBSDEM2_isMeasurableLawσ (H : time_error_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsMeasurableLawσ S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hgen ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hX, hY, hZ, hsol'⟩ :=
    hsol.exists_modification_solvesMVFBSDE_of_isMeasurableLawσ hT hH1 hρ hgen
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 u hu => ?_⟩
  have := hN N h1 h2 u hu
  rwa [errGrid_congr_modification _ hT.le h1 hX hY, errGrid_congr _ hT.le hZ,
    pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ] at this

/-- The corrected Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, as
`a_posterior_conts_errGrid_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators with `Generator.IsMeasurableLawσ`. -/
theorem a_posterior_conts_errGrid_adapted.of_solvesMVFBSDEM2_isMeasurableLawσ
    (H : a_posterior_conts_errGrid_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsMeasurableLawσ S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hgen ρ hρ X Y Z hsol
  obtain ⟨X', Y', Z', hX, hY, hZ, hsol'⟩ :=
    hsol.exists_modification_solvesMVFBSDE_of_isMeasurableLawσ hT hH1 hρ hgen
  obtain ⟨C, hC, N₀, hN⟩ := H n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1 hAd ρ hρ X' Y'
    Z' hsol'
  refine ⟨C, hC, N₀, fun N h1 h2 Xh Yh Zh hin => ?_⟩
  have := hN N h1 h2 Xh Yh Zh hin
  rwa [errGrid_congr_modification _ hT.le h1 hX hY, errGrid_congr _ hT.le hZ,
    pathRegularity_congr_modification _ hT.le hX hY, pathRegularity_congr _ hT.le hZ] at this

end PaperSpec

end MVFBSDE
