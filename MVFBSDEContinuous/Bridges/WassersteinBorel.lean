/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.LawMeasurability
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Borel σ-algebra of the 2-Wasserstein distance

The paper equips `𝒫₂` with the Borel σ-algebra of the metric `𝒲₂` (notation paragraph of
arXiv v3). This file shows that `𝒲₂` is an extended pseudo-metric on `𝒫₂(ℝ^ι)`, that its Borel
σ-algebra is contained in the evaluation σ-algebra `𝒢` (the σ-algebra induced by the maps
`μ ↦ μ(A)`), and hence that measurability of the diffusion for the paper's σ-algebra on `𝒫₂`
implies the measurability for `𝒢` used in `Generator.IsJointlyMeasurableLawσ`.

* `wasserstein2_comm`, `wasserstein2_triangle`: symmetry and the triangle inequality of `𝒲₂`,
  the latter by gluing two couplings along their common marginal.
* `measurable_wasserstein2_toReal`: for fixed `ν ∈ 𝒫₂`, `μ ↦ 𝒲₂(ν, μ)` is `𝒢`-measurable.
* `w2PseudoEMetricSpace`, `w2Topology`, `w2Borel`: `𝒲₂` as an extended pseudo-metric on
  `𝒫₂(ℝ^ι)`, its topology and its Borel σ-algebra (definitions, not instances).
* `w2Borel_le`: the Borel σ-algebra of `𝒲₂` is contained in `𝒢`.
* `Generator.IsJointlyMeasurableLawσW2` and the transfer
  `Generator.isMeasurableLawσ_of_isAdapted_w2`, with the transfer theorem and its two
  corollaries of `LawMeasurability` restated under it.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE

section Metric

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
/-- The image of a coupling of `μ` and `ν` under the swap of coordinates is a coupling of `ν`
and `μ`. -/
lemma map_swap_mem_couplings {μ ν : Measure E} {π : Measure (E × E)} (h : π ∈ couplings μ ν) :
    π.map Prod.swap ∈ couplings ν μ := by
  obtain ⟨hp, h1, h2⟩ := h
  refine ⟨Measure.isProbabilityMeasure_map measurable_swap.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]; exact h2
  · rw [Measure.map_map measurable_snd measurable_swap]; exact h1

/-- The transport cost is invariant under the swap of coordinates. -/
lemma lintegral_map_swap_cost (π : Measure (E × E)) :
    ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂(π.map Prod.swap) = ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π := by
  rw [lintegral_map (by fun_prop) measurable_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  congr 1
  funext p
  rw [enorm_sub_rev]

/-- `𝒲₂(ν, μ) ≤ 𝒲₂(μ, ν)`. -/
lemma wasserstein2_le_swap (μ ν : Measure E) : wasserstein2 ν μ ≤ wasserstein2 μ ν :=
  le_iInf₂ fun π hπ => (iInf₂_le _ (map_swap_mem_couplings hπ)).trans
    (by rw [lintegral_map_swap_cost])

/-- The 2-Wasserstein distance is symmetric. -/
lemma wasserstein2_comm (μ ν : Measure E) : wasserstein2 μ ν = wasserstein2 ν μ :=
  le_antisymm (wasserstein2_le_swap ν μ) (wasserstein2_le_swap μ ν)

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
/-- The marginal on the first two coordinates of `ν ⊗ (κ₁ × κ₂)` is `ν ⊗ κ₁`. -/
lemma map_compProd_prod_fst (ν : Measure E) [IsProbabilityMeasure ν] (κ₁ κ₂ : Kernel E E)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    (ν ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun p => (p.1, p.2.1)) = ν ⊗ₘ κ₁ := by
  have hm : Measurable fun p : E × E × E => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y => ?_
  have : Prod.mk y ⁻¹' ((fun p : E × E × E => (p.1, p.2.1)) ⁻¹' s) =
      (Prod.mk y ⁻¹' s) ×ˢ (Set.univ : Set E) := by
    ext q; simp
  rw [this, Kernel.prod_apply_prod, measure_univ, mul_one]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
/-- The marginal on the first and third coordinates of `ν ⊗ (κ₁ × κ₂)` is `ν ⊗ κ₂`. -/
lemma map_compProd_prod_snd (ν : Measure E) [IsProbabilityMeasure ν] (κ₁ κ₂ : Kernel E E)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    (ν ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun p => (p.1, p.2.2)) = ν ⊗ₘ κ₂ := by
  have hm : Measurable fun p : E × E × E => (p.1, p.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y => ?_
  have : Prod.mk y ⁻¹' ((fun p : E × E × E => (p.1, p.2.2)) ⁻¹' s) =
      (Set.univ : Set E) ×ˢ (Prod.mk y ⁻¹' s) := by
    ext q; simp
  rw [this, Kernel.prod_apply_prod, measure_univ, one_mul]

variable [StandardBorelSpace E]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The gluing lemma: two couplings `π₁ ∈ Π(μ, ν)` and `π₂ ∈ Π(ν, ρ)` are the marginals of one
probability measure on `E × E × E`, whose points are written `(y, x, z)`. -/
lemma exists_glue {μ ν ρ : Measure E} {π₁ π₂ : Measure (E × E)} (h₁ : π₁ ∈ couplings μ ν)
    (h₂ : π₂ ∈ couplings ν ρ) :
    ∃ γ : Measure (E × E × E), IsProbabilityMeasure γ ∧
      γ.map (fun p => (p.2.1, p.1)) = π₁ ∧ γ.map (fun p => (p.1, p.2.2)) = π₂ := by
  haveI := h₁.1
  haveI := h₂.1
  haveI : IsProbabilityMeasure ν :=
    h₁.2.2 ▸ Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  set σ := π₁.map Prod.swap with hσdef
  haveI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have hσfst : σ.fst = ν := (map_swap_mem_couplings h₁).2.1
  have hπfst : π₂.fst = ν := h₂.2.1
  have hσ : ν ⊗ₘ σ.condKernel = σ := by
    rw [← hσfst]; exact σ.disintegrate σ.condKernel
  have hπ : ν ⊗ₘ π₂.condKernel = π₂ := by
    conv_lhs => rw [← hπfst]
    exact π₂.disintegrate π₂.condKernel
  refine ⟨ν ⊗ₘ (σ.condKernel ×ₖ π₂.condKernel), inferInstance, ?_, ?_⟩
  · have hm : Measurable fun p : E × E × E => (p.1, p.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have : (ν ⊗ₘ (σ.condKernel ×ₖ π₂.condKernel)).map (fun p => (p.2.1, p.1)) =
        ((ν ⊗ₘ (σ.condKernel ×ₖ π₂.condKernel)).map (fun p => (p.1, p.2.1))).map Prod.swap := by
      rw [Measure.map_map measurable_swap hm]; rfl
    rw [this, map_compProd_prod_fst, hσ, hσdef, Measure.map_map measurable_swap measurable_swap,
      Prod.swap_swap_eq, Measure.map_id]
  · rw [map_compProd_prod_snd, hπ]

omit [StandardBorelSpace E] in
/-- Minkowski's inequality for the transport cost through an intermediate point. -/
lemma cost_rpow_le (γ : Measure (E × E × E)) :
    (∫⁻ p, ‖p.2.1 - p.2.2‖ₑ ^ 2 ∂γ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ p, ‖p.2.1 - p.1‖ₑ ^ 2 ∂γ) ^ (1 / 2 : ℝ) +
        (∫⁻ p, ‖p.1 - p.2.2‖ₑ ^ 2 ∂γ) ^ (1 / 2 : ℝ) := by
  have hf : AEMeasurable (fun p : E × E × E => ‖p.2.1 - p.1‖ₑ) γ := by fun_prop
  have hg : AEMeasurable (fun p : E × E × E => ‖p.1 - p.2.2‖ₑ) γ := by fun_prop
  have h := ENNReal.lintegral_Lp_add_le hf hg (p := 2) one_le_two
  simp only [ENNReal.rpow_two, Pi.add_apply] at h
  refine le_trans ?_ h
  refine ENNReal.rpow_le_rpow (lintegral_mono fun p => ?_) (by norm_num)
  have : ‖p.2.1 - p.2.2‖ₑ ≤ ‖p.2.1 - p.1‖ₑ + ‖p.1 - p.2.2‖ₑ := by
    have := enorm_add_le (p.2.1 - p.1) (p.1 - p.2.2)
    rwa [sub_add_sub_cancel] at this
  gcongr

/-- The triangle inequality for a pair of couplings. -/
lemma wasserstein2_le_cost_add {μ ν ρ : Measure E} {π₁ π₂ : Measure (E × E)}
    (h₁ : π₁ ∈ couplings μ ν) (h₂ : π₂ ∈ couplings ν ρ) :
    wasserstein2 μ ρ ≤ (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π₁) ^ (1 / 2 : ℝ) +
      (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π₂) ^ (1 / 2 : ℝ) := by
  obtain ⟨γ, hγ, hγ1, hγ2⟩ := exists_glue h₁ h₂
  have hm1 : Measurable fun p : E × E × E => (p.2.1, p.1) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hm2 : Measurable fun p : E × E × E => (p.1, p.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hm3 : Measurable fun p : E × E × E => (p.2.1, p.2.2) := measurable_snd
  have hc : Measurable fun q : E × E => ‖q.1 - q.2‖ₑ ^ 2 := by fun_prop
  have hμ : γ.map (fun p => p.2.1) = μ := by
    rw [← h₁.2.1, ← hγ1, Measure.map_map measurable_fst hm1]; rfl
  have hρ : γ.map (fun p => p.2.2) = ρ := by
    rw [← h₂.2.2, ← hγ2, Measure.map_map measurable_snd hm2]; rfl
  have hcoup : γ.map (fun p => (p.2.1, p.2.2)) ∈ couplings μ ρ := by
    refine ⟨Measure.isProbabilityMeasure_map hm3.aemeasurable, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm3]; exact hμ
    · rw [Measure.map_map measurable_snd hm3]; exact hρ
  refine (iInf₂_le _ hcoup).trans ?_
  rw [lintegral_map hc hm3, ← hγ1, ← hγ2, lintegral_map hc hm1, lintegral_map hc hm2]
  exact cost_rpow_le γ

/-- The triangle inequality of the 2-Wasserstein distance. -/
theorem wasserstein2_triangle (μ ν ρ : Measure E) :
    wasserstein2 μ ρ ≤ wasserstein2 μ ν + wasserstein2 ν ρ := by
  calc wasserstein2 μ ρ
      ≤ ⨅ π₁ ∈ couplings μ ν, ⨅ π₂ ∈ couplings ν ρ,
          ((∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π₁) ^ (1 / 2 : ℝ) +
            (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π₂) ^ (1 / 2 : ℝ)) :=
        le_iInf₂ fun π₁ h₁ => le_iInf₂ fun π₂ h₂ => wasserstein2_le_cost_add h₁ h₂
    _ = wasserstein2 μ ν + wasserstein2 ν ρ := by
        simp only [wasserstein2, ENNReal.iInf_add, ENNReal.add_iInf]
        exact iInf₂_comm _

/-- The triangle inequality of the real 2-Wasserstein distance on `𝒫₂`. -/
lemma wasserstein2_toReal_triangle {μ ν ρ : Measure E} (hμ : μ ∈ P2 E) (hν : ν ∈ P2 E)
    (hρ : ρ ∈ P2 E) :
    (wasserstein2 μ ρ).toReal ≤ (wasserstein2 μ ν).toReal + (wasserstein2 ν ρ).toReal := by
  rw [← ENNReal.toReal_add (wasserstein2_lt_top hμ hν).ne (wasserstein2_lt_top hν hρ).ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨(wasserstein2_lt_top hμ hν).ne, (wasserstein2_lt_top hν hρ).ne⟩) (wasserstein2_triangle _ _ _)

/-- `|𝒲₂(ν, μ) - 𝒲₂(ν, ρ)| ≤ 𝒲₂(μ, ρ)` on `𝒫₂`. -/
lemma abs_wasserstein2_toReal_sub_le {μ ν ρ : Measure E} (hμ : μ ∈ P2 E) (hν : ν ∈ P2 E)
    (hρ : ρ ∈ P2 E) :
    |(wasserstein2 ν μ).toReal - (wasserstein2 ν ρ).toReal| ≤ (wasserstein2 μ ρ).toReal := by
  have h1 := wasserstein2_toReal_triangle hν hρ hμ
  have h2 := wasserstein2_toReal_triangle hν hμ hρ
  rw [wasserstein2_comm ρ μ] at h1
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Metric

section Euclid

variable {ι : Type*} [Fintype ι]

/-- `𝒫₂(ℝ^ι)` as a type, with the σ-algebra induced by the evaluations `μ ↦ μ(A)`. -/
abbrev P2Space (ι : Type*) [Fintype ι] : Type _ :=
  {μ : Measure (EuclideanSpace ℝ ι) // μ ∈ P2 (EuclideanSpace ℝ ι)}

/-- For fixed `ν ∈ 𝒫₂(ℝ^ι)`, the map `μ ↦ 𝒲₂(ν, μ)` on `𝒫₂(ℝ^ι)` (real-valued) is measurable
for the evaluation σ-algebra. -/
theorem measurable_wasserstein2_toReal {ν : Measure (EuclideanSpace ℝ ι)}
    (hν : ν ∈ P2 (EuclideanSpace ℝ ι)) :
    Measurable fun μ : P2Space ι => (wasserstein2 ν μ.1).toReal := by
  classical
  obtain ⟨s, k, hs, hk, hlim⟩ := exists_seq_tendsto_wasserstein2 (ι := ι)
  have hf : ∀ j, Measurable fun μ : P2Space ι => (wasserstein2 ν (s (k j μ.1))).toReal := by
    intro j
    have h1 : Measurable fun i : ℕ => (wasserstein2 ν (s i)).toReal := measurable_of_countable _
    have h2 : Measurable fun μ : P2Space ι => k j μ.1 := (hk j).comp measurable_subtype_coe
    exact h1.comp h2
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 fun μ => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ j, ‖(wasserstein2 ν (s (k j μ.1))).toReal - (wasserstein2 ν μ.1).toReal‖ ≤
      (wasserstein2 μ.1 (s (k j μ.1))).toReal := fun j => by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_wasserstein2_toReal_sub_le μ.2 hν (hs _)
  exact squeeze_zero (fun _ => norm_nonneg _) hb (hlim μ.1 μ.2)

/-- For fixed `ν ∈ 𝒫₂(ℝ^ι)`, the map `μ ↦ 𝒲₂(ν, μ)` on `𝒫₂(ℝ^ι)` is measurable for the
evaluation σ-algebra. -/
theorem measurable_wasserstein2 {ν : Measure (EuclideanSpace ℝ ι)}
    (hν : ν ∈ P2 (EuclideanSpace ℝ ι)) :
    Measurable fun μ : P2Space ι => wasserstein2 ν μ.1 := by
  have : (fun μ : P2Space ι => wasserstein2 ν μ.1) =
      fun μ => ENNReal.ofReal (wasserstein2 ν μ.1).toReal :=
    funext fun μ => (ENNReal.ofReal_toReal (wasserstein2_lt_top hν μ.2).ne).symm
  rw [this]
  exact ENNReal.measurable_ofReal.comp (measurable_wasserstein2_toReal hν)

variable (ι) in
/-- The 2-Wasserstein distance as an extended pseudo-metric on `𝒫₂(ℝ^ι)`. -/
@[reducible] def w2PseudoEMetricSpace : PseudoEMetricSpace (P2Space ι) where
  edist μ ν := wasserstein2 μ.1 ν.1
  edist_self μ := haveI := μ.2.1; wasserstein2_self μ.1
  edist_comm μ ν := wasserstein2_comm μ.1 ν.1
  edist_triangle μ ν ρ := wasserstein2_triangle μ.1 ν.1 ρ.1

variable (ι) in
/-- The topology of the 2-Wasserstein distance on `𝒫₂(ℝ^ι)`. -/
@[reducible] def w2Topology : TopologicalSpace (P2Space ι) :=
  (w2PseudoEMetricSpace ι).toUniformSpace.toTopologicalSpace

variable (ι) in
/-- The Borel σ-algebra of the 2-Wasserstein distance on `𝒫₂(ℝ^ι)`. -/
@[reducible] def w2Borel : MeasurableSpace (P2Space ι) :=
  @borel _ (w2Topology ι)

/-- The open sets of the 2-Wasserstein distance. -/
lemma isOpen_w2Topology_iff {U : Set (P2Space ι)} :
    IsOpen[w2Topology ι] U ↔
      ∀ μ ∈ U, ∃ ε > 0, {ν : P2Space ι | wasserstein2 ν.1 μ.1 < ε} ⊆ U := by
  letI := w2PseudoEMetricSpace ι
  exact EMetric.isOpen_iff

/-- An open set of the 2-Wasserstein distance on `𝒫₂(ℝ^ι)` is measurable for the evaluation
σ-algebra. -/
theorem measurableSet_of_isOpen_w2Topology {U : Set (P2Space ι)} (hU : IsOpen[w2Topology ι] U) :
    MeasurableSet U := by
  classical
  obtain ⟨s, k, hs, hk, hlim⟩ := exists_seq_tendsto_wasserstein2 (ι := ι)
  set ball : ℕ → ℚ → Set (P2Space ι) := fun i q =>
    {μ | (wasserstein2 (s i) μ.1).toReal < q} with hball
  have hmeas : ∀ i q, MeasurableSet (ball i q) := fun i q =>
    measurableSet_lt (measurable_wasserstein2_toReal (hs i)) measurable_const
  have hU' : U = ⋃ (i : ℕ) (q : ℚ) (_ : ball i q ⊆ U), ball i q := by
    refine Set.Subset.antisymm (fun μ hμ => ?_) (Set.iUnion_subset fun i =>
      Set.iUnion_subset fun q => Set.iUnion_subset fun h => h)
    obtain ⟨ε, hε, hεU⟩ := isOpen_w2Topology_iff.1 hU μ hμ
    set e : ℝ := (min ε 1).toReal with hedef
    have he : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    have hball_e : ∀ ν : P2Space ι, (wasserstein2 ν.1 μ.1).toReal < e → ν ∈ U := by
      intro ν hν
      refine hεU ?_
      have hfin := (wasserstein2_lt_top ν.2 μ.2).ne
      calc wasserstein2 ν.1 μ.1 = ENNReal.ofReal (wasserstein2 ν.1 μ.1).toReal :=
            (ENNReal.ofReal_toReal hfin).symm
        _ < ENNReal.ofReal e := (ENNReal.ofReal_lt_ofReal_iff he).2 hν
        _ = min ε 1 := ENNReal.ofReal_toReal
            (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
        _ ≤ ε := min_le_left _ _
    obtain ⟨j, hj⟩ := ((hlim μ.1 μ.2).eventually (gt_mem_nhds (by positivity : 0 < e / 3))).exists
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show e / 3 < 2 * e / 3 by linarith)
    have hμball : μ ∈ ball (k j μ.1) q := by
      show (wasserstein2 (s (k j μ.1)) μ.1).toReal < q
      rw [wasserstein2_comm]; linarith
    refine Set.mem_iUnion.2 ⟨k j μ.1, Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨?_, hμball⟩⟩⟩
    intro ν hν
    refine hball_e ν ?_
    have h1 := wasserstein2_toReal_triangle ν.2 (hs (k j μ.1)) μ.2
    have h2 : (wasserstein2 ν.1 (s (k j μ.1))).toReal < q := by
      rw [wasserstein2_comm]; exact hν
    have h3 : (wasserstein2 (s (k j μ.1)) μ.1).toReal < e / 3 := by
      rw [wasserstein2_comm]; exact hj
    linarith
  rw [hU']
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun _ => hmeas i q

variable (ι) in
/-- The Borel σ-algebra of the 2-Wasserstein distance on `𝒫₂(ℝ^ι)` is contained in the
evaluation σ-algebra. -/
theorem w2Borel_le : w2Borel ι ≤ (inferInstance : MeasurableSpace (P2Space ι)) :=
  MeasurableSpace.generateFrom_le fun _ hU => measurableSet_of_isOpen_w2Topology hU

/-- A function on `α × (β × 𝒫₂(ℝ^ι))` that is measurable when `𝒫₂(ℝ^ι)` carries the Borel
σ-algebra of `𝒲₂` is measurable when `𝒫₂(ℝ^ι)` carries the evaluation σ-algebra. -/
theorem measurable_of_measurable_w2Borel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × (β × P2Space ι) → γ}
    (hf : Measurable[(inferInstance : MeasurableSpace α).prod
      ((inferInstance : MeasurableSpace β).prod (w2Borel ι))] f) :
    Measurable f := by
  refine hf.mono ?_ le_rfl
  refine sup_le_sup le_rfl (MeasurableSpace.comap_mono ?_)
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (w2Borel_le ι))

end Euclid

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

/-- The paper's printed measurability of the diffusion: the map
`(ω, s, θ, μ) ↦ 1_{[0, T]}(s) σ(ω, s, θ, μ)` is measurable on `Ω × ℝ × Triple × 𝒫₂`, where
`𝒫₂` carries the Borel σ-algebra of the 2-Wasserstein distance. -/
def Generator.IsJointlyMeasurableLawσW2 {Ω : Type*} [MeasurableSpace Ω] (T : ℝ)
    (gen : Generator Ω n m d) : Prop :=
  Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod
        (w2Borel (Fin n ⊕ Fin m ⊕ (Fin m × Fin d))))]
    fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
      (Set.Icc 0 T).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2.1) q.1.2

/-- Measurability for the Borel σ-algebra of `𝒲₂` on `𝒫₂` implies measurability for the
evaluation σ-algebra. -/
lemma Generator.IsJointlyMeasurableLawσW2.isJointlyMeasurableLawσ [MeasurableSpace Ω] {T : ℝ}
    {gen : Generator Ω n m d} (h : gen.IsJointlyMeasurableLawσW2 T) :
    gen.IsJointlyMeasurableLawσ T :=
  measurable_of_measurable_w2Borel h

/-- A diffusion that is jointly measurable for the Borel σ-algebra of `𝒲₂` on `𝒫₂`
(`Generator.IsJointlyMeasurableLawσW2`), adapted at each fixed law in `𝒫₂`
(`Generator.IsAdapted`) and almost surely Lipschitz in the law for `𝒲₂` (`LipschitzH1`)
satisfies `Generator.IsMeasurableLawσ`, when `𝓕_0` contains the measurable `P`-null sets. -/
theorem Generator.isMeasurableLawσ_of_isAdapted_w2 {P : Measure Ω} {𝓕 : Filtration ℝ m0}
    (hnull : ∀ s : Set Ω, MeasurableSet[m0] s → P s = 0 → MeasurableSet[𝓕 0] s)
    {T L : ℝ} {gen : Generator Ω n m d} (hjoint : gen.IsJointlyMeasurableLawσW2 T)
    (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L) :
    gen.IsMeasurableLawσ 𝓕 T :=
  Generator.isMeasurableLawσ_of_isAdapted hnull hjoint.isJointlyMeasurableLawσ had hlip

section Transfer

open MVFBSDE.ItoStep MVFBSDE.PathReg

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A solution `(X, Y, Z)` of (1.1) in the paper's class, under (H.1), (H.2),
`Generator.IsAdapted` and the paper's printed measurability of the diffusion
(`Generator.IsJointlyMeasurableLawσW2`, for the Borel σ-algebra of `𝒲₂` on `𝒫₂`), has
modifications `X'` of `X` and `Y'` of `Y` on `[0, T]` and a version `Z'` of `Z` (equal to it
`dt ⊗ dP`-almost everywhere on `[0, T]`) such that `(X', Y', Z')` solves `SolvesMVFBSDE`. -/
theorem SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE_of_isAdapted_w2
    {S : BrownianSetting P d} {T : ℝ} (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hAd : gen.IsAdapted S.filtration T)
    (hjoint : gen.IsJointlyMeasurableLawσW2 T)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      (∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      AeEqOn P T Z' Z ∧ SolvesMVFBSDE S T ξ₀ gen X' Y' Z' :=
  h.exists_modification_solvesMVFBSDE_of_isAdapted hT hH hρ hAd hjoint.isJointlyMeasurableLawσ

end Transfer

namespace PaperSpec

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients, as
`time_error_adapted` states it, holds for every solution of (1.1) in the paper's class, for
generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`, for the Borel σ-algebra of `𝒲₂` on `𝒫₂`). -/
theorem time_error_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : time_error_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  exact H.of_solvesMVFBSDEM2_isJointlyMeasurableLawσ n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂
    L hH1 hAd hjoint.isJointlyMeasurableLawσ ρ hρ X Y Z hsol

/-- The corrected Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, as
`a_posterior_conts_errGrid_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators whose diffusion has the paper's printed measurability
(`Generator.IsJointlyMeasurableLawσW2`, for the Borel σ-algebra of `𝒲₂` on `𝒫₂`). -/
theorem a_posterior_conts_errGrid_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2
    (H : a_posterior_conts_errGrid_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσW2 T →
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
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  exact H.of_solvesMVFBSDEM2_isJointlyMeasurableLawσ n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂
    L hH1 hAd hjoint.isJointlyMeasurableLawσ ρ hρ X Y Z hsol

end PaperSpec

end MVFBSDE
