/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.WassersteinBorel

/-!
# The Borel σ-algebra of the product topology on `ℝ × ℝ^{n+m+md} × 𝒫₂`

The paper's measurability of the diffusion is for the Borel σ-algebra of `ℝ × Triple × 𝒫₂`,
where `𝒫₂` carries the topology of `𝒲₂`. `Generator.IsJointlyMeasurableLawσW2` asks for the
product of the Borel σ-algebras of the three factors. The two agree, because each factor is
second countable: `𝒫₂(ℝ^ι)` with `𝒲₂` is a separable extended pseudo-metric space.

* `w2_separableSpace`, `w2_secondCountableTopology`: `(𝒫₂(ℝ^ι), 𝒲₂)` is separable and second
  countable.
* `borel_prod_w2`, `borel_prod_prod_w2`: the Borel σ-algebra of `E × 𝒫₂` (and of
  `F × E × 𝒫₂`), for the product topology, is the product of the Borel σ-algebras, for Borel
  spaces `E`, `F` (with `E` second countable in the second).
* `Generator.IsJointlyMeasurableLawσW2Prod`: the measurability for `m0 ⊗ 𝓑(ℝ × Triple × 𝒫₂)`;
  `Generator.IsJointlyMeasurableLawσW2Prod.isJointlyMeasurableLawσW2` and
  `Generator.isJointlyMeasurableLawσW2Prod_iff`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MVFBSDE

section Separable

variable (ι : Type*) [Fintype ι]

/-- `𝒫₂(ℝ^ι)` with the topology of `𝒲₂` is separable. -/
theorem w2_separableSpace : @SeparableSpace (P2Space ι) (w2Topology ι) := by
  classical
  letI := w2PseudoEMetricSpace ι
  obtain ⟨s, k, hs, _, hlim⟩ := exists_seq_tendsto_wasserstein2 (ι := ι)
  refine ⟨⟨Set.range fun i => (⟨s i, hs i⟩ : P2Space ι), Set.countable_range _, fun μ => ?_⟩⟩
  rw [EMetric.mem_closure_iff]
  intro ε hε
  have h0 : Tendsto (fun j => wasserstein2 μ.1 (s (k j μ.1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hlim μ.1 μ.2)
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun j => ?_
    exact ENNReal.ofReal_toReal (wasserstein2_lt_top μ.2 (hs _)).ne
  obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds hε)).exists
  exact ⟨⟨s (k j μ.1), hs _⟩, ⟨k j μ.1, rfl⟩, hj⟩

/-- `𝒫₂(ℝ^ι)` with the topology of `𝒲₂` is second countable. -/
theorem w2_secondCountableTopology : @SecondCountableTopology (P2Space ι) (w2Topology ι) := by
  letI := w2PseudoEMetricSpace ι
  haveI := w2_separableSpace ι
  exact UniformSpace.secondCountable_of_separable (P2Space ι)

end Separable

section BorelProduct

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]

variable (ι E) in
/-- The product topology on `E × 𝒫₂(ℝ^ι)`, with the topology of `𝒲₂` on `𝒫₂`. -/
@[reducible] def w2ProdTopology : TopologicalSpace (E × P2Space ι) :=
  @instTopologicalSpaceProd E (P2Space ι) inferInstance (w2Topology ι)

variable (ι E F) in
/-- The product topology on `F × E × 𝒫₂(ℝ^ι)`, with the topology of `𝒲₂` on `𝒫₂`. -/
@[reducible] def w2ProdProdTopology : TopologicalSpace (F × E × P2Space ι) :=
  @instTopologicalSpaceProd F (E × P2Space ι) inferInstance (w2ProdTopology ι E)

variable (ι E) in
/-- The Borel σ-algebra of the product topology on `E × 𝒫₂(ℝ^ι)` is the product of the Borel
σ-algebra of `E` and the Borel σ-algebra of `𝒲₂`. -/
theorem borel_prod_w2 :
    @borel (E × P2Space ι) (w2ProdTopology ι E) =
      (inferInstance : MeasurableSpace E).prod (w2Borel ι) := by
  letI : TopologicalSpace (P2Space ι) := w2Topology ι
  letI : MeasurableSpace (P2Space ι) := w2Borel ι
  haveI : BorelSpace (P2Space ι) := ⟨rfl⟩
  haveI : SecondCountableTopology (P2Space ι) := w2_secondCountableTopology ι
  exact (BorelSpace.measurable_eq (α := E × P2Space ι)).symm

variable (ι E F) in
/-- The Borel σ-algebra of the product topology on `F × E × 𝒫₂(ℝ^ι)` is the product of the
Borel σ-algebras of `F`, `E` and of `𝒲₂`. -/
theorem borel_prod_prod_w2 [SecondCountableTopology E] :
    @borel (F × E × P2Space ι) (w2ProdProdTopology ι E F) =
      (inferInstance : MeasurableSpace F).prod
        ((inferInstance : MeasurableSpace E).prod (w2Borel ι)) := by
  letI : TopologicalSpace (P2Space ι) := w2Topology ι
  letI : MeasurableSpace (P2Space ι) := w2Borel ι
  haveI : BorelSpace (P2Space ι) := ⟨rfl⟩
  haveI : SecondCountableTopology (P2Space ι) := w2_secondCountableTopology ι
  exact (BorelSpace.measurable_eq (α := F × E × P2Space ι)).symm

end BorelProduct

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

/-- The paper's printed measurability of the diffusion, read with the Borel σ-algebra of the
product: the map `(ω, (s, θ, μ)) ↦ 1_{[0, T]}(s) σ(ω, s, θ, μ)` is measurable for
`m0 ⊗ 𝓑(ℝ × Triple × 𝒫₂)`, where `ℝ × Triple × 𝒫₂` carries the product topology and `𝒫₂`
the topology of `𝒲₂`. -/
def Generator.IsJointlyMeasurableLawσW2Prod {Ω : Type*} [MeasurableSpace Ω] (T : ℝ)
    (gen : Generator Ω n m d) : Prop :=
  Measurable[(inferInstance : MeasurableSpace Ω).prod
      (@borel (ℝ × Triple n m d × P2Law n m d)
        (w2ProdProdTopology (Fin n ⊕ Fin m ⊕ (Fin m × Fin d)) (Triple n m d) ℝ))]
    fun q : Ω × (ℝ × Triple n m d × P2Law n m d) =>
      (Set.Icc 0 T).indicator (fun s => gen.σ q.1 s q.2.2.1 q.2.2.2.1) q.2.1

/-- Measurability for `m0 ⊗ 𝓑(ℝ × Triple × 𝒫₂)` is equivalent to measurability for
`(m0 ⊗ 𝓑(ℝ)) ⊗ (𝓑(Triple) ⊗ 𝓑(𝒲₂))`. -/
theorem Generator.isJointlyMeasurableLawσW2Prod_iff [MeasurableSpace Ω] {T : ℝ}
    {gen : Generator Ω n m d} :
    gen.IsJointlyMeasurableLawσW2Prod T ↔ gen.IsJointlyMeasurableLawσW2 T := by
  unfold Generator.IsJointlyMeasurableLawσW2Prod Generator.IsJointlyMeasurableLawσW2
  rw [borel_prod_prod_w2]
  letI : MeasurableSpace (P2Law n m d) := w2Borel (Fin n ⊕ Fin m ⊕ (Fin m × Fin d))
  let e : (Ω × ℝ) × (Triple n m d × P2Law n m d) ≃ᵐ Ω × (ℝ × Triple n m d × P2Law n m d) :=
    MeasurableEquiv.prodAssoc
  exact ⟨fun h => h.comp e.measurable, fun h => h.comp e.symm.measurable⟩

/-- Measurability of the diffusion for `m0 ⊗ 𝓑(ℝ × Triple × 𝒫₂)` implies
`Generator.IsJointlyMeasurableLawσW2`. -/
theorem Generator.IsJointlyMeasurableLawσW2Prod.isJointlyMeasurableLawσW2 [MeasurableSpace Ω]
    {T : ℝ} {gen : Generator Ω n m d} (h : gen.IsJointlyMeasurableLawσW2Prod T) :
    gen.IsJointlyMeasurableLawσW2 T :=
  Generator.isJointlyMeasurableLawσW2Prod_iff.1 h

section Transfer

open MVFBSDE.ItoStep MVFBSDE.PathReg

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A solution `(X, Y, Z)` of (1.1) in the paper's class, under (H.1), (H.2),
`Generator.IsAdapted` and the measurability of the diffusion for `m0 ⊗ 𝓑(ℝ × Triple × 𝒫₂)`
(`Generator.IsJointlyMeasurableLawσW2Prod`), has modifications `X'` of `X` and `Y'` of `Y` on
`[0, T]` and a version `Z'` of `Z` (equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`) such
that `(X', Y', Z')` solves `SolvesMVFBSDE`. -/
theorem SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE_of_isAdapted_w2Prod
    {S : BrownianSetting P d} {T : ℝ} (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hAd : gen.IsAdapted S.filtration T)
    (hjoint : gen.IsJointlyMeasurableLawσW2Prod T)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      (∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      AeEqOn P T Z' Z ∧ SolvesMVFBSDE S T ξ₀ gen X' Y' Z' :=
  h.exists_modification_solvesMVFBSDE_of_isAdapted_w2 hT hH hρ hAd
    hjoint.isJointlyMeasurableLawσW2

end Transfer

end MVFBSDE
