/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContStepTransfer

/-!
# The shifted sources of the continuation step

For an input `(x, y, z, ξ)` with `x, y, z ∈ ℳ²` and `ξ ∈ L²(𝓕_T)`, the continuation step solves
the interpolated system at `λ₀` with the sources shifted by `δ` times the differences between
the coefficients of (1.1) and those of the reference system, evaluated along the input:
`φ + δ (b(Θ) + β₁ G^* y)`, `ψ + δ (σ(Θ) + β₁ G^* z)`, `γ + δ (f(Θ) - β₂ G x)` and
`η + δ (g(ξ, ℙ_ξ) - G ξ)`.

* `exists_inM2_shift`: a source of this form agrees `dt ⊗ dP`-almost everywhere with a process
  in `ℳ²`.
* `memL2At_shift_η`: the shifted terminal source lies in `L²(𝓕_T)`.
* `exists_shifted_sources`: admissible sources agreeing with the shifted sources.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d}
  {x : ℝ → Ω → Vec n} {y : ℝ → Ω → Vec m} {z : ℝ → Ω → Mat m d}

/-- **A shifted source in `ℳ²`.** For a coefficient `φ` that is Lipschitz, adapted, jointly
measurable and with `φ(·, ·, 0, δ₀) ∈ ℳ²`, an `ℳ²` triple `(x, y, z)`, and processes `a`, `ℓ`
square integrable for `P ⊗ dt` and adapted at almost every time, the process
`a + δ (φ(·, Θ, ℙ_Θ) + ℓ)` agrees `dt ⊗ dP`-almost everywhere with a process in `ℳ²`. -/
lemma exists_inM2_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E} {L : ℝ}
    (hlip : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (h0 : InM2 P S.filtration T fun t ω => φ ω t 0 (Measure.dirac 0))
    (hm : Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
      fun q : (Ω × ℝ) × (Triple n m d × {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
        (Set.Icc 0 T).indicator (fun s => φ q.1.1 s q.2.1 q.2.2.1) q.1.2)
    (had : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(S.filtration t).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ)
    {a ℓ : ℝ → Ω → E}
    (ha : MemLp (fun p : Ω × ℝ => a p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (haa : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      AEStronglyMeasurable[S.filtration s] (a s) P)
    (hl : MemLp (fun p : Ω × ℝ => ℓ p.2 p.1) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (hla : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      AEStronglyMeasurable[S.filtration s] (ℓ s) P)
    (δ : ℝ) (hx : InM2 P S.filtration T x) (hy : InM2 P S.filtration T y)
    (hz : InM2 P S.filtration T z) :
    ∃ U : ℝ → Ω → E, InM2 P S.filtration T U ∧
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
        U p.2 p.1 = a p.2 p.1 + δ • (alongSol P φ x y z p.2 p.1 + ℓ p.2 p.1) := by
  have hA := aestronglyMeasurable_alongSol (φ := φ) hm hx hy hz
  have h1 := memLp_prod_alongSol hlip h0 hA hx hy hz
  have hM : MemLp (fun p : Ω × ℝ => a p.2 p.1 + δ • (alongSol P φ x y z p.2 p.1 + ℓ p.2 p.1)) 2
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
    ha.add ((h1.add hl).const_smul δ)
  have hAd : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      AEStronglyMeasurable[S.filtration s]
        (fun ω => a (ω, s).2 (ω, s).1 + δ • (alongSol P φ x y z (ω, s).2 (ω, s).1
          + ℓ (ω, s).2 (ω, s).1)) P := by
    filter_upwards [haa, hla, ae_restrict_mem measurableSet_Icc, hx.ae_memLp, hy.ae_memLp,
      hz.ae_memLp] with s h1 h2 hs hxs hys hzs
    have h3 := (stronglyMeasurable_alongSol S.filtration
      (had s hs _ (law_mem_P2 (memLp_tripleProcess hxs hys hzs)))
      (hx.adapted s hs) (hy.adapted s hs) (hz.adapted s hs)).aestronglyMeasurable (μ := P)
    exact h1.add ((h3.add h2).const_smul δ)
  obtain ⟨U, hU, hUe⟩ := exists_inM2_of_memLp S hM hAd
  exact ⟨U, hU, hUe⟩

/-- A continuous linear image of a process in `ℳ²` is square integrable for `P ⊗ dt` and
adapted at every time of `[0, T]`. -/
lemma clm_memLp_adapted {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {u : ℝ → Ω → E}
    (hu : InM2 P S.filtration T u) :
    MemLp (fun p : Ω × ℝ => A (u p.2 p.1)) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        AEStronglyMeasurable[S.filtration s] (fun ω => A (u s ω)) P := by
  refine ⟨A.comp_memLp' hu.memLp_prod, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (A.continuous.comp_stronglyMeasurable (hu.adapted s hs)).aestronglyMeasurable


variable {gen : Generator Ω n m d}

/-- **The shifted terminal source.** For `ξ ∈ L²(𝓕_T)`, an adapted terminal function that is
Lipschitz with `g(·, 0, δ₀) ∈ L²(𝓕_T)`, and `η ∈ L²(𝓕_T)`, the source
`η + δ (g(ξ, ℙ_ξ) - G ξ)` lies in `L²(𝓕_T)`. -/
lemma memL2At_shift_η {G : Matrix (Fin m) (Fin n) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω))
    (hgm : ∀ ν ∈ P2 (Vec n), Measurable fun p : Ω × Vec n => gen.g p.1 p.2 ν)
    (hga : ∀ ν ∈ P2 (Vec n),
      Measurable[(S.filtration T).prod inferInstance] fun p : Ω × Vec n => gen.g p.1 p.2 ν)
    (hg0 : MemL2At P (S.filtration T) fun ω => gen.g ω 0 (Measure.dirac 0))
    (δ : ℝ) {η : Ω → Vec m} (hη : MemL2At P (S.filtration T) η)
    {ξ : Ω → Vec n} (hξ : MemL2At P (S.filtration T) ξ) :
    MemL2At P (S.filtration T)
      (fun ω => η ω + δ • (gen.g ω (ξ ω) (law P ξ) - Matrix.toEuclideanLin G (ξ ω))) := by
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  have hgξ : StronglyMeasurable[S.filtration T] fun ω => gen.g ω (ξ ω) (law P ξ) :=
    ((hga _ (law_mem_P2 hξ.2)).comp
      ((@measurable_id Ω (S.filtration T)).prodMk hξ.1.measurable)).stronglyMeasurable
  have hGξ : StronglyMeasurable[S.filtration T] fun ω => Matrix.toEuclideanLin G (ξ ω) :=
    G'.continuous.comp_stronglyMeasurable hξ.1
  refine ⟨hη.1.add ((hgξ.sub hGξ).const_smul δ), hη.2.add ?_⟩
  have h0 : MemLp (fun _ : Ω => (0 : Vec n)) 2 P := memLp_const 0
  have hl0 : law P (fun _ : Ω => (0 : Vec n)) = Measure.dirac 0 := by
    simp [law, Measure.map_const]
  have h1 := memLp_g_sub hL hlip hgm hξ.2 h0
  rw [hl0] at h1
  have h2 : MemLp (fun ω => gen.g ω (ξ ω) (law P ξ)) 2 P := by
    refine (h1.add hg0.2).ae_eq (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  exact ((h2.sub (G'.comp_memLp' hξ.2)).const_smul δ)

/-- **The shifted sources are admissible up to versions.** Under the hypotheses of
`cont_step`, for admissible sources `src`, `δ ∈ ℝ`, an `ℳ²` triple `(x, y, z)` and
`ξ ∈ L²(𝓕_T)`, there are admissible sources whose drift, diffusion and driver sources agree
`P ⊗ dt`-almost everywhere on `Ω × [0, T]` with `φ + δ (b(Θ) + β₁ G^* y)`, `ψ + δ (σ(Θ) + β₁ G^* z)`,
`γ + δ (f(Θ) - β₂ G x)`, and whose terminal source is `η + δ (g(ξ, ℙ_ξ) - G ξ)`. -/
theorem exists_shifted_sources {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T 0 gen G α β₁ β₂ L)
    (hAd : gen.IsAdapted S.filtration T) (hσm : gen.SigmaMeasurableW2 T)
    (hbm : gen.DriftMeasurableW2 T) (hfm : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)))
    (hσ0 : InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)))
    (hf0 : InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)))
    {src : ContSources Ω n m d} (hsrc : src.Admissible P S.filtration T) (δ : ℝ)
    (hx : InM2 P S.filtration T x) (hy : InM2 P S.filtration T y)
    (hz : InM2 P S.filtration T z) {ξ : Ω → Vec n} (hξ : MemL2At P (S.filtration T) ξ) :
    ∃ src' : ContSources Ω n m d, src'.Admissible P S.filtration T ∧
      (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), src'.φ p.2 p.1 = src.φ p.2 p.1
        + δ • (alongSol P gen.b x y z p.2 p.1
          + β₁ • Matrix.toEuclideanLin G.transpose (y p.2 p.1))) ∧
      (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), src'.ψ p.2 p.1 = src.ψ p.2 p.1
        + δ • (alongSol P gen.σ x y z p.2 p.1 + β₁ • Mat.leftMul G.transpose (z p.2 p.1))) ∧
      (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), src'.γ p.2 p.1 = src.γ p.2 p.1
        + δ • (alongSol P gen.f x y z p.2 p.1 - β₂ • Matrix.toEuclideanLin G (x p.2 p.1))) ∧
      src'.η = fun ω => src.η ω + δ • (gen.g ω (ξ ω) (law P ξ)
        - Matrix.toEuclideanLin G (ξ ω)) := by
  have hL := hH.lipschitz.nonneg
  have hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).1
  have hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.1
  have hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.2
  have hlg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hH.lipschitz.ae.mono fun ω hω => hω.2
  set Gt' : Vec m →L[ℝ] Vec n := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose) with hGt'
  set G' : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    with hG'
  have hsa : ∀ {E : Type _} [NormedAddCommGroup E] [MeasurableSpace E] {u : ℝ → Ω → E},
      InM2 P S.filtration T u → ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        AEStronglyMeasurable[S.filtration s] (u s) P := fun hu => by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hu.adapted s hs).aestronglyMeasurable
  obtain ⟨hlb1, hlb2⟩ := clm_memLp_adapted (β₁ • Gt') hy
  obtain ⟨hlσ1, hlσ2⟩ := clm_memLp_adapted (β₁ • Mat.leftMulL (l := d) G.transpose) hz
  obtain ⟨hlf1, hlf2⟩ := clm_memLp_adapted (-(β₂ • G')) hx
  obtain ⟨U₁, hU₁, hU₁e⟩ := exists_inM2_shift hlb hb0 hbm hAd.b hsrc.φ.memLp_prod
    (hsa hsrc.φ) hlb1 hlb2 δ hx hy hz
  obtain ⟨U₂, hU₂, hU₂e⟩ := exists_inM2_shift hlσ hσ0 hσm hAd.σ hsrc.ψ.memLp_prod
    (hsa hsrc.ψ) hlσ1 hlσ2 δ hx hy hz
  obtain ⟨U₃, hU₃, hU₃e⟩ := exists_inM2_shift hlf hf0 hfm hAd.f hsrc.γ.memLp_prod
    (hsa hsrc.γ) hlf1 hlf2 δ hx hy hz
  refine ⟨⟨U₁, U₂, U₃, fun ω => src.η ω + δ • (gen.g ω (ξ ω) (law P ξ)
    - Matrix.toEuclideanLin G (ξ ω))⟩, ⟨hU₁, hU₂, hU₃, memL2At_shift_η hL hlg hH.measurable.g
    hAd.g hH.integrable.coeff.g δ hsrc.η hξ⟩, ?_, ?_, ?_, rfl⟩
  · filter_upwards [hU₁e] with p hp
    rw [hp]
    rfl
  · filter_upwards [hU₂e] with p hp
    rw [hp]
    rfl
  · filter_upwards [hU₃e] with p hp
    rw [hp]
    simp [sub_eq_add_neg, G']

end ContStep

end Acceptance

end MVFBSDE
