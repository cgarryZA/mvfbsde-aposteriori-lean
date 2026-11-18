/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.ContItoIntegral
import MVFBSDEContinuous.Bridges.ItoIntegralOnClosed
import MVFBSDEContinuous.Bridges.RepresentationOn

/-!
# The Itô integral on a finite horizon: existence, closedness and representation

* `itoIntegral_exists_on`: every `H ∈ ℳ²(0, T)` has a family of Itô integrals in `ℳ²(0, T)`.
* `not_itoIntegral_closed_on`: the closedness statement `itoIntegral_closed_on` is false. On a
  two-point space whose only measurable sets are `∅` and the whole space, with the point mass at
  one point, the indicator `J` of that point has `∫⁻ |J|² = 0` (the lower integral) and is not
  almost surely `0`; with `d = 0`, the zero integrands and the zero integrals satisfy every
  hypothesis, and the only Itô integral of the zero integrand is `0` up to a null set.
* `itoIntegral_closed_on_aesm`: the statement with the limit almost everywhere strongly
  measurable holds.
* `martingale_representation_cited`: the representation theorem that Section 4 cites, on the
  filtration of a finite-horizon setting (the augmentation of `𝓕₀ ⊔ σ(W_s : s ≤ t)`).
* `martingale_representation_on`: the same as a family, `𝔼[ξ | 𝓕_t] - 𝔼[ξ | 𝓕_0] = ∫_0^t Z dW` at
  every `t ∈ [0, T]` with one `Z ∈ ℳ²`.
* `linear_decoupled_reduction_iff`: the decoupled base case follows from the representation and
  the existence of the integral, both of which hold, so `linear_decoupled_reduction` reduces to
  `linear_fbsde_solvable_decoupled`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

/-- **Existence of the Itô integral on a finite horizon** (`PaperSpec.itoIntegral_exists_on`). -/
theorem itoIntegral_exists_on : PaperSpec.itoIntegral_exists_on :=
  fun _ _ _ hT _ _ _ _ S _ hH => S.exists_inM2_isMatItoIntegralAt hT hH

/-- **Closedness of the Itô integral on a finite horizon, with a measurable limit**
(`PaperSpec.itoIntegral_closed_on_aesm`). -/
theorem itoIntegral_closed_on_aesm : PaperSpec.itoIntegral_closed_on_aesm :=
  fun _ _ _ hT _ _ _ _ S _ _ _ _ _ ht hH hH' hJ hHl hJl hm =>
    S.isMatItoIntegralAt_of_tendsto hT ht hH hH' hJ hHl hJl hm

/-- **The martingale representation theorem on a finite horizon**
(`PaperSpec.martingale_representation_cited`). -/
theorem martingale_representation_cited : PaperSpec.martingale_representation_cited :=
  fun _ _ _ _ _ hT _ _ _ _ S _ hξ => S.exists_representation hT hξ

/-- **The martingale representation theorem on a finite horizon, as a family**
(`PaperSpec.martingale_representation_on`). -/
theorem martingale_representation_on : PaperSpec.martingale_representation_on :=
  fun _ _ _ _ _ hT _ _ _ _ S _ hξ => S.exists_representation_on hT hξ

/-- Both premises of `linear_decoupled_reduction` hold, so it is equivalent to the decoupled
base case. -/
theorem linear_decoupled_reduction_iff :
    PaperSpec.linear_decoupled_reduction ↔ PaperSpec.linear_fbsde_solvable_decoupled :=
  ⟨fun h => h martingale_representation_cited itoIntegral_exists_on, fun h _ _ => h⟩

section Coarse

/-- A two-point space. -/
def CoarsePair : Type := Bool

/-- The trivial σ-algebra on `CoarsePair`: only `∅` and the whole space are measurable. -/
instance : MeasurableSpace CoarsePair := ⊥

/-- The point mass at `true` on `CoarsePair`. -/
def coarseP : Measure CoarsePair := Measure.dirac (show CoarsePair from true)

instance : IsProbabilityMeasure coarseP := by
  unfold coarseP
  infer_instance

/-- The finite-horizon setting on `CoarsePair` with no Brownian coordinate and trivial `𝓕₀`. -/
def coarseSetting (T : ℝ) : Bridges.BrownianSettingOn coarseP T 0 where
  W k := k.elim0
  isBrownian k := k.elim0
  indep_components := iIndepFun.of_subsingleton
  initial := ⊥
  initial_le := bot_le
  indep_initial := indep_bot_left _

/-- The indicator of the point `true`, with values in `ℝ^1`. -/
def coarseJ (ω : CoarsePair) : Vec 1 := cond (show Bool from ω) (EuclideanSpace.single 0 1) 0

/-- A measurable function on `CoarsePair` is constant. -/
lemma coarse_measurable_const {g : CoarsePair → ℝ≥0∞} (hg : Measurable g) (x y : CoarsePair) :
    g y = g x := by
  have h := hg (measurableSet_singleton (g x))
  rcases MeasurableSpace.measurableSet_bot_iff.1 h with h0 | h1
  · have hx : x ∈ g ⁻¹' {g x} := rfl
    rw [h0] at hx
    exact absurd hx (Set.notMem_empty x)
  · have hy : y ∈ g ⁻¹' {g x} := by rw [h1]; trivial
    exact hy

/-- The lower integral of `|J|²` vanishes: every measurable minorant is `0`. -/
lemma lintegral_coarseJ : ∫⁻ ω, ‖(0 : Vec 1) - coarseJ ω‖ₑ ^ 2 ∂coarseP = 0 := by
  rw [← iSup_lintegral_measurable_le_eq_lintegral]
  refine le_antisymm (iSup_le fun g => iSup_le fun hg => iSup_le fun hgf => ?_) bot_le
  have hzero : ∀ ω, g ω = 0 := by
    intro ω
    rw [coarse_measurable_const hg (show CoarsePair from false) ω]
    refine le_antisymm ((hgf (show CoarsePair from false)).trans_eq ?_) bot_le
    simp [coarseJ]
  simp [hzero]

/-- `J` is not almost surely `0`: every set has measure `1` under `coarseP` unless it is empty. -/
lemma not_coarseJ_ae_zero : ¬ coarseJ =ᵐ[coarseP] 0 := by
  intro h
  rw [Filter.EventuallyEq, ae_iff] at h
  set s : Set CoarsePair := {ω | ¬ coarseJ ω = (0 : CoarsePair → Vec 1) ω} with hs
  have hmem : (show CoarsePair from true) ∈ s := by
    simp only [hs, Set.mem_setOf_eq, Pi.zero_apply, coarseJ]
    intro h0
    have := congrArg (fun v : Vec 1 => v 0) h0
    simp at this
  have hT : toMeasurable coarseP s = Set.univ := by
    rcases MeasurableSpace.measurableSet_bot_iff.1 (measurableSet_toMeasurable coarseP s) with
      h0 | h1
    · have := subset_toMeasurable coarseP s hmem
      rw [h0] at this
      exact absurd this (Set.notMem_empty _)
    · exact h1
  have h1 : coarseP s = 1 := by
    rw [← measure_toMeasurable, hT, measure_univ]
  rw [h1] at h
  exact one_ne_zero h

/-- **The closedness statement `itoIntegral_closed_on` is false.** Its limit `J'` is given only
through `∫⁻ |J_j - J'|² → 0`, which does not make `J'` almost everywhere equal to a measurable
function. -/
theorem not_itoIntegral_closed_on : ¬ PaperSpec.itoIntegral_closed_on := by
  intro h
  set S := coarseSetting 1
  have hz : InM2 coarseP S.filtration 1 (fun (_ : ℝ) (_ : CoarsePair) => (0 : Mat 1 0)) := by
    have he : ∀ p : CoarsePair × ℝ,
        extendByZero 1 (fun (_ : ℝ) (_ : CoarsePair) => (0 : Mat 1 0)) p.2 p.1 = 0 := by
      intro p
      simp [extendByZero]
    refine ⟨fun _ _ => stronglyMeasurable_const, ?_, by simp⟩
    simp only [he]
    exact measurable_const
  have hI : ∀ t, IsMatItoIntegralAt coarseP S.filtration 1 S.W
      (fun (_ : ℝ) (_ : CoarsePair) => (0 : Mat 1 0)) t (fun _ => 0) :=
    fun _ => ⟨fun _ j => j.elim0, fun _ j => j.elim0, ae_of_all _ fun _ => by ext a; simp⟩
  have hc := h 1 0 1 one_pos CoarsePair coarseP S (fun _ _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) coarseJ 0 ⟨le_rfl, zero_le_one⟩ (fun _ => hz) hz (fun _ => hI 0)
    (by simp) (by simp only [lintegral_coarseJ]; exact tendsto_const_nhds)
  obtain ⟨Jaj, -, he⟩ := hc
  exact not_coarseJ_ae_zero (he.trans (ae_of_all _ fun _ => by ext a; simp))

end Coarse

end Acceptance

end MVFBSDE
