/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.Continuation

/-!
# The continuation step of Section 2

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) with adapted coefficients,
from the stability estimate of Proposition 2.1: `moc_bwd_imp_adapted_of_stab_exp_adapted`
derives `PaperSpec.moc_bwd_imp_adapted` from `PaperSpec.stab_exp_adapted`, and
`moc_bwd_imp_dependence_adapted_of_uniform` derives `PaperSpec.moc_bwd_imp_dependence_adapted`
from `UniformSourceStability`, the form of Proposition 2.1 with a constant depending only on
`n, m, T, G, α, β₁, β₂, L` that the printed proof invokes.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- Proposition 2.1 with adapted coefficients, for one generator and one initial value, is
`SourceStable` at every `λ ∈ [0, 1]`. -/
lemma sourceStable_of_stab_exp_adapted (h : PaperSpec.stab_exp_adapted) {n m d : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) {T : ℝ} (hT : 0 < T) {Ω : Type}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hmeas : gen.IsMeasurable (m0 := m0) T) (hmono : MonotonicityH1 P T gen G α β₁ β₂)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (had : gen.IsAdapted 𝓕 T) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
        SourceStable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W C := by
  obtain ⟨N₀, hN₀, C, hC, hst⟩ :=
    h n m d hn hm hd T hT Ω m0 P inferInstance 𝓕 gen G α β₁ β₂ L hmeas hmono hlip hci had
  refine ⟨N₀, hN₀, C, hC, fun N hN hNN W hW lam hlam ξ₀ hξ₀ u s hu hs hsu u' s' hu' hs' hsu' => ?_⟩
  refine (hst N hN hNN W hW lam hlam u s ξ₀ hu hs hξ₀ hsu u' gen s' ξ₀ hu' hmeas hci had hs' hξ₀
    hsu').trans_eq ?_
  congr 1
  simp [sourceGap, meanSq]

/-- **Proposition 2.4 with adapted coefficients**, from Proposition 2.1 with adapted
coefficients. -/
theorem moc_bwd_imp_adapted_of_stab_exp_adapted (h : PaperSpec.stab_exp_adapted) :
    PaperSpec.moc_bwd_imp_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had
  obtain ⟨N₀, hN₀, C, hC, hst⟩ := sourceStable_of_stab_exp_adapted h hn hm hd hT
    hH.measurable hH.monotone hH.lipschitz hH.integrable.coeff had
  refine ⟨N₀, hN₀, fun N hN hNN W hW lam₀ hlam₀ hwp => ?_⟩
  have hK := contConstant_nonneg hT.le G β₁ β₂ L
  refine ⟨contLength C (contConstant T G β₁ β₂ L), contLength_mem_Ioo hC.le hK,
    fun lam hlam => ?_⟩
  have hstab := hst N hN hNN W hW lam₀ ⟨hlam₀.1, hlam₀.2.le⟩ ξ₀ hH.integrable.init
  have hstep := uniquelySolvable_add hT hN had hH.lipschitz hH.integrable.coeff hC.le
    (mul_sq_contLength_le hC.le hK (sub_nonneg.2 hlam.1.1) (by linarith [hlam.1.2])) hstab hwp
  rwa [add_sub_cancel] at hstep

/-- **Proposition 2.4 with adapted coefficients, with what `c₀` depends on**, from the uniform
form of Proposition 2.1 that the printed proof invokes. -/
theorem moc_bwd_imp_dependence_adapted_of_uniform (h : UniformSourceStability) :
    PaperSpec.moc_bwd_imp_dependence_adapted := by
  intro n m hn hm T hT G α β₁ β₂ L
  obtain ⟨C, hC, hst⟩ := h n m hn hm T hT G α β₁ β₂ L
  have hK := contConstant_nonneg hT.le G β₁ β₂ L
  refine ⟨contLength C (contConstant T G β₁ β₂ L), contLength_mem_Ioo hC.le hK,
    fun d hd Ω m0 P hP 𝓕 ξ₀ gen hH had => ?_⟩
  obtain ⟨N₀, hN₀, hN⟩ := hst d hd Ω m0 P hP 𝓕 gen hH.measurable hH.monotone hH.lipschitz
    hH.integrable.coeff had
  refine ⟨N₀, hN₀, fun N hN1 hNN W hW lam₀ hlam₀ hwp lam hlam => ?_⟩
  have hstab := hN N hN1 hNN W hW lam₀ ⟨hlam₀.1, hlam₀.2.le⟩ ξ₀ hH.integrable.init
  have hstep := uniquelySolvable_add hT hN1 had hH.lipschitz hH.integrable.coeff hC.le
    (mul_sq_contLength_le hC.le hK (sub_nonneg.2 hlam.1.1) (by linarith [hlam.1.2])) hstab hwp
  rwa [add_sub_cancel] at hstep

end MVFBSDE.Acceptance
