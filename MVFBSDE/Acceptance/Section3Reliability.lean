/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Reliability
import MVFBSDE.ReliabilityConstants
import MVFBSDE.Acceptance.Section3
import MVFBSDE.Acceptance.Section2Stability

/-!
# The reliability of the estimator (Section 3)

With adapted coefficients: the auxiliary processes lie in `𝒮_N`, Theorem 3.2 (reliability of the
estimator (3.1)), Remark 3.1 (Remark 3.3 of the journal version) on what its constant depends on,
and the equivalence of the estimator and the error stated before Theorem 3.1.

Theorem 3.2 is Proposition 2.1 (`stab_exp_adapted`) at `λ₀ = 1` comparing a solution of (2.1),
which solves (2.3) with zero sources, with the auxiliary processes, which solve (2.3) with the
zero generator and the sources `Reliability.auxSources`; the right side is then bounded by the
estimator through `Reliability.errorSq_le_of_stab` and `error_law_Theta_bar_bwd_imp`. The
constant is `Reliability.relConst C₀ T L` for the constant `C₀` of Proposition 2.1. For Remark 3.1,
`C₀ = 2 Stab.unifConst T α β₁ β₂ L κ κ₁ κ₂`, a function of `T, α, β₁, β₂, L` and the three
spectral norms of the remark only.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open Reliability

theorem auxiliary_inSN_adapted : PaperSpec.auxiliary_inSN_adapted := by
  intro n m d _ _ _ T hT Ω m0 P _ 𝓕 ξ₀ gen G α β₁ β₂ L hH had N hN W hW û hû
  exact Reliability.auxiliary_inSN hT hN had hH.lipschitz hH.integrable.coeff hW hû

/-- The estimate of Proposition 2.1 for a solution `u` of (2.1) and the auxiliary processes of
`û`, in the form `errorSq u ū ≤ C₀ auxGap`. -/
lemma errorSq_aux_le_of_stab {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted 𝓕 T) {N : ℕ}
    (hN : 1 ≤ N) {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W)
    {û u : Tuple Ω n m d N} (hû : InSN P 𝓕 T N W û) (hu : IsSolution P 𝓕 T N ξ₀ gen W u)
    {C₀ : ℝ}
    (hstab : ∀ (u : Tuple Ω n m d N) (s : Sources Ω n m d N) (ξ₀ : Ω → Vec n),
      InSN P 𝓕 T N W u → s.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀ →
      SolvesLambda P T N G β₁ β₂ 1 ξ₀ gen s W u →
      ∀ (u' : Tuple Ω n m d N) (gen' : Generator Ω n m d) (s' : Sources Ω n m d N)
        (ξ₀' : Ω → Vec n),
        InSN P 𝓕 T N W u' → gen'.IsMeasurable (m0 := m0) T →
        CoeffIntegrability P 𝓕 T gen' → gen'.IsAdapted 𝓕 T →
        s'.Admissible P 𝓕 T N → MemL2At P (𝓕 0) ξ₀' →
        SolvesLambda P T N G β₁ β₂ 1 ξ₀' gen' s' W u' →
      errorSq P T N u u' ≤ ENNReal.ofReal C₀ *
        (meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
          + meanSq P (fun ω => (1 : ℝ) • (gen.g ω (u'.X (Fin.last N) ω)
              (law P (u'.X (Fin.last N)))
              - gen'.g ω (u'.X (Fin.last N) ω) (law P (u'.X (Fin.last N)))) + s.η ω - s'.η ω)
          + ∑ i : Fin N,
              (meanSq P (fun ω => (1 : ℝ) • (gen.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))
                  - gen'.f ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.γ i ω - s'.γ i ω)
                  * ENNReal.ofReal (stepSize T N)
                + meanSq P (fun ω => (1 : ℝ) • (gen.b ω (gridTime T N i) (u'.Θ i ω)
                  (law P (u'.Θ i))
                  - gen'.b ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.φ i ω - s'.φ i ω)
                  * ENNReal.ofReal (stepSize T N)
                + meanSq P (fun ω => (1 : ℝ) • (gen.σ ω (gridTime T N i) (u'.Θ i ω)
                  (law P (u'.Θ i))
                  - gen'.σ ω (gridTime T N i) (u'.Θ i ω) (law P (u'.Θ i))) + s.ψ i ω - s'.ψ i ω)
                  * ENNReal.ofReal (stepSize T N)))) :
    errorSq P T N u (û.auxiliary P T N gen W) ≤ ENNReal.ofReal C₀ * auxGap P T N ξ₀ gen W û := by
  have hX0 : MemL2At P (𝓕 0) (û.X 0) := by simpa [gridTime] using hû.X 0
  refine (hstab u 0 ξ₀ hu.1 (zero_sources_admissible P 𝓕 T N) hH.integrable.init
    (solvesLambda_one G β₁ β₂ hu.2) (û.auxiliary P T N gen W) zeroGen (auxSources P T N gen W û)
    (û.X 0) (Reliability.auxiliary_inSN hT hN had hH.lipschitz hH.integrable.coeff hW hû)
    (zeroGen_isMeasurable T) (zeroGen_coeffIntegrability P 𝓕 T) (zeroGen_isAdapted 𝓕 T)
    (auxSources_admissible hT hN had hH.lipschitz hH.integrable.coeff hW hû) hX0
    (auxiliary_solvesLambda G β₁ β₂ û)).trans_eq ?_
  simp [auxGap, zeroGen, auxSources]

theorem error_reliable_discrete_exp_adapted : PaperSpec.error_reliable_discrete_exp_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had
  obtain ⟨N₀, -, C₀, -, hstab⟩ := stab_exp_adapted n m d hn hm hd T hT Ω m0 P hP 𝓕 gen G α β₁ β₂
    L hH.measurable hH.monotone hH.lipschitz hH.integrable.coeff had
  refine ⟨relConst C₀ T L, relConst_pos _ _ _, N₀, fun N hN hNN W hW û hû u hu => ?_⟩
  have he : estimator P T N ξ₀ gen W û = auxEstimator P T N ξ₀ gen W û :=
    error_law_Theta_bar_bwd_imp n m d hn hm hd T hT Ω P 𝓕 ξ₀ gen G α β₁ β₂ L hH N hN W hW û hû
  rw [ofReal_relConst, he]
  exact errorSq_le_of_stab hT hN had hH.lipschitz hH.integrable.coeff hW hû
    (errorSq_aux_le_of_stab hT hH had hN hW hû hu (hstab N hN hNN W hW 1 ⟨zero_le_one, le_rfl⟩))

theorem estimator_equivalent_to_error_adapted :
    PaperSpec.estimator_equivalent_to_error_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had
  obtain ⟨C₂, hC₂, N₀, h₂⟩ := error_reliable_discrete_exp_adapted n m d hn hm hd T hT Ω P 𝓕 ξ₀
    gen G α β₁ β₂ L hH had
  obtain ⟨C₁, hC₁, h₁⟩ := error_efficient_discrete_exp_adapted T hT L
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, N₀, fun N hN hNN W hW û hû u hu => ⟨?_, ?_⟩⟩
  · exact (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _).trans
      (h₁ n m d hn hm hd Ω P 𝓕 ξ₀ gen hH.measurable had hH.lipschitz N hN W hW û hû u hu)
  · refine (h₂ N hN hNN W hW û hû u hu).trans ?_
    gcongr
    exact le_max_right _ _

theorem constant_dependence_adapted : PaperSpec.constant_dependence_adapted := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨relConst (2 * Stab.unifConst T α β₁ β₂ L κ κ₁ κ₂) T L, relConst_pos _ _ _, ?_⟩
  intro n m d hn hm hd G hκ hκ₁ hκ₂ Ω m0 P hP 𝓕 ξ₀ gen hH had
  obtain ⟨τ₀, hτ₀, H⟩ := Stab.exists_step_unifConst hT hn hm L hH.monotone.constants hκ₁ hκ₂
  rw [hκ] at H
  refine ⟨⌈T / τ₀⌉₊ + 1, fun N hN hNN W hW û hû u hu => ?_⟩
  have he : estimator P T N ξ₀ gen W û = auxEstimator P T N ξ₀ gen W û :=
    error_law_Theta_bar_bwd_imp n m d hn hm hd T hT Ω P 𝓕 ξ₀ gen G α β₁ β₂ L hH N hN W hW û hû
  rw [ofReal_relConst, he]
  refine errorSq_le_of_stab hT hN had hH.lipschitz hH.integrable.coeff hW hû
    (errorSq_aux_le_of_stab hT hH had hN hW hû hu ?_)
  intro v s ξ₁ hv hs hξ hvsol v' gen' s' ξ₁' hv' _ _ had' hs' hξ' hvsol'
  have hH' : AssumptionH1 P 𝓕 T ξ₁ gen G α β₁ β₂ L :=
    ⟨hH.measurable, hH.monotone, hH.lipschitz, ⟨hξ, hH.integrable.coeff⟩⟩
  exact Stab.errorSq_le_of_real hT hH' had had' hN ⟨zero_le_one, le_rfl⟩ hs hs' hξ hξ' hW hv hvsol
    hv' hvsol' (Stab.unifConst_pos _ _ _ _ _ _ _ _) fun S => H S (Stab.stepSize_le_of_ge hτ₀ hNN)

end MVFBSDE.Acceptance
