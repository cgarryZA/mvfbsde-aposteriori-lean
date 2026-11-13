/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.Examples.GrowthGenerator

/-!
# Counterexamples to statements of Section 2 without adapted coefficients

Each theorem has the negation of a proposition of `MVFBSDE.PaperSpec` as its type. The
counterexamples are generators on the coin space that satisfy `AssumptionH1` and are not
adapted, an assumption that (H.1) omits and that the paper's proofs use. The coin filtration is
neither right-continuous nor complete, which the paper assumes, so these counterexamples lie in
the class of the Lean definitions only and are not recorded as refutations of the printed
claims. Each statement fixes the space before its threshold `N₀`, so a counterexample in the
paper's class needs one complete space with a right-continuous filtration that carries a driving
martingale for arbitrarily large `N`: the completed Wiener space of
`MVFBSDEContinuous/Acceptance/PrintedRefutations.lean`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) as stated in Lean,
`PaperSpec.wp_bwd_imp`, is false in the class of the Lean definitions: for the generator
`futureGenerator` (drift `-y + coinSign 2 · x`, reading a coin after the horizon `T = 1`, so
not adapted), which satisfies `AssumptionH1` with the initial value `1`, the scheme (2.1) has no
solution in `𝒮_N` for any `N ≥ 1` with the coin walk. The coin filtration is not
right-continuous or complete, so this is not a counterexample in the paper's class. -/
theorem wp_bwd_imp : ¬ PaperSpec.wp_bwd_imp := by
  intro h
  obtain ⟨N₀, hN₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos CoinSpace
    MeasurableSpace.pi coinMeasure inferInstance coinFiltration oneInit futureGenerator 1 1
    (1 / 2) (1 / 2) 2 (futureGenerator_assumptionH1 1)
  have hW := isDrivingMartingale_coinWalk one_pos hN₀
  obtain ⟨⟨u, hu⟩, -⟩ := hall N₀ hN₀ le_rfl (coinWalk 1 N₀) hW
  exact futureGenerator_no_solution hN₀ hW u hu

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version) as stated in Lean,
`PaperSpec.stab_exp`, is false in the class of the Lean definitions: at `λ₀ = 1`, with the same
non-adapted generator `growthGenerator` in both systems and zero sources, the solutions with
initial values `0` and `1` (the zero tuple and `growTuple N`) have squared error at least `N`,
while the right side is `C`. The coin filtration is not right-continuous or complete, and `σ` is
not shown jointly measurable in `(ω, t)`, so this is not a counterexample in the paper's
class. -/
theorem stab_exp : ¬ PaperSpec.stab_exp := by
  intro h
  obtain ⟨N₀, -, C, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos CoinSpace
    MeasurableSpace.pi coinMeasure inferInstance coinFiltration growthGenerator 1 1 0 (3 / 4) 2
    (growthGenerator_isMeasurable 1) (growthGenerator_monotone _ 1)
    (growthGenerator_lipschitz _ 1) (growthGenerator_integrable 1).coeff
  refine not_errorSq_zero_growTuple_le C N₀ fun N hN hN₀ => ?_
  have key := hall N hN hN₀ (coinWalk 1 N) (isDrivingMartingale_coinWalk one_pos hN) 1
    ⟨zero_le_one, le_rfl⟩ 0 0 0 (zero_inSN _ _ _ _ _) (Sources.zero_admissible _ _ _ _)
    (memL2At_const _)
    (solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (zero_solvesScheme_growthGenerator N _))
    (growTuple N) growthGenerator 0 oneInit (growTuple_inSN N _)
    (growthGenerator_isMeasurable 1) (growthGenerator_integrable 1).coeff
    (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (growTuple_solvesScheme N))
  refine key.trans (le_of_eq ?_)
  have he : meanSq coinMeasure (fun ω => (0 : CoinSpace → Vec 1) ω - oneInit ω) = 1 := by
    have := meanSq_single_one (P := coinMeasure) (-1)
    simp only [neg_one_sq, ENNReal.ofReal_one, neg_smul, one_smul] at this
    simpa [oneInit] using this
  rw [he]
  simp [meanSq]

end MVFBSDE.Acceptance
