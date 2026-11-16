/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4HorizonRemark
import MVFBSDEContinuous.Horizon.Quantities
import MVFBSDEContinuous.Acceptance.Section4Remark41

/-!
# Remark 4.1 on the horizon `[0, T]`

Proofs of the statements of `MVFBSDEContinuous.PaperSpec.Section4HorizonRemark`. The arguments
of `MVFBSDEContinuous.Acceptance.Section4Remark41` use, of (H.1), only the Lipschitz condition
(H.1)(2) and the integrability (H.1)(3), together with (H.2); they are stated there for a
`BrownianSetting` under these hypotheses alone (`rmkR_vanishing_of_lipschitz`,
`rmkR_rate_decoupling_of_lipschitz`). A solution on `[0, T]` in a finite-horizon setting, read on
the first factor, solves (1.1) in the extension of the space by independent noise
(`BrownianSettingOn.SolvesMVFBSDEOn.extend`), where (H.1)(2), (H.1)(3) and (H.2) hold for the
generator read on the first factor and `R_π` is unchanged
(`BrownianSettingOn.pathRegularity_extend`).
The monotonicity (H.1)(1) is not used, and is not transferred to the extension.
-/

noncomputable section

open MeasureTheory Filter Topology
open LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE.Acceptance

open MVFBSDE.ItoStep MVFBSDE.PathReg

/-- Remark 4.1 (Remark 4.1 of the journal version), the vanishing of the path regularity, on
`[0, T]`. -/
theorem rmkR_vanishing_on : PaperSpec.rmkR_vanishing_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z hsol
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  have key := rmkR_vanishing_of_lipschitz hT (S.extend hT.le B)
    (Bridges.LipschitzH1.compFst (P' := P') hH.lipschitz)
    (S.integrabilityH1_extend hT.le B hH.integrable)
    (Bridges.TimeRegularity.compFst (P' := P') hρ)
    (Bridges.BrownianSettingOn.SolvesMVFBSDEOn.extend S hT B hsol)
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact S.pathRegularity_extend hT B hN hsol.Z_mem.measurable

/-- Remark 4.1 (Remark 4.1 of the journal version), the rate under decoupling fields, on
`[0, T]`. -/
theorem rmkR_rate_decoupling_on : PaperSpec.rmkR_rate_decoupling_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z hsol U V hUY hVZ
    ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  have hXm : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P := fun t ht =>
    ((hsol.X_mem.adapted t ht).mono (S.filtration.le t)).measurable.aemeasurable
  have hUY' : ∀ t ∈ Set.Icc 0 T, (fun p : Ω × Ω' => Y t p.1) =ᵐ[P.prod P']
      fun p => U t (X t p.1) (law (P.prod P') fun p : Ω × Ω' => X t p.1) := by
    intro t ht
    rw [Bridges.law_comp_fst (hXm t ht)]
    exact Bridges.ae_eq_comp_fst (hUY t ht)
  have hVZ' : ∀ t ∈ Set.Icc 0 T, (fun p : Ω × Ω' => Z t p.1) =ᵐ[P.prod P']
      fun p => V t (X t p.1) (law (P.prod P') fun p : Ω × Ω' => X t p.1) := by
    intro t ht
    rw [Bridges.law_comp_fst (hXm t ht)]
    exact Bridges.ae_eq_comp_fst (hVZ t ht)
  obtain ⟨C, hC, N₀, h⟩ := rmkR_rate_decoupling_of_lipschitz hT (S.extend hT.le B)
    (Bridges.LipschitzH1.compFst (P' := P') hH.lipschitz)
    (S.integrabilityH1_extend hT.le B hH.integrable)
    (Bridges.TimeRegularity.compFst (P' := P') hρ)
    (Bridges.BrownianSettingOn.SolvesMVFBSDEOn.extend S hT B hsol) hUY' hVZ' hK₁ hK₂
  refine ⟨C, hC, N₀, fun N hN hNN => ?_⟩
  rw [← S.pathRegularity_extend hT B hN hsol.Z_mem.measurable]
  exact h N hN hNN

end MVFBSDE.Acceptance
