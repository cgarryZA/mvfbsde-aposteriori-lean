/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.ContExistence

/-!
# The Itô integral on a finite horizon: closedness, and the representation as a family

Two statements about the Itô integral of `IsMatItoIntegralAt` in a finite-horizon setting, which
the existence proof for (1.1) by the continuation method uses.

* `itoIntegral_closed_on_aesm`: `itoIntegral_closed_on` with the limit `J` almost everywhere
  strongly measurable. Without that hypothesis the statement fails: an `L²` limit given only
  through `∫⁻ |J_j - J|² → 0` need not be almost everywhere equal to a measurable function.
* `martingale_representation_on`: the representation of `martingale_representation_cited` as a
  family on `[0, T]`: for `ξ ∈ L²(𝓕_T; ℝ^m)` one `Z ∈ ℳ²` has
  `𝔼[ξ | 𝓕_t] - 𝔼[ξ | 𝓕_0] = ∫_0^t Z dW` at every `t ∈ [0, T]`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-- The Itô integral on a finite horizon is closed under `L²` limits: if `H_j → H` in
`L²(dt ⊗ dP)` on `[0, T]`, `J_j = ∫_0^t H_j dW` and `J_j → J` in `L²(P)` with `J` almost
everywhere strongly measurable, then `J = ∫_0^t H dW`. -/
def itoIntegral_closed_on_aesm : Prop :=
  ∀ (k d : ℕ) (T : ℝ), 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (H : ℕ → ℝ → Ω → Mat k d) (H' : ℝ → Ω → Mat k d)
      (J : ℕ → Ω → Vec k) (J' : Ω → Vec k) (t : ℝ), t ∈ Set.Icc 0 T →
      (∀ j, InM2 P S.filtration T (H j)) → InM2 P S.filtration T H' →
      (∀ j, IsMatItoIntegralAt P S.filtration T S.W (H j) t (J j)) →
      Filter.Tendsto (fun j => ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖H j s ω - H' s ω‖ₑ ^ 2 ∂volume ∂P)
        Filter.atTop (nhds 0) →
      Filter.Tendsto (fun j => ∫⁻ ω, ‖J j ω - J' ω‖ₑ ^ 2 ∂P) Filter.atTop (nhds 0) →
      AEStronglyMeasurable J' P →
      IsMatItoIntegralAt P S.filtration T S.W H' t J'

/-- The martingale representation theorem that Section 4 cites, as a family on `[0, T]`: for
every `ξ ∈ L²(𝓕_T; ℝ^m)` there is `Z ∈ ℳ²` with `𝔼[ξ | 𝓕_t] - 𝔼[ξ | 𝓕_0] = ∫_0^t Z_s dW_s` for
every `t ∈ [0, T]`. -/
def martingale_representation_on : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ : Ω → Vec m), MemL2At P (S.filtration T) ξ →
    ∃ Z : ℝ → Ω → Mat m d, InM2 P S.filtration T Z ∧ ∀ t ∈ Set.Icc 0 T,
      IsMatItoIntegralAt P S.filtration T S.W Z t
        (fun ω => P[ξ | S.filtration t] ω - P[ξ | S.filtration 0] ω)

end MVFBSDE.PaperSpec
