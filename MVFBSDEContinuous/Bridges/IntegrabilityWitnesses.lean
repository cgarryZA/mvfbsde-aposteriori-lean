/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.IntegrabilityReading
import MVFBSDE.Examples.TwoCoin
import MVFBSDE.Examples.GrowthGenerator
import MVFBSDE.Examples.LinearGenerator
import MVFBSDE.Examples.FiniteCoin
import MVFBSDE.Examples.FutureCoin
import MVFBSDE.Examples.FutureGrowth
import MVFBSDE.Acceptance.IntroductionClaims
import MVFBSDEContinuous.Examples.ClipGrowth
import MVFBSDEContinuous.Examples.HiddenGrowth
import MVFBSDEContinuous.Examples.BrownianTerminal
import MVFBSDEContinuous.Examples5.LQ

/-!
# The generators of the refutations under the `ℳ²` reading of (H.1)(3)

Each refutation of a printed claim exhibits a generator that satisfies (H.1)(3) read pointwise
(`CoeffIntegrability`). For it to count against the claim under the `ℳ²` reading
(`CoeffIntegrabilityM2`) as well, its coefficients at the origin must lie in `ℳ²(0, T)`. Every
generator family used by a refutation has coefficients at `(θ, μ) = (0, δ₀)` that do not depend
on `(ω, t)`; for such a generator the pointwise reading implies the `ℳ²` one
(`coeffIntegrabilityM2_of_pointwise_const`). This file proves the constancy for each family, so
that each satisfies `CoeffIntegrabilityM2` wherever it satisfies `CoeffIntegrability`.

The families: the zero generator, `signDriftGenerator` (and `futureGenerator`), `growthGenerator`,
`linearGenerator`, `finPeekGenerator`, `peekGenerator`, `cGrowthGenerator`, `couplingGenerator`,
`shiftGenerator`, `clipGrowth` (and `clipGen`), `hiddenGrowth` (and `levelGen`),
`terminalGenerator` and `lqGenerator`.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

namespace Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0} {T : ℝ} {n m d : ℕ}

/-- A generator whose coefficients at the origin do not depend on `(ω, t)` satisfies the `ℳ²`
reading of (H.1)(3) whenever it satisfies the pointwise one. -/
theorem coeffIntegrabilityM2_of_pointwise_const {gen : Generator Ω n m d} (cb : Vec n)
    (cσ : Mat n d) (cf : Vec m) (hb : ∀ ω t, gen.b ω t 0 (Measure.dirac 0) = cb)
    (hσ : ∀ ω t, gen.σ ω t 0 (Measure.dirac 0) = cσ)
    (hf : ∀ ω t, gen.f ω t 0 (Measure.dirac 0) = cf) (h : CoeffIntegrability P 𝓕 T gen) :
    CoeffIntegrabilityM2 P 𝓕 T gen :=
  coeffIntegrabilityM2_of_const cb cσ cf hb hσ hf h.g


theorem zeroGen_coeffIntegrabilityM2 :
    CoeffIntegrabilityM2 P 𝓕 T (Reliability.zeroGen : Generator Ω n m d) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0 (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (Reliability.zeroGen_coeffIntegrability P 𝓕 T)

theorem signDriftGenerator_coeffIntegrabilityM2 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {c : Ω → ℝ}
    (h : CoeffIntegrability P 𝓕 T (signDriftGenerator c)) :
    CoeffIntegrabilityM2 P 𝓕 T (signDriftGenerator c) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0
    (fun _ _ => by simp [signDriftGenerator])
    (fun _ _ => by simp [signDriftGenerator])
    (fun _ _ => by simp [signDriftGenerator]) h

theorem growthGenerator_coeffIntegrabilityM2 {P : Measure CoinSpace} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ (inferInstance : MeasurableSpace CoinSpace)}
    (h : CoeffIntegrability P 𝓕 T growthGenerator) :
    CoeffIntegrabilityM2 P 𝓕 T growthGenerator :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0 (fun _ _ => rfl)
    (fun _ _ => by simp [growthGenerator])
    (fun _ _ => by simp [growthGenerator]) h

theorem linearGenerator_coeffIntegrabilityM2 {k : ℕ}
    (h : CoeffIntegrability P 𝓕 T (linearGenerator Ω k)) :
    CoeffIntegrabilityM2 P 𝓕 T (linearGenerator Ω k) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0
    (fun _ _ => by simp [linearGenerator])
    (fun _ _ => by simp [linearGenerator])
    (fun _ _ => by simp [linearGenerator]) h

theorem finPeekGenerator_coeffIntegrabilityM2 (N : ℕ) :
    CoeffIntegrabilityM2 (finCoinMeasure N) (finCoinFiltration N) T (finPeekGenerator N) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0 (fun _ _ => rfl)
    (fun _ _ => by simp [finPeekGenerator]) (fun _ _ => rfl)
    (finPeekGenerator_coeffIntegrability N T)

theorem peekGenerator_coeffIntegrabilityM2 {P : Measure CoinSpace} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ (inferInstance : MeasurableSpace CoinSpace)}
    (h : CoeffIntegrability P 𝓕 T peekGenerator) :
    CoeffIntegrabilityM2 P 𝓕 T peekGenerator :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0 (fun _ _ => rfl)
    (fun _ _ => by simp [peekGenerator]) (fun _ _ => rfl) h

theorem cGrowthGenerator_coeffIntegrabilityM2 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {c : Ω → ℝ → ℝ} :
    CoeffIntegrabilityM2 P 𝓕 T (cGrowthGenerator c) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0 (fun _ _ => rfl)
    (fun _ _ => by simp [cGrowthGenerator])
    (fun _ _ => by simp [cGrowthGenerator])
    (cGrowthGenerator_coeffIntegrability P 𝓕 T)

theorem couplingGenerator_coeffIntegrabilityM2 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {c : Ω → ℝ → ℝ} :
    CoeffIntegrabilityM2 P 𝓕 T (couplingGenerator c) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0
    (fun _ _ => by simp [couplingGenerator])
    (fun _ _ => by simp [couplingGenerator])
    (fun _ _ => by simp [couplingGenerator])
    (couplingGenerator_coeffIntegrability P 𝓕 T)

theorem shiftGenerator_coeffIntegrabilityM2 {k : ℕ} {h : Ω → Vec k}
    (hc : CoeffIntegrability P 𝓕 T (shiftGenerator (d := d) h)) :
    CoeffIntegrabilityM2 P 𝓕 T (shiftGenerator (d := d) h) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0
    (fun _ _ => by simp [shiftGenerator])
    (fun _ _ => by simp [shiftGenerator])
    (fun _ _ => by simp [shiftGenerator]) hc

theorem clipGrowth_coeffIntegrabilityM2 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {c : Ω → ℝ → ℝ} :
    CoeffIntegrabilityM2 P 𝓕 T (clipGrowth c) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0 (fun _ _ => rfl)
    (fun _ _ => by simp [clipGrowth, clip_zero])
    (fun _ _ => by simp [clipGrowth])
    (clipGrowth_coeffIntegrability P 𝓕 T)

theorem hiddenGrowth_coeffIntegrabilityM2 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {c : Ω → ℝ → ℝ} :
    CoeffIntegrabilityM2 P 𝓕 T (hiddenGrowth c) :=
  coeffIntegrabilityM2_of_pointwise_const 0 0 0
    (fun _ _ => by simp [hiddenGrowth])
    (fun _ _ => by
      have hz : Mat.leftMul hgG.transpose (0 : Mat 1 1) = 0 := by
        rw [← Mat.leftMulL_apply, map_zero]
      simp [hiddenGrowth, clip_zero, hz])
    (fun _ _ => rfl) (hiddenGrowth_coeffIntegrability P 𝓕 T)

theorem terminalGenerator_coeffIntegrabilityM2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : BrownianSetting P 1) {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›}
    (h : CoeffIntegrability P 𝓕 T (terminalGenerator S T)) :
    CoeffIntegrabilityM2 P 𝓕 T (terminalGenerator S T) :=
  coeffIntegrabilityM2_of_pointwise_const 0 (Mat.identity 1) 0
    (fun _ _ => by simp [terminalGenerator])
    (fun _ _ => by simp [terminalGenerator]) (fun _ _ => rfl) h

theorem lqGenerator_coeffIntegrabilityM2 {cα s cx h cg : ℝ}
    (hc : CoeffIntegrability P 𝓕 T (lqGenerator Ω cα s cx h cg)) :
    CoeffIntegrabilityM2 P 𝓕 T (lqGenerator Ω cα s cx h cg) :=
  coeffIntegrabilityM2_of_pointwise_const 0 (oneMat s) 0
    (fun _ _ => by simp [lqGenerator]) (fun _ _ => rfl)
    (fun _ _ => by simp [lqGenerator]) hc

end Bridges

end MVFBSDE
