/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.SquareIntegrability
import MVFBSDEContinuous.Acceptance.Section4Estimates
import MVFBSDEContinuous.Acceptance.Section4DeepBSDE
import MVFBSDEContinuous.Acceptance.Section4Horizon

/-!
# The `ℳ²` reading of (H.1)(3), and terminal square integrability

(H.1)(3) (arXiv v3, lines 1000–1009) asks `b(·, ·, 0, δ₀) ∈ ℳ²`, and likewise for `σ` and `f`,
where `ℳ²` (lines 806–808) is the space of adapted square-integrable processes; the paper does
not say which norm. Read as a process in continuous time, membership is `InM2`: adapted, jointly
measurable, `𝔼 ∫_0^T |φ(t, 0, δ₀)|² dt < ∞`. This is `CoeffIntegrabilityM2`, and with the
initial value `IntegrabilityH1M2`. The Lean statements use the pointwise reading
`CoeffIntegrability` (`φ(t, 0, δ₀) ∈ L²(𝓕_t)` for every `t ∈ [0, T]`), the one the scheme (2.1)
needs at the grid times.

* `integrabilityH1_of_M2`: under (H.2) the `ℳ²` reading implies the pointwise one, so every
  statement of Section 4 (where (H.2) is a hypothesis) holds under the `ℳ²` reading.
* `coeffIntegrabilityM2_of_coeffIntegrability`: under (H.2), the pointwise reading implies the
  `ℳ²` reading for coefficients jointly measurable in `(ω, t)` at the origin.
* `coeffIntegrabilityM2_of_const`, `coeffIntegrability_of_const`: coefficients that are constant
  in `(ω, t)` at the origin satisfy both readings.
* `spikeGen_coeffIntegrabilityM2`, `invGen_coeffIntegrability`: without (H.2) neither reading
  implies the other, for generators.

For the terminal values of grid processes, the time-integral norm of a step process does not
control `U_N`; `𝒮_N` (`InSN`) asks `X_N, Y_N ∈ L²`. For a solution of (2.1) the equation gives
it (`memLp_terminal_of_solvesScheme`). For an arbitrary approximation it does not, but an
approximation whose terminal value is not square integrable has infinite estimator
(`estimator_eq_top_of_not_memLp_X`, `estimator_eq_top_of_not_memLp_Y`), so the three bounds of
Theorem 4.2 with adapted coefficients hold for approximations with only measurable terminal
values (`thm42_bounds_adapted_pre`).
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MVFBSDE

namespace Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ}
  {n m d N : ℕ}

/-- The coefficient part of (H.1)(3) read in `ℳ²`: `t ↦ b(·, t, 0, δ₀)`, `σ(·, t, 0, δ₀)`,
`f(·, t, 0, δ₀)` lie in `ℳ²(0, T)` (`InM2`), and `g(·, 0, δ₀) ∈ L²(𝓕_T)`. -/
structure CoeffIntegrabilityM2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    (gen : Generator Ω n m d) : Prop where
  b : InM2 P 𝓕 T fun t ω => gen.b ω t 0 (Measure.dirac 0)
  σ : InM2 P 𝓕 T fun t ω => gen.σ ω t 0 (Measure.dirac 0)
  f : InM2 P 𝓕 T fun t ω => gen.f ω t 0 (Measure.dirac 0)
  g : MemL2At P (𝓕 T) fun ω => gen.g ω 0 (Measure.dirac 0)

/-- (H.1)(3) read in `ℳ²`: `ξ₀ ∈ L²(𝓕_0)` and `CoeffIntegrabilityM2`. -/
structure IntegrabilityH1M2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) : Prop where
  init : MemL2At P (𝓕 0) ξ₀
  coeff : CoeffIntegrabilityM2 P 𝓕 T gen

section Readings

variable [IsProbabilityMeasure P]

/-- **Under (H.2) the `ℳ²` reading of (H.1)(3) implies the pointwise one.** -/
theorem integrabilityH1_of_M2 (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : IntegrabilityH1M2 P 𝓕 T ξ₀ gen) :
    IntegrabilityH1 P 𝓕 T ξ₀ gen :=
  ⟨h.init, coeffIntegrability_of_inM2 hT hρ h.coeff.b h.coeff.σ h.coeff.f h.coeff.g⟩

/-- (H.1) with its item (3) read in `ℳ²` gives (H.1) as encoded, under (H.2). -/
theorem assumptionH1_of_M2 (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ} {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hm : gen.IsMeasurable (m0 := m0) T)
    (hmono : MonotonicityH1 P T gen G α β₁ β₂) (hlip : LipschitzH1 P T gen L)
    (hint : IntegrabilityH1M2 P 𝓕 T ξ₀ gen) : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L :=
  ⟨hm, hmono, hlip, integrabilityH1_of_M2 hT hρ hint⟩

/-- **Under (H.2) the pointwise reading implies the `ℳ²` reading** for coefficients whose values
at the origin are jointly measurable in `(ω, t)`. -/
theorem coeffIntegrabilityM2_of_coeffIntegrability (hT : 0 ≤ T) {gen : Generator Ω n m d}
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ) (h : CoeffIntegrability P 𝓕 T gen)
    (hb : Measurable fun p : Ω × ℝ =>
      extendByZero T (fun t ω => gen.b ω t 0 (Measure.dirac 0)) p.2 p.1)
    (hσ : Measurable fun p : Ω × ℝ =>
      extendByZero T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) p.2 p.1)
    (hf : Measurable fun p : Ω × ℝ =>
      extendByZero T (fun t ω => gen.f ω t 0 (Measure.dirac 0)) p.2 p.1) :
    CoeffIntegrabilityM2 P 𝓕 T gen := by
  have hδ := dirac_zero_mem_P2 (E := Triple n m d)
  refine ⟨inM2_of_memL2At hT hρ.monotone hρ.map_zero hρ.continuousAt_zero hb h.b ?_,
    inM2_of_memL2At hT hρ.monotone hρ.map_zero hρ.continuousAt_zero hσ h.σ ?_,
    inM2_of_memL2At hT hρ.monotone hρ.map_zero hρ.continuousAt_zero hf h.f ?_, h.g⟩
  · filter_upwards [hρ.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).1
  · filter_upwards [hρ.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).2.1
  · filter_upwards [hρ.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).2.2

omit [IsProbabilityMeasure P] in
lemma measurable_extendByZero_const {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (c : E) : Measurable fun p : Ω × ℝ => extendByZero T (fun _ (_ : Ω) => c) p.2 p.1 := by
  unfold extendByZero
  simp only [Set.indicator_apply]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd) measurable_const
    measurable_const

/-- A process constant in `(ω, t)` lies in `ℳ²(0, T)`. -/
lemma inM2_const {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (c : E) :
    InM2 P 𝓕 T fun _ _ => c := by
  refine ⟨fun _ _ => stronglyMeasurable_const, measurable_extendByZero_const c, ?_⟩
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, measure_univ, mul_one]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) ENNReal.ofReal_lt_top

/-- Coefficients constant in `(ω, t)` at the origin satisfy the `ℳ²` reading of (H.1)(3). -/
theorem coeffIntegrabilityM2_of_const {gen : Generator Ω n m d} (cb : Vec n) (cσ : Mat n d)
    (cf : Vec m) (hb : ∀ ω t, gen.b ω t 0 (Measure.dirac 0) = cb)
    (hσ : ∀ ω t, gen.σ ω t 0 (Measure.dirac 0) = cσ)
    (hf : ∀ ω t, gen.f ω t 0 (Measure.dirac 0) = cf)
    (hg : MemL2At P (𝓕 T) fun ω => gen.g ω 0 (Measure.dirac 0)) :
    CoeffIntegrabilityM2 P 𝓕 T gen := by
  have eb : (fun t ω => gen.b ω t 0 (Measure.dirac 0)) = fun _ _ => cb := by
    funext t ω; exact hb ω t
  have eσ : (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) = fun _ _ => cσ := by
    funext t ω; exact hσ ω t
  have ef : (fun t ω => gen.f ω t 0 (Measure.dirac 0)) = fun _ _ => cf := by
    funext t ω; exact hf ω t
  exact ⟨eb ▸ inM2_const cb, eσ ▸ inM2_const cσ, ef ▸ inM2_const cf, hg⟩

/-- Coefficients constant in `(ω, t)` at the origin satisfy the pointwise reading of (H.1)(3). -/
theorem coeffIntegrability_of_const {gen : Generator Ω n m d} (cb : Vec n) (cσ : Mat n d)
    (cf : Vec m) (hb : ∀ ω t, gen.b ω t 0 (Measure.dirac 0) = cb)
    (hσ : ∀ ω t, gen.σ ω t 0 (Measure.dirac 0) = cσ)
    (hf : ∀ ω t, gen.f ω t 0 (Measure.dirac 0) = cf)
    (hg : MemL2At P (𝓕 T) fun ω => gen.g ω 0 (Measure.dirac 0)) :
    CoeffIntegrability P 𝓕 T gen := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, hg⟩
  · rw [show (fun ω => gen.b ω t 0 (Measure.dirac 0)) = fun _ => cb from funext fun ω => hb ω t]
    exact ⟨stronglyMeasurable_const, memLp_const _⟩
  · rw [show (fun ω => gen.σ ω t 0 (Measure.dirac 0)) = fun _ => cσ from
      funext fun ω => hσ ω t]
    exact ⟨stronglyMeasurable_const, memLp_const _⟩
  · rw [show (fun ω => gen.f ω t 0 (Measure.dirac 0)) = fun _ => cf from funext fun ω => hf ω t]
    exact ⟨stronglyMeasurable_const, memLp_const _⟩

end Readings

section NonImplication

/-- The generator with drift `b(ω, t, θ, μ) = spike(t, ω) e₁` (a variable of infinite second
moment at `t = 0`, `0` at other times) and `σ = f = g = 0`, on `(ℕ, halvingMeasure)`. -/
def spikeGen : Generator ℕ 1 1 1 where
  b n t _ _ := spike t n • EuclideanSpace.single 0 1
  σ _ _ _ _ := 0
  f _ _ _ _ := 0
  g _ _ _ := 0

/-- **Without (H.2) the `ℳ²` reading does not imply the pointwise one.** `spikeGen` satisfies
the `ℳ²` reading of (H.1)(3) on `[0, 1]` and not the pointwise one: its drift at the origin is
not square integrable at `t = 0`, the first grid time. -/
theorem spikeGen_coeffIntegrabilityM2 :
    CoeffIntegrabilityM2 halvingMeasure discreteFiltration 1 spikeGen ∧
      ¬ CoeffIntegrability halvingMeasure discreteFiltration 1 spikeGen := by
  obtain ⟨hM2, hnot⟩ := spike_inM2_not_memL2At
  have hnorm : ∀ x : ℝ, ‖x • (EuclideanSpace.single 0 1 : Vec 1)‖ = ‖x‖ := fun x => by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  refine ⟨⟨⟨fun t _ => measurable_from_nat.stronglyMeasurable, ?_, ?_⟩,
    inM2_const (0 : Mat 1 1), inM2_const (0 : Vec 1),
    ⟨stronglyMeasurable_const, memLp_const _⟩⟩, fun h => ?_⟩
  · have hc : Continuous fun x : ℝ => x • (EuclideanSpace.single 0 1 : Vec 1) :=
      continuous_id.smul continuous_const
    have heq : (fun p : ℕ × ℝ => extendByZero 1
        (fun t n => spikeGen.b n t 0 (Measure.dirac 0)) p.2 p.1) =
        fun p => (extendByZero 1 spike p.2 p.1) • (EuclideanSpace.single 0 1 : Vec 1) := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc (0 : ℝ) 1
      · simp [extendByZero, Set.indicator_of_mem hp, spikeGen]
      · simp [extendByZero, Set.indicator_of_notMem hp]
    rw [heq]
    exact hc.measurable.comp hM2.measurable
  · refine lt_of_le_of_lt (le_of_eq ?_) hM2.sq_integrable
    refine lintegral_congr fun k => setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [spikeGen]
    rw [← ofReal_norm, ← ofReal_norm, hnorm]
  · have h0 := (h.b 0 ⟨le_rfl, zero_le_one⟩).2
    refine hnot ?_
    have h1 : MemLp (fun k : ℕ => ‖spikeGen.b k 0 0 (Measure.dirac 0)‖) 2 halvingMeasure :=
      h0.norm
    simp only [spikeGen, hnorm] at h1
    exact (memLp_norm_iff measurable_from_nat.aestronglyMeasurable).1 h1

/-- The generator with deterministic drift `b(ω, t, θ, μ) = t⁻¹ e₁` (`0` at `t = 0`) and
`σ = f = g = 0`. -/
def invGen (Ω : Type*) : Generator Ω 1 1 1 where
  b _ t _ _ := t⁻¹ • EuclideanSpace.single 0 1
  σ _ _ _ _ := 0
  f _ _ _ _ := 0
  g _ _ _ := 0

/-- **Without (H.2) the pointwise reading does not imply the `ℳ²` reading.** On any probability
space and for any filtration, `invGen` satisfies the pointwise reading of (H.1)(3) on `[0, 1]`
and not the `ℳ²` reading: `𝔼 ∫_0^1 |b(t, 0, δ₀)|² dt = ∞`. -/
theorem invGen_coeffIntegrability (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ m0) :
    CoeffIntegrability P 𝓕 1 (invGen Ω) ∧ ¬ CoeffIntegrabilityM2 P 𝓕 1 (invGen Ω) := by
  obtain ⟨-, -, hnot⟩ := inv_memL2At_not_inM2 P 𝓕
  have hnorm : ∀ x : ℝ, ‖x • (EuclideanSpace.single 0 1 : Vec 1)‖ = ‖x‖ := fun x => by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  refine ⟨⟨fun t _ => ⟨stronglyMeasurable_const, memLp_const _⟩,
    fun t _ => ⟨stronglyMeasurable_const, memLp_const _⟩,
    fun t _ => ⟨stronglyMeasurable_const, memLp_const _⟩,
    ⟨stronglyMeasurable_const, memLp_const _⟩⟩, fun h => hnot ?_⟩
  have hb := h.b
  refine ⟨fun t _ => stronglyMeasurable_const, ?_, ?_⟩
  · unfold extendByZero
    simp only [Set.indicator_apply]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
      (measurable_inv.comp measurable_snd) measurable_const
  · refine lt_of_le_of_lt (le_of_eq ?_) hb.sq_integrable
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [invGen]
    rw [← ofReal_norm, ← ofReal_norm, hnorm]

end NonImplication

section Terminal

variable [IsProbabilityMeasure P] {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
  {W : Fin (N + 1) → Ω → Vec d} {L : ℝ}

/-- The last step `N - 1` of the grid, for `N ≥ 1`. -/
def lastStep (hN : 1 ≤ N) : Fin N := ⟨N - 1, by omega⟩

lemma lastStep_succ (hN : 1 ≤ N) : (lastStep hN).succ = Fin.last N := by
  ext; simp [lastStep]; omega

lemma gridTime_last_eq (hN : 1 ≤ N) : gridTime T N (Fin.last N : ℕ) = T := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [gridTime, stepSize]; field_simp

/-- The forward increment `b(t_i, Θ_i, ℙ_{Θ_i}) τ_N + σ(t_i, Θ_i, ℙ_{Θ_i}) ΔW_i` of (2.1) at a
triple `Θ_i ∈ L²(𝓕_{t_i})` lies in `L²(𝓕_{t_{i+1}})`. -/
lemma memL2At_forwardStep (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N) {Θ : Ω → Triple n m d}
    (hΘ : MemL2At P (𝓕 (gridTime T N i)) Θ) :
    MemL2At P (𝓕 (gridTime T N i.succ)) fun ω =>
      stepSize T N • gen.b ω (gridTime T N i) (Θ ω) (law P Θ)
        + Mat.mulVec (gen.σ ω (gridTime T N i) (Θ ω) (law P Θ)) (increment W i ω) := by
  have ht : gridTime T N i ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hN i.2.le
  have hmono : 𝓕 (gridTime T N i) ≤ 𝓕 (gridTime T N i.succ) :=
    filtration_gridTime_mono hT.le (by simp)
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  exact (((Acceptance.coef_memL2_of gen.b ht had.b hLb hci.b hΘ).mono' hmono).const_smul _).add
    (Reliability.mulVec_increment_memL2 hT hW i
      (Acceptance.coef_memL2_of gen.σ ht had.σ hLσ hci.σ hΘ))

/-- The terminal value `g(X, ℙ_X)` of (2.1) at `X ∈ L²(𝓕_T)` is square integrable. -/
lemma memLp_terminal_g (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L)
    (hci : CoeffIntegrability P 𝓕 T gen) {X : Ω → Vec n} (hX : MemL2At P (𝓕 T) X) :
    MemLp (fun ω => gen.g ω (X ω) (law P X)) 2 P := by
  have hm : StronglyMeasurable[𝓕 T] fun ω => gen.g ω (X ω) (law P X) :=
    (measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P X)) (had.g _ (law_mem_P2 hX.2))
      hX.1.measurable).stronglyMeasurable
  exact memLp_of_isLipschitzW2 (hlip.ae.mono fun _ h => h.2) hci.g.2 hX.2
    (hm.mono (𝓕.le T)).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
lemma meanSq_eq_top_of_not_memLp {E : Type*} [NormedAddCommGroup E] {U : Ω → E}
    (hU : AEStronglyMeasurable U P) (h : ¬ MemLp U 2 P) : meanSq P U = ∞ := by
  by_contra hne
  refine h ⟨hU, ?_⟩
  rw [meanSq_eq_eLpNorm_sq] at hne
  exact lt_top_iff_ne_top.2 fun htop => hne (by rw [htop]; rfl)

/-- **The equation controls the terminal values of a solution.** A tuple whose values before
`N` lie in `L²(𝓕_{t_i})` and which satisfies (2.1), for an adapted generator with (H.1)(2) and
(H.1)(3) read pointwise, has square-integrable terminal values `X_N` and `Y_N`. -/
theorem memLp_terminal_of_solvesScheme (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingale P 𝓕 T N W) {u : Tuple Ω n m d N}
    (hpre : ∀ i : Fin N, MemL2At P (𝓕 (gridTime T N i)) (u.X i.castSucc) ∧
      MemL2At P (𝓕 (gridTime T N i)) (u.Y i.castSucc) ∧
      MemL2At P (𝓕 (gridTime T N i)) (u.Z i))
    (hu : SolvesScheme P T N ξ₀ gen W u) :
    MemLp (u.X (Fin.last N)) 2 P ∧ MemLp (u.Y (Fin.last N)) 2 P := by
  set j := lastStep hN
  have hΘ : MemL2At P (𝓕 (gridTime T N j)) (u.Θ j) :=
    ⟨stronglyMeasurable_tripleMk (hpre j).1.1 (hpre j).2.1.1 (hpre j).2.2.1,
      memLp_tripleMk (hpre j).1.2 (hpre j).2.1.2 (hpre j).2.2.2⟩
  have hF := memL2At_forwardStep hT hN had hlip hci hW j hΘ
  have hmono : 𝓕 (gridTime T N j) ≤ 𝓕 (gridTime T N j.succ) :=
    filtration_gridTime_mono hT.le (by simp)
  set V : Ω → Vec n := fun ω => u.X j.castSucc ω + (stepSize T N •
      gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
    + Mat.mulVec (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω))
  have hV : MemL2At P (𝓕 (gridTime T N j.succ)) V := ((hpre j).1.mono' hmono).add hF
  have hXV : u.X (Fin.last N) =ᵐ[P] V := by
    filter_upwards [hu.forward j] with ω hω
    rw [← lastStep_succ hN]
    change u.X j.succ ω = u.X j.castSucc ω + _
    rw [← hω, increment_apply]
    abel
  have hT' : gridTime T N (j.succ : ℕ) = T := by
    rw [lastStep_succ hN]; exact gridTime_last_eq hN
  have hVT : MemL2At P (𝓕 T) V := hT' ▸ hV
  refine ⟨hV.2.ae_eq hXV.symm, ?_⟩
  have hlaw : law P (u.X (Fin.last N)) = law P V := Measure.map_congr hXV
  refine (memLp_terminal_g had hlip hci hVT).ae_eq ?_
  filter_upwards [hu.terminal, hXV] with ω h1 h2
  rw [h1, h2, hlaw]

/-- **An approximation whose terminal forward value is not square integrable has infinite
estimator**, when its values before `N` lie in `L²(𝓕_{t_i})`. -/
theorem estimator_eq_top_of_not_memLp_X (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingale P 𝓕 T N W) {u : Tuple Ω n m d N}
    (hpre : ∀ i : Fin N, MemL2At P (𝓕 (gridTime T N i)) (u.X i.castSucc) ∧
      MemL2At P (𝓕 (gridTime T N i)) (u.Y i.castSucc) ∧
      MemL2At P (𝓕 (gridTime T N i)) (u.Z i))
    (hXm : AEStronglyMeasurable (u.X (Fin.last N)) P) (hX : ¬ MemLp (u.X (Fin.last N)) 2 P) :
    estimator P T N ξ₀ gen W u = ∞ := by
  set j := lastStep hN
  have hΘ : ∀ k : Fin N, MemL2At P (𝓕 (gridTime T N k)) (u.Θ k) := fun k =>
    ⟨stronglyMeasurable_tripleMk (hpre k).1.1 (hpre k).2.1.1 (hpre k).2.2.1,
      memLp_tripleMk (hpre k).1.2 (hpre k).2.1.2 (hpre k).2.2.2⟩
  have hF : ∀ k : Fin N, MemLp (fun ω => stepSize T N • gen.b ω (gridTime T N k) (u.Θ k ω)
      (law P (u.Θ k)) + Mat.mulVec (gen.σ ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k)))
        (increment W k ω)) 2 P := fun k => (memL2At_forwardStep hT hN had hlip hci hW k (hΘ k)).2
  have hX0 : MemLp (u.X 0) 2 P := by
    have h := (hpre ⟨0, by omega⟩).1.2
    simpa using h
  have hS : MemLp (fun ω => u.X 0 ω + ∑ k ∈ Finset.Iic j,
      (stepSize T N • gen.b ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k))
        + Mat.mulVec (gen.σ ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k))) (increment W k ω)))
      2 P := hX0.add (memLp_finsetSum _ fun k _ => hF k)
  have hterm : meanSq P (fun ω => u.X j.succ ω - u.X 0 ω - ∑ k ∈ Finset.Iic j,
      (stepSize T N • gen.b ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k))
        + Mat.mulVec (gen.σ ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k))) (increment W k ω)))
      = ∞ := by
    rw [lastStep_succ hN]
    refine meanSq_eq_top_of_not_memLp ?_ fun h => hX ?_
    · refine (hXm.sub hS.1).congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.sub_apply]
      abel
    · have := h.add hS
      refine this.ae_eq (ae_of_all _ fun ω => ?_)
      simp only [Pi.add_apply]
      abel
  unfold estimator
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞) = _ := hterm.symm
    _ ≤ ⨆ i : Fin N, meanSq P fun ω => u.X i.succ ω - u.X 0 ω - ∑ k ∈ Finset.Iic i,
          (stepSize T N • gen.b ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k))
            + Mat.mulVec (gen.σ ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k)))
              (increment W k ω)) := le_iSup (f := fun i : Fin N => meanSq P fun ω =>
                u.X i.succ ω - u.X 0 ω - ∑ k ∈ Finset.Iic i,
          (stepSize T N • gen.b ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k))
            + Mat.mulVec (gen.σ ω (gridTime T N k) (u.Θ k ω) (law P (u.Θ k)))
              (increment W k ω))) j
    _ ≤ _ := le_add_right le_add_self

/-- **An approximation whose terminal backward value is not square integrable has infinite
estimator**, when its terminal forward value lies in `L²(𝓕_T)`. -/
theorem estimator_eq_top_of_not_memLp_Y (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen) {u : Tuple Ω n m d N}
    (hX : MemL2At P (𝓕 T) (u.X (Fin.last N)))
    (hYm : AEStronglyMeasurable (u.Y (Fin.last N)) P) (hY : ¬ MemLp (u.Y (Fin.last N)) 2 P) :
    estimator P T N ξ₀ gen W u = ∞ := by
  have hg := memLp_terminal_g had hlip hci hX
  have hterm : meanSq P (fun ω => u.Y (Fin.last N) ω
      - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))) = ∞ := by
    refine meanSq_eq_top_of_not_memLp (hYm.sub hg.1) fun h => hY ?_
    exact (h.add hg).ae_eq (ae_of_all _ fun ω => by simp)
  unfold estimator
  refine top_le_iff.1 ?_
  rw [← hterm]
  exact le_add_right (le_add_right le_add_self)

end Terminal

section Approximations

variable [IsProbabilityMeasure P]

/-- A triple on `π_N` in the class of `𝒮_N^0` with its terminal values only measurable: the
values `X̂_i, Ŷ_i, Ẑ_i`, `i < N`, lie in `L²(𝓕_{t_i})` and `X̂_N, Ŷ_N` are `𝓕_{t_N}`-measurable.
This is what the time-integral norm of `ℳ²` controls for a step process on `π_N`. -/
def InSN0Pre (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) :
    Prop :=
  (∀ i : Fin N, MemL2At P (𝓕 (gridTime T N i)) (Xh i.castSucc) ∧
      MemL2At P (𝓕 (gridTime T N i)) (Yh i.castSucc)) ∧
    GridAdaptedL2 P 𝓕 T N Zh ∧
    StronglyMeasurable[𝓕 (gridTime T N (Fin.last N))] (Xh (Fin.last N)) ∧
    StronglyMeasurable[𝓕 (gridTime T N (Fin.last N))] (Yh (Fin.last N))

lemma inSN0_of_pre {W : Fin (N + 1) → Ω → Vec d} {Xh : Fin (N + 1) → Ω → Vec n}
    {Yh : Fin (N + 1) → Ω → Vec m} {Zh : Fin N → Ω → Mat m d}
    (h : InSN0Pre P 𝓕 T N Xh Yh Zh) (hX : MemLp (Xh (Fin.last N)) 2 P)
    (hY : MemLp (Yh (Fin.last N)) 2 P) : InSN0 P 𝓕 T N W (Tuple.ofTriple Xh Yh Zh) := by
  obtain ⟨hpre, hZ, hXT, hYT⟩ := h
  have h0 := zero_inSN (n := n) (m := m) P 𝓕 T N W
  refine ⟨⟨fun i => ?_, fun i => ?_, hZ, h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩,
    fun _ => ae_of_all _ fun _ => rfl⟩
  · induction i using Fin.lastCases with
    | last => exact ⟨hXT, hX⟩
    | cast k => exact (hpre k).1
  · induction i using Fin.lastCases with
    | last => exact ⟨hYT, hY⟩
    | cast k => exact (hpre k).2

/-- **The three bounds of Theorem 4.2 extend to approximations with measurable terminal
values.** Under the hypotheses of the bounds for `𝒮_N^0` at a step `N ≥ 1`, with an adapted
generator satisfying (H.1)(2) and (H.1)(3) read pointwise, they hold for every triple of
`InSN0Pre`: when its terminal values are not square integrable, `ℰ_π` and `ERR_π` are infinite
(or `R_π` is). -/
theorem bounds_of_inSN0Pre (hT : 0 < T) (hN : 1 ≤ N) {W : Fin (N + 1) → Ω → Vec d}
    (hW : IsDrivingMartingale P 𝓕 T N W) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {L : ℝ}
    (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L)
    (hci : CoeffIntegrability P 𝓕 T gen) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : IsItoIntegrand P 𝓕 T Z)
    {r : ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (h : ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m)
      (Zh : Fin N → Ω → Mat m d), InSN0 P 𝓕 T N W (Tuple.ofTriple Xh Yh Zh) →
        errGrid P 𝓕 T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
            + estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
            + errGrid P 𝓕 T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
            + estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)))
    (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d)
    (hpre : InSN0Pre P 𝓕 T N Xh Yh Zh) :
    errGrid P 𝓕 T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
        + estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)) ∧
      estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)
        ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
          + errGrid P 𝓕 T N X Y Z Xh Yh Zh) ∧
      errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
          + estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)) := by
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  have htop : ∀ a b : ℝ≥0∞, b = ∞ → ENNReal.ofReal C * (a + b) = ∞ := fun a b hb => by
    rw [hb, add_top, ENNReal.mul_top hC0]
  have htop' : ∀ a b : ℝ≥0∞, a = ∞ → ENNReal.ofReal C * (a + b) = ∞ := fun a b ha => by
    rw [ha, top_add, ENNReal.mul_top hC0]
  by_cases hR : pathRegularity P 𝓕 T N X Y Z = ∞
  · refine ⟨?_, ?_, ?_⟩ <;>
      (rw [htop' _ _ (by rw [hR, add_top])]; exact le_top)
  have hR' := lt_top_iff_ne_top.2 hR
  obtain ⟨hXs, hYs, -⟩ := ItoStep.inSN_gridTuple hT hN hX hY hZ hR' W
  have hTN := gridTime_last_eq (T := T) hN
  have hXT : MemLp (X (gridTime T N (Fin.last N))) 2 P := by
    rw [hTN]; exact hXs T ⟨hT.le, le_rfl⟩
  have hYT : MemLp (Y (gridTime T N (Fin.last N))) 2 P := by
    rw [hTN]; exact hYs T ⟨hT.le, le_rfl⟩
  obtain ⟨hp, hZh, hXm, hYm⟩ := hpre
  have hp' : ∀ i : Fin N, MemL2At P (𝓕 (gridTime T N i)) ((Tuple.ofTriple Xh Yh Zh).X i.castSucc)
      ∧ MemL2At P (𝓕 (gridTime T N i)) ((Tuple.ofTriple Xh Yh Zh).Y i.castSucc)
      ∧ MemL2At P (𝓕 (gridTime T N i)) ((Tuple.ofTriple Xh Yh Zh).Z i) :=
    fun i => ⟨(hp i).1, (hp i).2, hZh i⟩
  have hXm' : AEStronglyMeasurable (Xh (Fin.last N)) P := (hXm.mono (𝓕.le _)).aestronglyMeasurable
  have hYm' : AEStronglyMeasurable (Yh (Fin.last N)) P := (hYm.mono (𝓕.le _)).aestronglyMeasurable
  -- the terminal terms of `ERR_π`
  have hgX : meanSq P (fun ω => X (gridTime T N (Fin.last N)) ω - Xh (Fin.last N) ω)
      ≤ errGrid P 𝓕 T N X Y Z Xh Yh Zh := by
    unfold errGrid
    refine le_trans ?_ le_self_add
    exact le_trans le_self_add (le_iSup (fun i : Fin (N + 1) =>
      meanSq P (fun ω => X (gridTime T N i) ω - Xh i ω)
        + meanSq P (fun ω => Y (gridTime T N i) ω - Yh i ω)) (Fin.last N))
  have hgY : meanSq P (fun ω => Y (gridTime T N (Fin.last N)) ω - Yh (Fin.last N) ω)
      ≤ errGrid P 𝓕 T N X Y Z Xh Yh Zh := by
    unfold errGrid
    refine le_trans ?_ le_self_add
    exact le_trans le_add_self (le_iSup (fun i : Fin (N + 1) =>
      meanSq P (fun ω => X (gridTime T N i) ω - Xh i ω)
        + meanSq P (fun ω => Y (gridTime T N i) ω - Yh i ω)) (Fin.last N))
  have hboth : ∀ (_ : estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh) = ∞)
      (_ : errGrid P 𝓕 T N X Y Z Xh Yh Zh = ∞),
      errGrid P 𝓕 T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
          + estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
            + errGrid P 𝓕 T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (r + pathRegularity P 𝓕 T N X Y Z
            + estimator P T N ξ₀ gen W (Tuple.ofTriple Xh Yh Zh)) := by
    intro hE hG
    refine ⟨?_, ?_, ?_⟩
    · rw [htop _ _ hE]; exact le_top
    · rw [htop _ _ hG]; exact le_top
    · rw [htop _ _ hE]; exact le_top
  by_cases hXN : MemLp (Xh (Fin.last N)) 2 P
  · by_cases hYN : MemLp (Yh (Fin.last N)) 2 P
    · exact h Xh Yh Zh (inSN0_of_pre ⟨hp, hZh, hXm, hYm⟩ hXN hYN)
    · have hXL : MemL2At P (𝓕 T) (Xh (Fin.last N)) := ⟨hTN ▸ hXm, hXN⟩
      refine hboth (estimator_eq_top_of_not_memLp_Y had hlip hci (u := Tuple.ofTriple Xh Yh Zh)
        hXL hYm' hYN) (top_le_iff.1 (le_of_eq_of_le ?_ hgY))
      refine (meanSq_eq_top_of_not_memLp (hYT.1.sub hYm') fun hd => hYN ?_).symm
      exact (hYT.sub hd).ae_eq (ae_of_all _ fun ω => by simp)
  · refine hboth (estimator_eq_top_of_not_memLp_X hT hN had hlip hci hW
      (u := Tuple.ofTriple Xh Yh Zh) hp' hXm' hXN) (top_le_iff.1 (le_of_eq_of_le ?_ hgX))
    refine (meanSq_eq_top_of_not_memLp (hXT.1.sub hXm') fun hd => hXN ?_).symm
    exact (hXT.sub hd).ae_eq (ae_of_all _ fun ω => by simp)

end Approximations

section Theorem42

/-- **Theorem 4.2 with adapted coefficients, for approximations with measurable terminal
values.** The three bounds of `Acceptance.thm42_bounds_adapted` hold, with the same constant and
threshold, for every triple of `InSN0Pre` (the terminal values `X̂_N, Ŷ_N` only measurable). -/
theorem thm42_bounds_adapted_pre (n m d : ℕ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (T : ℝ)
    (hT : 0 < T) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ)
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted S.filtration T)
    (ρ : ℝ≥0∞ → ℝ≥0∞) (hρ : TimeRegularity P T gen ρ)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0Pre P S.filtration T N Xh Yh Zh →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) := by
  obtain ⟨C, hC, N₀, h⟩ := Acceptance.thm42_bounds_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G
    α β₁ β₂ L hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN => bounds_of_inSN0Pre hT hN (S.isDrivingMartingale_gridW hT N)
    had hH.lipschitz hH.integrable.coeff hsol.X_mem hsol.Y_mem hsol.Z_mem hC (h N hN hNN)⟩

/-- Theorem 4.2 with adapted coefficients on the horizon `[0, T]`, for approximations with
measurable terminal values: `thm42_bounds_adapted_pre` in a finite-horizon setting. -/
theorem thm42_bounds_adapted_pre_on (n m d : ℕ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (T : ℝ)
    (hT : 0 < T) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ)
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted S.filtration T)
    (ρ : ℝ≥0∞ → ℝ≥0∞) (hρ : TimeRegularity P T gen ρ)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (hsol : SolvesMVFBSDEOn S ξ₀ gen X Y Z) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0Pre P S.filtration T N Xh Yh Zh →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) := by
  obtain ⟨C, hC, N₀, h⟩ := Acceptance.thm42_bounds_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G
    α β₁ β₂ L hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN => bounds_of_inSN0Pre hT hN (S.isDrivingMartingale_gridW hT hN)
    had hH.lipschitz hH.integrable.coeff hsol.X_mem hsol.Y_mem hsol.Z_mem hC (h N hN hNN)⟩

end Theorem42

end Bridges

end MVFBSDE
