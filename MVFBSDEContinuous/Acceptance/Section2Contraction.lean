/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Contraction
import MVFBSDE.Bridges.Driver
import MVFBSDEContinuous.Acceptance.Section2Justified
import MVFBSDEContinuous.Acceptance.PrintedGaps
import MVFBSDEContinuous.Acceptance.PrintedGapsPositive

/-!
# Proposition 2.4 on `[0, T]` for one grid and one driver, adapted coefficients

* `moc_bwd_imp_original_adapted`: Proposition 2.4 with the solution space of Definition 2.1 on
  `[0, T]`, adapted coefficients, one `N` and one driver, with the constants `C` and `c₀` of
  `moc_bwd_imp_dependence_inherited_adapted`. A literal member is a member of the grid space
  (`Bridges.LiteralInSN.inSN`), so the hypothesis gives unique solvability at `λ₀` in the grid
  space (uniqueness from the estimate of Proposition 2.1) and the grid continuation step gives a
  grid solution `u` at `λ`. That `u` solves (2.3) at `λ₀` with the sources shifted along `u`,
  which are admissible; the hypothesis gives a literal solution at `λ₀` for these sources, whose
  grid tuple agrees with `u` by the estimate of Proposition 2.1, and so solves (2.3) at `λ`.
  Uniqueness at `λ` holds in the grid space, which contains the literal one.
* `moc_bwd_imp_original_adapted_family`: the same for a family of drivers.

No setting is known here in which the hypothesis on `λ₀` holds, so the proposition may be
vacuous. The hypothesis fails at `λ₀ = 0` whenever the filtration carries a driver on `[0, T]`
for the finer grid `π_{(d+2)N}` (`not_literalUniquelySolvable_zero`), in particular on every
Brownian setting in dimension one (`not_literalUniquelySolvable_zero_brownian`), and at every
`λ₀` for adapted generators with (H.1)(2), the part of (H.1)(3) on the coefficients and a
terminal function affine in the state (`not_literalUniquelySolvable_affine`). A filtration
constant on every cell of `π_N` admits literal members built from grid ones
(`Bridges.LiteralInSN.of_inSN`); no instance of the hypotheses on such a filtration is built.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE.Acceptance

/-- **Proposition 2.4 on `[0, T]` with adapted coefficients**, for one grid and one driver. -/
theorem moc_bwd_imp_original_adapted : PaperSpec.moc_bwd_imp_original_adapted := by
  intro n m hn hm T hT G α β₁ β₂ L
  obtain ⟨C, hC, c₀, hc₀, hU, hstep⟩ :=
    moc_bwd_imp_dependence_inherited_adapted n m hn hm T hT G α β₁ β₂ L
  refine ⟨C, hC, c₀, hc₀, hU, fun d hd Ω m0 P hP 𝓕 ξ₀ gen hH had N₀ hN₀ hst N hN hNN W hW
    lam₀ hlam₀ hlit lam hlam => ?_⟩
  have hw := hW.isDrivingMartingale hT.le hN
  have hstab : ∀ l ∈ Set.Icc (0 : ℝ) 1,
      SourceStable P 𝓕 T N G β₁ β₂ l ξ₀ gen (Bridges.gridValues T N W) C := fun l hl =>
    sourceStable_of_stabilityFromAdapted hH.measurable hH.integrable.coeff had hst hN hNN hw hl
      hH.integrable.init
  have hlam₀' : lam₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam₀.1, hlam₀.2.le⟩
  have hgrid₀ : UniquelySolvable P 𝓕 T N G β₁ β₂ lam₀ ξ₀ gen (Bridges.gridValues T N W) :=
    fun s hs => ⟨by
      obtain ⟨X, Y, Z, M, hl, hsol⟩ := (hlit s hs).1
      exact ⟨_, hl.inSN hT.le hN, hsol⟩,
      fun u v hu hsu hv hsv => aeEq_of_sourceStable hT hN (hstab lam₀ hlam₀') hs hu hsu hv hsv⟩
  have hgrid := hstep d hd Ω m0 P hP 𝓕 ξ₀ gen hH had N₀ hN₀ hst N hN hNN _ hw lam₀ hlam₀ hgrid₀
    lam hlam
  intro s hs
  refine ⟨?_, fun X Y Z M X' Y' Z' M' h hsol h' hsol' =>
    (hgrid s hs).2 _ _ (h.inSN hT.le hN) hsol (h'.inSN hT.le hN) hsol'⟩
  obtain ⟨u, hu, hsu⟩ := (hgrid s hs).1
  have hlc : lam₀ + (lam - lam₀) = lam := add_sub_cancel lam₀ lam
  rw [← hlc] at hsu
  have hsu₀ : SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen
      (contSources P T N G β₁ β₂ (lam - lam₀) gen s u) (Bridges.gridValues T N W) u :=
    (solvesLambda_contSources_iff (fun _ => ae_eq_refl _) (fun _ => ae_eq_refl _)
      (fun _ => ae_eq_refl _)).2 hsu
  have hadm : (contSources P T N G β₁ β₂ (lam - lam₀) gen s u).Admissible P 𝓕 T N :=
    contSources_admissible hT hN had hH.lipschitz hH.integrable.coeff hs hu.isAdaptedL2
  obtain ⟨X, Y, Z, M, hl, hsol⟩ := (hlit _ hadm).1
  have he := aeEq_of_sourceStable hT hN (hstab lam₀ hlam₀') hadm hu hsu₀ (hl.inSN hT.le hN) hsol
  refine ⟨X, Y, Z, M, hl, ?_⟩
  rw [← hlc]
  exact (solvesLambda_contSources_iff he.1 he.2.1 he.2.2.1).1 hsol

/-- **Proposition 2.4 on `[0, T]` with adapted coefficients**, for a family of drivers. -/
theorem moc_bwd_imp_original_adapted_family : PaperSpec.moc_bwd_imp_original_adapted_family := by
  intro n m hn hm T hT G α β₁ β₂ L
  obtain ⟨C, hC, c₀, hc₀, hU, h⟩ := moc_bwd_imp_original_adapted n m hn hm T hT G α β₁ β₂ L
  exact ⟨C, hC, c₀, hc₀, hU, fun d hd Ω m0 P hP 𝓕 ξ₀ gen hH had W hW N₀ hN₀ hst N hN hNN =>
    h d hd Ω m0 P hP 𝓕 ξ₀ gen hH had N₀ hN₀ hst N hN hNN (W N) (hW N hN)⟩

/-- On a filtration with a driver on `[0, T]` for `π_N` and one for the finer grid
`π_{(d+2)N}`, (2.3) at `λ = 0` on the grid values of the first is not uniquely solvable in the
solution space of Definition 2.1 on `[0, T]` for all sources. -/
theorem not_literalUniquelySolvable_zero {n m d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 < T)
    (hm : 0 < m) (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N) {W V : ℝ → Ω → Vec d}
    (hW : Bridges.IsContinuousDriver P 𝓕 T N W)
    (hV : Bridges.IsContinuousDriver P 𝓕 T ((N - 1) * (d + 2) + (d + 2)) V)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) :
    ¬ PaperSpec.LiteralUniquelySolvable P 𝓕 T N G β₁ β₂ 0 ξ₀ gen W := fun h =>
  LiteralZero.not_forall_literal_solvable_zero hT hm hd hN hW hV G β₁ β₂ ξ₀ gen
    fun s hs => (h s hs).1

/-- On a Brownian setting in dimension one, for every driver `W` on `[0, T]` for `π_N`, (2.3)
at `λ = 0` on the grid values of `W` is not uniquely solvable in the solution space of
Definition 2.1 on `[0, T]` for all sources. -/
theorem not_literalUniquelySolvable_zero_brownian {n m : ℕ} {Ω : Type}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (S : BrownianSetting P 1)
    {T : ℝ} (hT : 0 < T) (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N) {W : ℝ → Ω → Vec 1}
    (hW : Bridges.IsContinuousDriver P S.filtration T N W) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m 1) :
    ¬ PaperSpec.LiteralUniquelySolvable P S.filtration T N G β₁ β₂ 0 ξ₀ gen W :=
  not_literalUniquelySolvable_zero hT hm one_pos hN hW
    (S.isContinuousDriver_continuousDriver hT (by omega) (S.isDrivingMartingale_gridW hT _))
    G β₁ β₂ ξ₀ gen

/-- On a filtration with a driver on `[0, T]` for `π_N` and one for the finer grid
`π_{(d+2)N}`, for every adapted generator with (H.1)(2), the part of (H.1)(3) on the
coefficients and `g(ω, x, ν) = Γ_ν x + c_ν + g(ω, 0, δ₀)` almost surely, (2.3) at every `λ` on
the grid values of the first driver is not uniquely solvable in the solution space of
Definition 2.1 on `[0, T]` for all sources. -/
theorem not_literalUniquelySolvable_affine {n m d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 < T)
    (hm : 0 < m) (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N) {W V : ℝ → Ω → Vec d}
    (hW : Bridges.IsContinuousDriver P 𝓕 T N W)
    (hV : Bridges.IsContinuousDriver P 𝓕 T ((N - 1) * (d + 2) + (d + 2)) V)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n)
    {gen : Generator Ω n m d} {L : ℝ} (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hint : CoeffIntegrability P 𝓕 T gen)
    (hg : ∀ ν ∈ P2 (Vec n), ∃ (Γ : Vec n →L[ℝ] Vec m) (c : Vec m), ∀ᵐ ω ∂P, ∀ x,
      gen.g ω x ν = Γ x + c + gen.g ω 0 (Measure.dirac 0)) :
    ¬ PaperSpec.LiteralUniquelySolvable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W := fun h =>
  LiteralPositive.not_forall_literal_solvable_affine hT hm hd hN hW hV G β₁ β₂ lam ξ₀ had hlip
    hint hg fun s hs => (h s hs).1

end MVFBSDE.Acceptance
