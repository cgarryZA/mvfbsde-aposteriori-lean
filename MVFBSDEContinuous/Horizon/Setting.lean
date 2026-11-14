/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.BrownianExtension
import MVFBSDEContinuous.Equation
import MVFBSDEContinuous.Error

/-!
# The setting of Section 4 on the horizon `[0, T]`

The paper (arXiv v3, lines 2373–2385) poses Section 4 on `[0, T]`: a `d`-dimensional Brownian
motion `W` on `[0, T]`, an initial σ-algebra `𝓕₀` independent of it, the filtration obtained by
augmenting `σ(𝓕₀, W_s : s ≤ t)` by the null sets, and the FBSDE (1.1) with its Itô integrals on
`[0, T]`. This file states these objects for a finite-horizon setting `BrownianSettingOn`, on the
space `Ω` that carries it.

* `BrownianSettingOn.filtration`: `t ↦` the augmentation by the `P`-null sets of
  `𝓕₀ ⊔ σ(W_s : 0 ≤ s ≤ t ∧ T)`.
* `BrownianSettingOn.gridW N`: the values of `W` on the grid `π_N`.
* `IsItoIntegralAt P 𝓕 T w h t J`: `J` is the Itô integral `∫_0^t h_s dw_s`, the `L²` limit of
  the elementary integrals of every sequence of adapted step integrands that converges to `h` in
  `L²(Ω × [0, t])`. `IsMatItoIntegralAt` is the version for an integrand with values in
  `ℝ^{k×d}` against the `d` coordinates of `W`: its row `a` is `∑_j ∫_0^t H^{aj}_s dW^j_s`.
* `SolvesMVFBSDEOn S T ξ₀ gen X Y Z`: `(X, Y, Z)` solves (1.1) on `[0, T]` in the setting `S`,
  with these Itô integrals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

namespace Bridges

namespace BrownianSettingOn

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ} {d : ℕ}
  (S : BrownianSettingOn P T d)

/-- The σ-algebra `σ(W^k_s : k ≤ d, 0 ≤ s ≤ t ∧ T)` of the path up to time `t`. -/
@[reducible] def pathSigma (t : ℝ) : MeasurableSpace Ω :=
  ⨆ k, ⨆ s ∈ Set.Icc 0 (min t T), MeasurableSpace.comap (S.W k s) inferInstance

lemma pathSigma_mono {s t : ℝ} (h : s ≤ t) : S.pathSigma s ≤ S.pathSigma t :=
  iSup_mono fun _ => biSup_mono fun _ hu => ⟨hu.1, hu.2.trans (min_le_min_right T h)⟩

lemma pathSigma_le (t : ℝ) : S.pathSigma t ≤ m0 :=
  iSup_le fun k => iSup₂_le fun s hs =>
    ((S.isBrownian k).measurable s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).comap_le

/-- The filtration `t ↦ 𝓕₀ ⊔ σ(W_s : 0 ≤ s ≤ t ∧ T)` before augmentation. -/
def rawFiltration : Filtration ℝ m0 where
  seq t := S.initial ⊔ S.pathSigma t
  mono' _ _ h := sup_le_sup_left (S.pathSigma_mono h) _
  le' t := sup_le S.initial_le (S.pathSigma_le t)

/-- The filtration of Section 4 on `[0, T]`: the augmentation of `𝓕₀ ⊔ σ(W_s : 0 ≤ s ≤ t ∧ T)`
by the `P`-null sets. -/
def filtration : Filtration ℝ m0 where
  seq t := aug (S.rawFiltration t) m0 P
  mono' _ _ h := aug_mono (S.rawFiltration.mono h)
  le' _ := aug_le

lemma filtration_apply (t : ℝ) : S.filtration t = aug (S.rawFiltration t) m0 P := rfl

lemma measurable_W_filtration (k : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hsT : s ≤ T) :
    Measurable[S.filtration t] (S.W k s) := by
  refine Measurable.of_comap_le (le_trans ?_ (le_aug (S.rawFiltration.le t)))
  refine le_sup_of_le_right (le_trans ?_ (le_iSup _ k))
  exact le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 (min t T)) =>
    MeasurableSpace.comap (S.W k s) inferInstance) s ⟨hs, le_min hst hsT⟩

/-- The motion at time `t`, a random vector in `ℝ^d`. -/
def Wv (t : ℝ) (ω : Ω) : Vec d := WithLp.toLp 2 fun k => S.W k t ω

/-- The values `W_{t_0}, …, W_{t_N}` of the motion on the grid `π_N` of `[0, T]`. -/
def gridW (N : ℕ) (i : Fin (N + 1)) : Ω → Vec d := S.Wv (gridTime T N i)

end BrownianSettingOn

end Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The elementary integral `∑_i ξ_i (w_{t_{i+1} ∧ t} - w_{t_i ∧ t})` of a step integrand
against a real process `w`. -/
def elemIntegral (w : ℝ → Ω → ℝ) {T₀ : ℝ} (G : SimplePredictable Ω T₀) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin G.N, G.ξ i ω * (w (min (G.partition i.succ) t) ω - w (min (G.partition i.castSucc) t) ω)

lemma simpleIntegral_eq_elemIntegral {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianMotion P) {T₀ : ℝ} (G : SimplePredictable Ω T₀) (t : ℝ) :
    simpleIntegral B G t = elemIntegral B.W G t := rfl

/-- `J` is the Itô integral `∫_0^t h_s dw_s` for the filtration `𝓕`: a random variable such
that for every sequence of step integrands on `[0, T]`, adapted to `𝓕`, that converges to `h` in
`L²(Ω × [0, t])`, the elementary integrals at `t` converge to `J` in `L²(Ω)`. -/
def IsItoIntegralAt (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (w : ℝ → Ω → ℝ)
    (h : Ω → ℝ → ℝ) (t : ℝ) (J : Ω → ℝ) : Prop :=
  AEStronglyMeasurable J P ∧ ∀ G : ℕ → SimplePredictable Ω T,
    (∀ n i, StronglyMeasurable[𝓕 ((G n).partition (Fin.castSucc i))] ((G n).ξ i)) →
    Tendsto (fun n => ∫⁻ ω, ∫⁻ s in Set.Icc 0 t, (‖(G n).eval s ω - h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P)
      atTop (𝓝 0) →
    Tendsto (fun n => ∫⁻ ω, (‖elemIntegral w (G n) t ω - J ω‖₊ : ℝ≥0∞) ^ 2 ∂P) atTop (𝓝 0)

/-- `J` is the Itô integral `∫_0^t H_s dW_s ∈ ℝ^k` of an integrand with values in `ℝ^{k×d}`
against the coordinates `W^1, …, W^d`, for the filtration `𝓕`: almost surely its row `a` is
`∑_j J^{aj}`, where `J^{aj}` is the Itô integral of the entry `H^{aj}` (extended by zero outside
`[0, T]`) against `W^j`. -/
def IsMatItoIntegralAt (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) {k d : ℕ}
    (W : Fin d → ℝ → Ω → ℝ) (H : ℝ → Ω → Mat k d) (t : ℝ) (J : Ω → Vec k) : Prop :=
  ∃ Jaj : Fin k → Fin d → Ω → ℝ,
    (∀ a j, IsItoIntegralAt P 𝓕 T (W j) (fun ω s => extendByZero T H s ω (a, j)) t (Jaj a j)) ∧
    J =ᵐ[P] fun ω => WithLp.toLp 2 fun a => ∑ j, Jaj a j ω

variable {P : Measure Ω} {n m d : ℕ}

/-- A solution of the MV-FBSDE (1.1) on `[0, T]` in the finite-horizon setting `S`, with initial
value `ξ₀` and generator `gen`: `X, Y ∈ ℳ²`, `Z` and `σ(·, Θ, ℙ_Θ)` are integrands of the Itô
integral on `[0, T]`, `b(·, Θ, ℙ_Θ)` and `f(·, Θ, ℙ_Θ)` are almost surely integrable on
`[0, T]`, and for every `t ∈ [0, T]`, almost surely,
`X_t = ξ₀ + ∫_0^t b(s, Θ_s, ℙ_{Θ_s}) ds + ∫_0^t σ(s, Θ_s, ℙ_{Θ_s}) dW_s` and
`Y_t = g(X_T, ℙ_{X_T}) + ∫_t^T f(s, Θ_s, ℙ_{Θ_s}) ds - (∫_0^T Z_s dW_s - ∫_0^t Z_s dW_s)`, the
Itô integrals being those of `IsMatItoIntegralAt`. -/
structure SolvesMVFBSDEOn {T : ℝ} (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    Prop where
  X_mem : InM2 P S.filtration T X
  Y_mem : InM2 P S.filtration T Y
  Z_mem : IsItoIntegrand P S.filtration T Z
  σ_mem : IsItoIntegrand P S.filtration T fun s ω =>
    gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))
  b_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  f_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  forward : ∀ t ∈ Set.Icc 0 T, ∃ J : Ω → Vec n,
    IsMatItoIntegralAt P S.filtration T S.W
      (fun s ω => gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) t J ∧
    X t =ᵐ[P] fun ω => ξ₀ ω
      + (∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
      + J ω
  backward : ∀ t ∈ Set.Icc 0 T, ∃ JT Jt : Ω → Vec m,
    IsMatItoIntegralAt P S.filtration T S.W Z T JT ∧
    IsMatItoIntegralAt P S.filtration T S.W Z t Jt ∧
    Y t =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T))
      + (∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
      - (JT ω - Jt ω)

end MVFBSDE
