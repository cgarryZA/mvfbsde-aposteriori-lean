/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.CondExp
import LevyStochCalc.Brownian.MultidimFiltered
import LevyStochCalc.Brownian.AugmentedFiltration
import Mathlib.Probability.ConditionalExpectation

/-!
# The Brownian setting of Section 4

The setting of Section 4 of the paper (arXiv v3, lines 2373–2379): a `d`-dimensional Brownian
motion `W` and the filtration `𝔽 = (𝓕_t)` obtained by augmenting `σ(𝓕₀, W_s : s ≤ t)` by the
null sets, where the initial σ-algebra `𝓕₀` is independent of `W`.

* `BrownianSetting P d` holds the Brownian motion and the initial σ-algebra.
* `BrownianSetting.filtration` is `𝔽`: the right-continuous version of
  `BrownianSetting.rawFiltration`, `t ↦ 𝓕₀ ⊔ σ(W_s : s ≤ t)`, augmented by the null sets
  (LevyStochCalc's `augFiltration` of `Filtration.rightCont`). It is right-continuous, and every
  coordinate of `W` is a Brownian motion for it (`BrownianSetting.isBrownianFiltration`).
* `BrownianSetting.W t` is `W_t ∈ ℝ^d`, and `BrownianSetting.gridW T N` its values at the grid
  times `t_0, …, t_N`.
* `BrownianSetting.isDrivingMartingale_gridW`: the values of `W` on the grid form a driving
  martingale of (2.1) (`MVFBSDE.IsDrivingMartingale`) for `𝔽`, so that the results of
  Sections 2 and 3 apply to the Brownian grid.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim LevyStochCalc.Probability

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A coordinatewise criterion for conditional expectations of random vectors in a Euclidean
space: `𝔼[f | m] = g` almost surely when `𝔼[f_k | m] = g_k` almost surely for every
coordinate `k`. -/
lemma condExp_euclidean_ae_eq {ι : Type*} [Fintype ι] {P : Measure Ω} {m : MeasurableSpace Ω}
    {f g : Ω → EuclideanSpace ℝ ι} (hf : Integrable f P)
    (h : ∀ k, P[fun ω => f ω k | m] =ᵐ[P] fun ω => g ω k) : P[f | m] =ᵐ[P] g := by
  have h' : ∀ k, (fun ω => P[f | m] ω k) =ᵐ[P] fun ω => g ω k := by
    intro k
    have hk := (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_condExp_comm
      (m := m) hf
    filter_upwards [hk, h k] with ω h1 h2
    simp only [Function.comp_def] at h1
    change (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ) (P[f | m] ω) = _
    rw [h1]
    exact h2
  filter_upwards [ae_all_iff.2 h'] with ω hω
  ext k
  exact hω k

variable (P : Measure Ω) [hP : IsProbabilityMeasure P]

/-- The setting of Section 4: a `d`-dimensional Brownian motion and an initial σ-algebra `𝓕₀`
independent of it. -/
structure BrownianSetting (d : ℕ) where
  /-- The Brownian motion `W = (W^1, …, W^d)`. -/
  motion : MultidimBrownianMotion P d
  /-- The initial σ-algebra `𝓕₀`. -/
  initial : MeasurableSpace Ω
  initial_le : initial ≤ m0
  /-- `𝓕₀` is independent of `σ(W) = σ(W^k_t : k ≤ d, t ∈ ℝ)`. -/
  indep_initial : @Indep Ω initial
    (⨆ k, @sigmaBrownian Ω m0 P hP (@MultidimBrownianMotion.W Ω m0 P hP d motion k)) m0 P

/-- Consecutive grid times differ by the step: `t_{i+1} - t_i = τ_N`. -/
lemma gridTime_succ_sub {T : ℝ} {N : ℕ} (i : Fin N) :
    gridTime T N (i.succ : Fin (N + 1)) - gridTime T N (i.castSucc : Fin (N + 1)) =
      stepSize T N := by
  simp only [gridTime, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

namespace BrownianSetting

variable {P} {d : ℕ} (S : BrownianSetting P d)

/-- The filtration `t ↦ 𝓕₀ ⊔ σ(W_s : s ≤ t)` before augmentation. -/
def rawFiltration : Filtration ℝ m0 where
  seq t := S.initial ⊔ S.motion.naturalFiltration t
  mono' _ _ hst := sup_le_sup_left (S.motion.naturalFiltration.mono hst) _
  le' t := sup_le S.initial_le (S.motion.naturalFiltration.le t)

/-- The filtration `𝔽` of Section 4: the augmentation by the `P`-null sets of the
right-continuous filtration `t ↦ ⋂_{u > t} (𝓕₀ ⊔ σ(W_s : s ≤ u))`. -/
def filtration : Filtration ℝ m0 := augFiltration S.rawFiltration.rightCont P

/-- `𝔽` is right-continuous. -/
lemma isRightContinuous_filtration : S.filtration.IsRightContinuous :=
  isRightContinuous_augFiltration _ _

/-- The Brownian motion at time `t`, a random vector in `ℝ^d`. -/
def W (t : ℝ) (ω : Ω) : Vec d := WithLp.toLp 2 fun k => (S.motion.W k).W t ω

@[simp] lemma W_apply (t : ℝ) (ω : Ω) (k : Fin d) : S.W t ω k = (S.motion.W k).W t ω := rfl

/-- The values `W_{t_0}, …, W_{t_N}` of the Brownian motion on the grid `π_N`. -/
def gridW (T : ℝ) (N : ℕ) (i : Fin (N + 1)) : Ω → Vec d := S.W (gridTime T N i)

/-- `W` is a Brownian motion for `t ↦ 𝓕₀ ⊔ σ(W_s : s ≤ t)`, coordinate by coordinate. -/
theorem isBrownianFiltration_raw (k : Fin d) :
    IsBrownianFiltration (S.motion.W k) S.rawFiltration := by
  have h := S.motion.isBrownianFiltration_natural k
  refine h.of_le_sup (m := fun _ => S.initial)
    (fun t => (h.measurable t).mono le_sup_right le_rfl) (fun _ => S.initial_le)
    (fun s => (sup_comm _ _).le) fun s _ => ?_
  refine indep_of_indep_of_le_right S.indep_initial (sup_le ?_ ?_)
  · exact S.motion.naturalFiltration_le_iSup_sigmaBrownian s
  · exact iSup₂_le fun t _ => (comap_increment_le_sigmaBrownian _ s t).trans
      (le_iSup (fun i => sigmaBrownian (S.motion.W i)) k)

/-- Every coordinate of `W` is a Brownian motion for `𝔽`. -/
theorem isBrownianFiltration (k : Fin d) : IsBrownianFiltration (S.motion.W k) S.filtration :=
  isBrownianFiltration_augFiltration (S.isBrownianFiltration_raw k).rightCont

/-- The filtration `r ↦ 𝓕^{W^l}_r ⊔ σ(W^i : i ≠ l) ⊔ 𝓕₀`: it contains `𝓕₀ ⊔ σ(W_s : s ≤ r)`
and the whole paths of the coordinates other than `l`. -/
def coordFiltration (l : Fin d) : Filtration ℝ m0 where
  seq r := (Martingale.naturalFiltration (S.motion.W l) r ⊔
    ⨆ i ∈ {i : Fin d | i ≠ l}, sigmaBrownian (S.motion.W i)) ⊔ S.initial
  mono' _ _ hrs := sup_le_sup_right (sup_le_sup_right
    ((Martingale.naturalFiltration (S.motion.W l)).mono hrs) _) _
  le' r := sup_le (sup_le ((Martingale.naturalFiltration _).le r)
    (iSup₂_le fun _ _ => sigmaBrownian_le _)) S.initial_le

/-- `W^l` is a Brownian motion for `coordFiltration l`. -/
theorem isBrownianFiltration_coord (l : Fin d) :
    IsBrownianFiltration (S.motion.W l) (S.coordFiltration l) where
  measurable t := ((isBrownianFiltration_natural (S.motion.W l)).measurable t).mono
    (le_sup_left.trans le_sup_left) le_rfl
  indep_future s hs := by
    have hB := (Martingale.naturalFiltration (S.motion.W l)).le s
    have hA : (⨆ i ∈ {i : Fin d | i ≠ l}, sigmaBrownian (S.motion.W i)) ≤ m0 :=
      iSup₂_le fun i _ => sigmaBrownian_le _
    have hCσ : (⨆ t ∈ Set.Ioi s, MeasurableSpace.comap
        (fun ω => (S.motion.W l).W t ω - (S.motion.W l).W s ω) inferInstance)
        ≤ sigmaBrownian (S.motion.W l) :=
      iSup₂_le fun t _ => comap_increment_le_sigmaBrownian _ s t
    have hC := hCσ.trans (sigmaBrownian_le _)
    have h1 := indep_sup_left_of_indep hB hA hC
      ((isBrownianFiltration_natural (S.motion.W l)).indep_future hs)
      (indep_of_indep_of_le_right (indep_iSup_sigmaBrownian_ne S.motion l)
        (sup_le (naturalFiltration_le_sigmaBrownian _ s) hCσ))
    have hσ : ∀ i, sigmaBrownian (S.motion.W i) ≤ ⨆ k, sigmaBrownian (S.motion.W k) :=
      fun i => le_iSup (fun k => sigmaBrownian (S.motion.W k)) i
    exact indep_sup_left_of_indep (sup_le hB hA) S.initial_le hC h1
      (indep_of_indep_of_le_right S.indep_initial (sup_le (sup_le
        ((naturalFiltration_le_sigmaBrownian _ s).trans (hσ l))
        (iSup₂_le fun i _ => hσ i)) (hCσ.trans (hσ l))))

/-- The augmented right-continuous version of `coordFiltration l`. It contains `𝔽` and the
paths of the coordinates other than `l`, and `W^l` is a Brownian motion for it. -/
def bigFiltration (l : Fin d) : Filtration ℝ m0 :=
  augFiltration (S.coordFiltration l).rightCont P

lemma rawFiltration_le_coordFiltration (l : Fin d) (r : ℝ) :
    S.rawFiltration r ≤ S.coordFiltration l r := by
  refine sup_le le_sup_right (le_sup_of_le_left ?_)
  rw [MultidimBrownianMotion.naturalFiltration_apply]
  refine iSup_le fun i => ?_
  by_cases hil : i = l
  · subst hil; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun i (_ : i ∈ {i : Fin d | i ≠ l}) =>
      sigmaBrownian (S.motion.W i)) i hil (naturalFiltration_le_sigmaBrownian _ r))

lemma filtration_le_bigFiltration (l : Fin d) (s : ℝ) :
    S.filtration s ≤ S.bigFiltration l s := by
  change aug (S.rawFiltration.rightCont (max s 0)) m0 P ≤
    aug ((S.coordFiltration l).rightCont (max s 0)) m0 P
  refine aug_mono ?_
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT, Filtration.rightCont_eq_of_neBot_nhdsGT]
  exact iInf₂_mono fun u _ => S.rawFiltration_le_coordFiltration l u

lemma comap_increment_le_bigFiltration {k l : Fin d} (hkl : k ≠ l) (s t : ℝ) :
    MeasurableSpace.comap (fun ω => (S.motion.W k).W t ω - (S.motion.W k).W s ω) inferInstance
      ≤ S.bigFiltration l s := by
  refine le_trans ?_ (le_augFiltration _ P s)
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  refine le_iInf₂ fun u _ => ?_
  refine le_sup_of_le_left (le_sup_of_le_right ?_)
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ {i : Fin d | i ≠ l}) =>
    sigmaBrownian (S.motion.W i)) k hkl (comap_increment_le_sigmaBrownian _ s t)

/-- The increment `W^l_t - W^l_s`, `0 ≤ s < t`, is independent of `bigFiltration l s`. -/
theorem indep_bigFiltration (l : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Indep (S.bigFiltration l s)
      (MeasurableSpace.comap (fun ω => (S.motion.W l).W t ω - (S.motion.W l).W s ω)
        inferInstance) P :=
  (isBrownianFiltration_augFiltration (S.isBrownianFiltration_coord l).rightCont).indep hs hst

lemma memLp_increment (k : Fin d) (s t : ℝ) :
    MemLp (fun ω => (S.motion.W k).W t ω - (S.motion.W k).W s ω) 2 P :=
  (Martingale.brownianMotion_memLp_2 _ t).sub (Martingale.brownianMotion_memLp_2 _ s)

lemma integral_increment_sq (k : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∫ ω, ((S.motion.W k).W t ω - (S.motion.W k).W s ω) ^ 2 ∂P = t - s := by
  have hmeas : Measurable fun ω => (S.motion.W k).W t ω - (S.motion.W k).W s ω :=
    ((S.motion.W k).measurable_eval t).sub ((S.motion.W k).measurable_eval s)
  rw [show ∫ ω, ((S.motion.W k).W t ω - (S.motion.W k).W s ω) ^ 2 ∂P
      = ∫ x, x ^ 2 ∂(P.map fun ω => (S.motion.W k).W t ω - (S.motion.W k).W s ω) from
    (integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm,
    (S.motion.W k).increment_gaussian hs hst, Martingale.gaussianReal_second_moment]
  rfl

lemma integral_increment (k : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∫ ω, ((S.motion.W k).W t ω - (S.motion.W k).W s ω) ∂P = 0 := by
  rw [← integral_condExp (S.filtration.le s)]
  refine (integral_congr_ae ((S.isBrownianFiltration k).condExp_increment_eq_zero hs hst)).trans
    ?_
  simp

/-- `𝔼[(W^l_t - W^l_s)² | 𝓕_s] = t - s` for `0 ≤ s < t`. -/
lemma condExp_increment_sq (l : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    P[fun ω => ((S.motion.W l).W t ω - (S.motion.W l).W s ω) *
        ((S.motion.W l).W t ω - (S.motion.W l).W s ω) | S.filtration s] =ᵐ[P] fun _ => t - s := by
  have hmeas : Measurable fun ω => (S.motion.W l).W t ω - (S.motion.W l).W s ω :=
    ((S.motion.W l).measurable_eval t).sub ((S.motion.W l).measurable_eval s)
  have hsm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω => (S.motion.W l).W t ω - (S.motion.W l).W s ω) inferInstance]
      (fun ω => ((S.motion.W l).W t ω - (S.motion.W l).W s ω) *
        ((S.motion.W l).W t ω - (S.motion.W l).W s ω)) := by
    have hc : Measurable[MeasurableSpace.comap
        (fun ω => (S.motion.W l).W t ω - (S.motion.W l).W s ω) inferInstance]
        (fun ω => (S.motion.W l).W t ω - (S.motion.W l).W s ω) := comap_measurable _
    exact (hc.mul hc).stronglyMeasurable
  have h := condExp_indep_eq hmeas.comap_le (S.filtration.le s) hsm
    ((S.isBrownianFiltration l).indep hs hst).symm
  filter_upwards [h] with ω hω
  rw [hω, ← S.integral_increment_sq l hs hst]
  simp only [sq]

/-- `𝔼[(W^k_t - W^k_s)(W^l_t - W^l_s) | 𝓕_s] = 0` for `k ≠ l` and `0 ≤ s < t`. -/
lemma condExp_increment_mul_of_ne {k l : Fin d} (hkl : k ≠ l) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) :
    P[fun ω => ((S.motion.W k).W t ω - (S.motion.W k).W s ω) *
        ((S.motion.W l).W t ω - (S.motion.W l).W s ω) | S.filtration s] =ᵐ[P] fun _ => 0 := by
  set Dk : Ω → ℝ := fun ω => (S.motion.W k).W t ω - (S.motion.W k).W s ω
  set Dl : Ω → ℝ := fun ω => (S.motion.W l).W t ω - (S.motion.W l).W s ω
  have hDl : Measurable Dl :=
    ((S.motion.W l).measurable_eval t).sub ((S.motion.W l).measurable_eval s)
  have hDk_sm : StronglyMeasurable[S.bigFiltration l s] Dk :=
    (Measurable.of_comap_le (S.comap_increment_le_bigFiltration hkl s t)).stronglyMeasurable
  have hDl_sm : StronglyMeasurable[MeasurableSpace.comap Dl inferInstance] Dl :=
    (comap_measurable Dl).stronglyMeasurable
  have hDl0 : P[Dl | S.bigFiltration l s] =ᵐ[P] 0 := by
    have h := condExp_indep_eq hDl.comap_le ((S.bigFiltration l).le s) hDl_sm
      (S.indep_bigFiltration l hs hst).symm
    filter_upwards [h] with ω hω
    rw [hω]
    exact S.integral_increment l hs hst
  have hprod : Integrable (Dk * Dl) P :=
    (S.memLp_increment k s t).integrable_mul (S.memLp_increment l s t)
  have hpull := condExp_mul_of_stronglyMeasurable_left hDk_sm hprod
    ((S.memLp_increment l s t).integrable one_le_two)
  have hH : P[Dk * Dl | S.bigFiltration l s] =ᵐ[P] 0 := by
    filter_upwards [hpull, hDl0] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
    simp
  have htower := condExp_condExp_of_le (f := Dk * Dl) (S.filtration_le_bigFiltration l s)
    ((S.bigFiltration l).le s) (μ := P)
  change P[Dk * Dl | S.filtration s] =ᵐ[P] fun _ => 0
  refine htower.symm.trans ?_
  refine (condExp_congr_ae hH).trans ?_
  rw [condExp_zero]
  rfl

lemma measurable_W (t : ℝ) : Measurable (S.W t) :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_lambda _ fun k => (S.motion.W k).measurable_eval t)

lemma memLp_W (t : ℝ) : MemLp (S.W t) 2 P := by
  have hm : Measurable (S.W t) := S.measurable_W t
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  have h : (fun ω => ‖S.W t ω‖ ^ 2) = fun ω => ∑ k, (S.motion.W k).W t ω ^ 2 := by
    funext ω
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [h]
  exact integrable_finsetSum _ fun k _ => Martingale.brownianMotion_sq_integrable _ t

lemma stronglyMeasurable_W (t : ℝ) : StronglyMeasurable[S.filtration t] (S.W t) := by
  have h : Measurable[S.filtration t] fun ω (k : Fin d) => (S.motion.W k).W t ω :=
    @measurable_pi_lambda _ _ _ (S.filtration t) _ _ fun k =>
      (S.isBrownianFiltration k).measurable t
  have h2 : Measurable[S.filtration t] (S.W t) := (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp h
  exact h2.stronglyMeasurable

/-- **The bridge to Sections 2 and 3.** For `T > 0`, the values of the Brownian motion on the grid
`π_N` form a driving martingale for `𝔽`: square integrable, adapted, a martingale for the grid
σ-algebras, with `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d`. -/
theorem isDrivingMartingale_gridW {T : ℝ} (hT : 0 < T) (N : ℕ) :
    IsDrivingMartingale P S.filtration T N (S.gridW T N) := by
  have hnn : ∀ k : ℕ, 0 ≤ gridTime T N k := fun k =>
    mul_nonneg k.cast_nonneg (div_nonneg hT.le N.cast_nonneg)
  have hlt : ∀ i : Fin N, gridTime T N (i.castSucc : Fin (N + 1)) <
      gridTime T N (i.succ : Fin (N + 1)) := by
    intro i
    have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
    have := gridTime_succ_sub (T := T) i
    have hτ : 0 < stepSize T N := div_pos hT hN
    linarith
  have hmart : IsGridMartingale P S.filtration T N (S.gridW T N) := by
    refine ⟨fun i => S.stronglyMeasurable_W _, fun i => (S.memLp_W _).integrable one_le_two,
      fun i => ?_⟩
    refine condExp_euclidean_ae_eq ((S.memLp_W _).integrable one_le_two) fun k => ?_
    exact (S.isBrownianFiltration k).condExp_eq (hnn _) (hlt i).le
  refine ⟨fun i => ⟨S.stronglyMeasurable_W _, S.memLp_W _⟩, hmart, fun i => ?_⟩
  have hint : Integrable (fun ω => Mat.outer (increment (S.gridW T N) i ω)
      (increment (S.gridW T N) i ω)) P := by
    have hw : MemLp (increment (S.gridW T N) i) 2 P := (S.memLp_W _).sub (S.memLp_W _)
    refine Integrable.mono' hw.norm.integrable_sq
      ((continuous_outer_self d).comp_aestronglyMeasurable hw.1) (ae_of_all _ fun ω => ?_)
    simpa [sq] using norm_outer_le (increment (S.gridW T N) i ω) (increment (S.gridW T N) i ω)
  refine condExp_euclidean_ae_eq hint fun ⟨a, b⟩ => ?_
  have hentry : (fun ω => Mat.outer (increment (S.gridW T N) i ω)
      (increment (S.gridW T N) i ω) (a, b)) = fun ω =>
      ((S.motion.W a).W (gridTime T N (i.succ : Fin (N + 1))) ω
        - (S.motion.W a).W (gridTime T N (i : ℕ)) ω) *
      ((S.motion.W b).W (gridTime T N (i.succ : Fin (N + 1))) ω
        - (S.motion.W b).W (gridTime T N (i : ℕ)) ω) := rfl
  rw [hentry]
  by_cases hab : a = b
  · subst hab
    filter_upwards [S.condExp_increment_sq a (s := gridTime T N (i : ℕ))
      (t := gridTime T N (i.succ : ℕ)) (hnn _) (hlt i)] with ω hω
    rw [hω, ← Fin.val_castSucc i, gridTime_succ_sub i]
    simp [Mat.identity]
  · filter_upwards [S.condExp_increment_mul_of_ne hab (s := gridTime T N (i : ℕ))
      (t := gridTime T N (i.succ : ℕ)) (hnn _) (hlt i)] with ω hω
    rw [hω]
    simp [Mat.identity, hab]

end BrownianSetting

end MVFBSDE
