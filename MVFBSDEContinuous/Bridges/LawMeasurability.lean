/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ProgressiveSigma

/-!
# Adaptedness of the diffusion jointly in the law

`Generator.IsMeasurableLawσ` asks two things of the diffusion: joint measurability in all its
arguments (`joint`), and, at each fixed time `t ∈ [0, T]`, `𝓕_t ⊗ 𝓑 ⊗ 𝒢`-measurability in
`(ω, θ, μ)`, where `𝒢` is the σ-algebra on `𝒫₂` induced by the evaluations `μ ↦ μ(A)`
(`adapted`). The second follows from the first, from adaptedness at each fixed law
(`Generator.IsAdapted`) and from the almost sure Lipschitz continuity in the law of (H.1)(2),
when the filtration contains the null sets.

The argument approximates laws. Every `μ ∈ 𝒫₂(ℝ^ι)` is moved to the grid of mesh `1 / (j + 1)`
on the box `[-(j + 1), j + 1)^ι` (the mass outside the box to `0`), and the masses of the cells
are rounded down to multiples of `1 / M_j`, the remainder going to `0`. The rounded laws form
one countable family, the index of the rounded law depends measurably on `μ` for `𝒢` (through
finitely many evaluations `μ(cell)`), and an explicit coupling bounds the `𝒲₂`-distance. Along
this approximation the diffusion is, off the exceptional null set of (H.1)(2), the limit of
functions measurable for `𝓕_t ⊗ 𝓑 ⊗ 𝒢`; on the null set, joint measurability suffices.

* `discreteLaw`, `wasserstein2_discreteLaw_le`: a law close in `𝒲₂` to a discrete law.
* `exists_seq_tendsto_wasserstein2`, `P2Law.hasW2Approx`: the countable approximation of
  `𝒫₂(ℝ^ι)`, with indices measurable for the evaluation σ-algebra.
* `Generator.isMeasurableLawσ_of_isAdapted`: joint measurability, `Generator.IsAdapted` and
  (H.1)(2) give `Generator.IsMeasurableLawσ`.
* `SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE_of_isAdapted`,
  `PaperSpec.time_error_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσ`,
  `PaperSpec.a_posterior_conts_errGrid_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσ`.

The σ-algebra on `𝒫₂` in `Generator.IsJointlyMeasurableLawσ` is the evaluation σ-algebra `𝒢`;
the paper's is the Borel σ-algebra of `𝒲₂`, which is not formalised here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Function (onFun)

namespace MVFBSDE

section Discrete

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {G : Type*} [Fintype G]

/-- The law `∑_g r_g δ_{c_g} + (1 - ∑_g r_g) δ_0` with finitely many atoms. -/
def discreteLaw (c : G → E) (r : G → ℝ≥0∞) : Measure E :=
  ∑ g, r g • Measure.dirac (c g) + (1 - ∑ g, r g) • Measure.dirac 0

/-- A discrete law with weights of sum at most one lies in `𝒫₂`. -/
lemma discreteLaw_mem_P2 (c : G → E) {r : G → ℝ≥0∞} (hr : ∑ g, r g ≤ 1) :
    discreteLaw c r ∈ P2 E := by
  have hr' : ∀ g, r g ≠ ∞ := fun g => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ g)).trans hr)
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [discreteLaw, Measure.coe_add, Measure.coe_finsetSum, Measure.coe_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact add_tsub_cancel_of_le hr
  · rw [discreteLaw, lintegral_add_measure, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun g _ =>
      ENNReal.mul_lt_top (hr' g).lt_top (by simp), ENNReal.mul_lt_top ?_ (by simp)⟩
    exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
/-- The mass of a finite disjoint union. -/
lemma sum_measure_eq_iUnion {μ : Measure E} {A : G → Set E} (hA : ∀ g, MeasurableSet (A g))
    (hdisj : Pairwise (onFun Disjoint A)) : ∑ g, μ (A g) = μ (⋃ g, A g) := by
  rw [measure_iUnion hdisj hA, tsum_fintype]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
/-- The second marginal of `μ|_A` pushed forward by `x ↦ (x, y)`, on a measurable set. -/
lemma map_restrict_prodMk_snd (μ : Measure E) (A : Set E) (y : E) {s : Set E}
    (hs : MeasurableSet s) :
    ((μ.restrict A).map fun x => (x, y)) (Prod.snd ⁻¹' s) = s.indicator 1 y * μ A := by
  rw [Measure.map_apply (show Measurable fun x : E => (x, y) from
    measurable_id.prodMk measurable_const) (measurable_snd hs)]
  by_cases hy : y ∈ s
  · have : (fun x : E => (x, y)) ⁻¹' (Prod.snd ⁻¹' s) = Set.univ := by ext; simp [hy]
    rw [this, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Set.indicator_of_mem hy, Pi.one_apply, one_mul]
  · have : (fun x : E => (x, y)) ⁻¹' (Prod.snd ⁻¹' s) = ∅ := by ext; simp [hy]
    rw [this, measure_empty, Set.indicator_of_notMem hy, zero_mul]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
/-- The first marginal of `μ|_A` pushed forward by `x ↦ (x, y)`, on a measurable set. -/
lemma map_restrict_prodMk_fst (μ : Measure E) (A : Set E) (y : E) {s : Set E}
    (hs : MeasurableSet s) :
    ((μ.restrict A).map fun x => (x, y)) (Prod.fst ⁻¹' s) = μ (s ∩ A) := by
  rw [Measure.map_apply (show Measurable fun x : E => (x, y) from
    measurable_id.prodMk measurable_const) (measurable_fst hs)]
  have : (fun x : E => (x, y)) ⁻¹' (Prod.fst ⁻¹' s) = s := by ext; simp
  rw [this, Measure.restrict_apply hs]

/-- A law in `𝒫₂` is `𝒲₂`-close to the discrete law with atoms `c_g` and weights `r_g`, when
`r_g ≤ μ(A_g) ≤ r_g + δ` for disjoint cells `A_g` on which `|x - c_g|² ≤ a` and `|x|² ≤ b`. -/
lemma wasserstein2_discreteLaw_le {μ : Measure E} [IsProbabilityMeasure μ] {A : G → Set E}
    (hA : ∀ g, MeasurableSet (A g)) (hdisj : Pairwise (onFun Disjoint A)) (c : G → E)
    {r : G → ℝ≥0∞} (hr : ∀ g, r g ≤ μ (A g)) {a b δ : ℝ≥0∞}
    (hδ : ∀ g, μ (A g) - r g ≤ δ)
    (ha : ∀ g, ∀ x ∈ A g, ‖x - c g‖ₑ ^ 2 ≤ a) (hb : ∀ g, ∀ x ∈ A g, ‖x‖ₑ ^ 2 ≤ b) :
    wasserstein2 μ (discreteLaw c r) ≤
      (a + (∫⁻ x in (⋃ g, A g)ᶜ, ‖x‖ₑ ^ 2 ∂μ) + Fintype.card G * (b * δ)) ^ (1 / 2 : ℝ) := by
  set U := ⋃ g, A g with hUdef
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  set w : G → ℝ≥0∞ := fun g => μ (A g) with hwdef
  set p : G → ℝ≥0∞ := fun g => r g / w g with hpdef
  have hp1 : ∀ g, p g ≤ 1 := fun g => ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hr g)
  have hpw : ∀ g, p g * w g = r g := fun g =>
    ENNReal.div_mul_cancel' (fun h => le_antisymm (h ▸ hr g) zero_le)
      (fun h => absurd h (measure_ne_top μ _))
  have h1pw : ∀ g, (1 - p g) * w g = w g - r g := fun g => by
    rw [ENNReal.sub_mul (fun _ _ => measure_ne_top μ _), one_mul, hpw]
  have hmk : ∀ y : E, Measurable fun x : E => (x, y) := fun y =>
    measurable_id.prodMk measurable_const
  set π : Measure (E × E) := ∑ g, (p g • (μ.restrict (A g)).map (fun x => (x, c g)) +
      (1 - p g) • (μ.restrict (A g)).map (fun x => (x, (0 : E)))) +
    (μ.restrict Uᶜ).map (fun x => (x, (0 : E))) with hπdef
  have hsumw : ∑ g, w g = μ U := sum_measure_eq_iUnion hA hdisj
  -- the first marginal
  have hfst : π.map Prod.fst = μ := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    simp only [hπdef, Measure.coe_add, Measure.coe_finsetSum, Measure.coe_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_restrict_prodMk_fst _ _ _ hs]
    have h1 : ∀ g, p g * μ (s ∩ A g) + (1 - p g) * μ (s ∩ A g) = μ (s ∩ A g) := fun g => by
      rw [← add_mul, add_tsub_cancel_of_le (hp1 g), one_mul]
    simp only [h1]
    rw [sum_measure_eq_iUnion (fun g => hs.inter (hA g))
      (fun g g' h => (hdisj h).mono Set.inter_subset_right Set.inter_subset_right),
      ← Set.inter_iUnion, ← Set.sdiff_eq, measure_inter_add_sdiff _ hU]
  have hπprob : IsProbabilityMeasure π := by
    constructor
    have := congrArg (fun ν : Measure E => ν Set.univ) hfst
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at this
    exact this
  -- the second marginal
  have hsnd : π.map Prod.snd = discreteLaw c r := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs]
    simp only [hπdef, discreteLaw, Measure.coe_add, Measure.coe_finsetSum, Measure.coe_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_restrict_prodMk_snd _ _ _ hs, Measure.dirac_apply' _ hs]
    have h1 : ∀ g, p g * (s.indicator 1 (c g) * μ (A g)) +
        (1 - p g) * (s.indicator 1 0 * μ (A g)) =
        r g * s.indicator 1 (c g) + (w g - r g) * s.indicator 1 0 := fun g => by
      calc p g * (s.indicator 1 (c g) * μ (A g)) + (1 - p g) * (s.indicator 1 0 * μ (A g))
          = s.indicator 1 (c g) * (p g * w g) + s.indicator 1 0 * ((1 - p g) * w g) := by
            simp only [hwdef]; ring
        _ = _ := by rw [hpw, h1pw]; ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hrle : ∑ g, r g ≤ 1 := (Finset.sum_le_sum fun g _ => hr g).trans
      (hsumw ▸ prob_le_one)
    have hrne : ∑ g, r g ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hrle
    have hkey : ∑ g, (w g - r g) + μ Uᶜ = 1 - ∑ g, r g := by
      refine ENNReal.eq_sub_of_add_eq hrne ?_
      rw [add_right_comm, ← Finset.sum_add_distrib]
      have hc : ∀ g, w g - r g + r g = w g := fun g => tsub_add_cancel_of_le (hr g)
      simp only [hc]
      rw [hsumw, measure_add_measure_compl hU, measure_univ]
    rw [← hkey, add_mul, add_assoc, mul_comm (μ Uᶜ)]
  -- the transport cost
  have hcost : ∫⁻ q, ‖q.1 - q.2‖ₑ ^ 2 ∂π ≤
      a + (∫⁻ x in Uᶜ, ‖x‖ₑ ^ 2 ∂μ) + Fintype.card G * (b * δ) := by
    have hf : Measurable fun q : E × E => ‖q.1 - q.2‖ₑ ^ 2 :=
      ((measurable_fst.sub measurable_snd).enorm).pow_const 2
    rw [hπdef, lintegral_add_measure, lintegral_finsetSum_measure]
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_map hf (hmk _), sub_zero]
    have hI1 : ∀ g, p g * ∫⁻ x in A g, ‖x - c g‖ₑ ^ 2 ∂μ ≤ a * w g := fun g =>
      calc p g * ∫⁻ x in A g, ‖x - c g‖ₑ ^ 2 ∂μ ≤ 1 * ∫⁻ x in A g, a ∂μ :=
            mul_le_mul' (hp1 g) (setLIntegral_mono measurable_const (ha g))
        _ = a * w g := by rw [one_mul, setLIntegral_const]
    have hI2 : ∀ g, (1 - p g) * ∫⁻ x in A g, ‖x‖ₑ ^ 2 ∂μ ≤ b * δ := fun g =>
      calc (1 - p g) * ∫⁻ x in A g, ‖x‖ₑ ^ 2 ∂μ ≤ (1 - p g) * ∫⁻ x in A g, b ∂μ :=
            mul_le_mul' le_rfl (setLIntegral_mono measurable_const (hb g))
        _ = b * (w g - r g) := by rw [setLIntegral_const, mul_left_comm, h1pw]
        _ ≤ b * δ := mul_le_mul' le_rfl (hδ g)
    calc ∑ g, (p g * ∫⁻ x in A g, ‖x - c g‖ₑ ^ 2 ∂μ + (1 - p g) * ∫⁻ x in A g, ‖x‖ₑ ^ 2 ∂μ)
          + ∫⁻ x in Uᶜ, ‖x‖ₑ ^ 2 ∂μ
        ≤ ∑ g, (a * w g + b * δ) + ∫⁻ x in Uᶜ, ‖x‖ₑ ^ 2 ∂μ :=
          add_le_add (Finset.sum_le_sum fun g _ => add_le_add (hI1 g) (hI2 g)) le_rfl
      _ = a * μ U + (∫⁻ x in Uᶜ, ‖x‖ₑ ^ 2 ∂μ) + Fintype.card G * (b * δ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumw, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ a + (∫⁻ x in Uᶜ, ‖x‖ₑ ^ 2 ∂μ) + Fintype.card G * (b * δ) := by
          gcongr
          exact (mul_le_mul' le_rfl prob_le_one).trans (mul_one a).le
  have hπc : π ∈ couplings μ (discreteLaw c r) := ⟨hπprob, hfst, hsnd⟩
  exact (iInf₂_le π hπc).trans (ENNReal.rpow_le_rpow hcost (by norm_num))

end Discrete

section Grid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indices `g ∈ ℤ^ι` with `-(j + 1)² ≤ g_i < (j + 1)²` of the grid cells of level `j`. -/
def gridIdx (j : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (-((j : ℤ) + 1) ^ 2) (((j : ℤ) + 1) ^ 2)

/-- The grid cell `{x | ⌊(j + 1) x_i⌋ = g_i for all i}` of mesh `1 / (j + 1)`. -/
def gridCell (j : ℕ) (g : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, ⌊((j : ℝ) + 1) * x i⌋ = g i}

/-- The corner `g / (j + 1)` of the grid cell `gridCell j g`. -/
def gridPt (j : ℕ) (g : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => (g i : ℝ) / ((j : ℝ) + 1)

omit [DecidableEq ι] in
/-- Grid cells are measurable. -/
lemma measurableSet_gridCell (j : ℕ) (g : ι → ℤ) : MeasurableSet (gridCell j g) := by
  have : gridCell j g = ⋂ i, {x : EuclideanSpace ℝ ι | ⌊((j : ℝ) + 1) * x i⌋ = g i} := by
    ext x; simp [gridCell]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable fun x : EuclideanSpace ℝ ι => ⌊((j : ℝ) + 1) * x i⌋ :=
    Int.measurable_floor.comp
      (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
  exact hm (measurableSet_singleton (g i))

/-- Distinct grid cells of one level are disjoint. -/
lemma pairwise_disjoint_gridCell (j : ℕ) :
    Pairwise (onFun Disjoint fun g : gridIdx (ι := ι) j => gridCell j g.1) := by
  intro g g' hne
  exact Set.disjoint_left.2 fun x h1 h2 =>
    hne (Subtype.ext (funext fun i => (h1 i).symm.trans (h2 i)))

omit [DecidableEq ι] in
/-- On a grid cell of level `j`, `|x - g / (j + 1)|² ≤ card ι / (j + 1)²`. -/
lemma norm_sub_gridPt_sq_le {j : ℕ} {g : ι → ℤ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ gridCell j g) :
    ‖x - gridPt j g‖ ^ 2 ≤ Fintype.card ι * (1 / ((j : ℝ) + 1)) ^ 2 := by
  have hJ : (0 : ℝ) < j + 1 := by positivity
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, ((x - gridPt j g) i) ^ 2 ≤ ∑ _i : ι, (1 / ((j : ℝ) + 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ((g i : ℤ) : ℝ) ≤ ((j : ℝ) + 1) * x i := hx i ▸ Int.floor_le _
        have h2 : ((j : ℝ) + 1) * x i < (g i : ℝ) + 1 := hx i ▸ Int.lt_floor_add_one _
        have heq : (x - gridPt j g) i = (((j : ℝ) + 1) * x i - g i) / ((j : ℝ) + 1) := by
          simp only [gridPt, PiLp.sub_apply]
          field_simp
        rw [heq]
        exact pow_le_pow_left₀ (div_nonneg (by linarith) hJ.le)
          (div_le_div_of_nonneg_right (by linarith) hJ.le) 2
    _ = Fintype.card ι * (1 / ((j : ℝ) + 1)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On a grid cell of level `j` inside the box, `|x|² ≤ card ι (j + 1)²`. -/
lemma norm_sq_le_of_mem_gridCell {j : ℕ} {g : ι → ℤ} (hg : g ∈ gridIdx j)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ gridCell j g) :
    ‖x‖ ^ 2 ≤ Fintype.card ι * ((j : ℝ) + 1) ^ 2 := by
  have hJ : (0 : ℝ) < j + 1 := by positivity
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, (x i) ^ 2 ≤ ∑ _i : ι, ((j : ℝ) + 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ((g i : ℤ) : ℝ) ≤ ((j : ℝ) + 1) * x i := hx i ▸ Int.floor_le _
        have h2 : ((j : ℝ) + 1) * x i < (g i : ℝ) + 1 := hx i ▸ Int.lt_floor_add_one _
        have hgi := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hg i)
        have h3 : (-((j : ℝ) + 1) ^ 2) ≤ g i := by exact_mod_cast hgi.1
        have h4 : (g i : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by
          have : g i + 1 ≤ ((j : ℤ) + 1) ^ 2 := hgi.2
          exact_mod_cast this
        refine sq_le_sq' ?_ ?_ <;> nlinarith
    _ = Fintype.card ι * ((j : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Every point lies in a grid cell of level `j` inside the box, for all large `j`. -/
lemma eventually_mem_gridUnion (x : EuclideanSpace ℝ ι) :
    ∀ᶠ j in atTop, x ∈ ⋃ g : gridIdx (ι := ι) j, gridCell j g.1 := by
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with j hj
  have hJ : (0 : ℝ) < j + 1 := by positivity
  have hxJ : ‖x‖ < j + 1 := by
    have := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.2 hj)
    linarith
  have hy : ∀ i, |x i| < j + 1 := fun i => by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    linarith
  refine Set.mem_iUnion.2 ⟨⟨fun i => ⌊((j : ℝ) + 1) * x i⌋, ?_⟩, fun i => rfl⟩
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨Int.le_floor.2 ?_, Int.floor_lt.2 ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 (hy i)
    push_cast
    nlinarith
  · obtain ⟨h1, h2⟩ := abs_lt.1 (hy i)
    push_cast
    nlinarith

/-- The second moment of a law in `𝒫₂` outside the grid cells of level `j` tends to `0`. -/
lemma tendsto_lintegral_compl_gridUnion {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : μ ∈ P2 (EuclideanSpace ℝ ι)) :
    Tendsto (fun j : ℕ => ∫⁻ x in (⋃ g : gridIdx (ι := ι) j, gridCell j g.1)ᶜ, ‖x‖ₑ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hU : ∀ j : ℕ, MeasurableSet (⋃ g : gridIdx (ι := ι) j, gridCell j g.1) := fun j =>
    MeasurableSet.iUnion fun g => measurableSet_gridCell j g.1
  have hf : Measurable fun x : EuclideanSpace ℝ ι => ‖x‖ₑ ^ 2 := measurable_enorm.pow_const 2
  simp_rw [← lintegral_indicator (hU _).compl]
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
    (fun x : EuclideanSpace ℝ ι => ‖x‖ₑ ^ 2)
    (fun j => hf.indicator (hU j).compl)
    (fun j => ae_of_all _ fun x => Set.indicator_le_self _ _ x) hμ.2.ne
    (ae_of_all _ fun x => tendsto_const_nhds.congr'
      ((eventually_mem_gridUnion x).mono fun j hj =>
        (Set.indicator_of_notMem
          (show x ∉ (⋃ g : gridIdx (ι := ι) j, gridCell j g.1)ᶜ from fun h => h hj) _).symm))
  simpa using h

/-- The number `card(cells) · card(ι) · (j + 1)³ + 1` of the denominators of the weights. -/
def gridDen (j : ℕ) : ℕ := Fintype.card (gridIdx (ι := ι) j) * Fintype.card ι * (j + 1) ^ 3 + 1

/-- The weights `v_g / gridDen j` as extended reals. -/
def gridWeight (j : ℕ) (v : gridIdx (ι := ι) j → ℕ) (g : gridIdx (ι := ι) j) : ℝ≥0∞ :=
  ENNReal.ofReal ((v g : ℝ) / gridDen (ι := ι) j)

/-- The discrete law with atoms at the grid corners of level `j` and weights `v_g / gridDen j`,
when these weights have sum at most one, and `δ₀` otherwise. -/
def gridLaw (x : Σ j : ℕ, (gridIdx (ι := ι) j → ℕ)) : Measure (EuclideanSpace ℝ ι) :=
  if ∑ g, gridWeight x.1 x.2 g ≤ 1 then discreteLaw (fun g => gridPt x.1 g.1) (gridWeight x.1 x.2)
  else Measure.dirac 0

/-- The laws `gridLaw x` lie in `𝒫₂`. -/
lemma gridLaw_mem_P2 (x : Σ j : ℕ, (gridIdx (ι := ι) j → ℕ)) :
    gridLaw x ∈ P2 (EuclideanSpace ℝ ι) := by
  unfold gridLaw
  split_ifs with h
  · exact discreteLaw_mem_P2 _ h
  · exact dirac_zero_mem_P2

/-- The rounded weight `⌊M w⌋ / M` of a mass `w < ∞` lies in `[w - 1 / M, w]`. -/
lemma ofReal_floor_div_le {w : ℝ≥0∞} (hw : w ≠ ∞) {M : ℕ} (hM : 0 < M) :
    ENNReal.ofReal ((⌊(M : ℝ) * w.toReal⌋₊ : ℝ) / M) ≤ w ∧
      w - ENNReal.ofReal ((⌊(M : ℝ) * w.toReal⌋₊ : ℝ) / M) ≤ ENNReal.ofReal (1 / M) := by
  have hw' : w = ENNReal.ofReal w.toReal := (ENNReal.ofReal_toReal hw).symm
  set x := w.toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  clear_value x
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (⌊(M : ℝ) * x⌋₊ : ℝ) ≤ M * x := Nat.floor_le (by positivity)
  have h2 : (M : ℝ) * x < ⌊(M : ℝ) * x⌋₊ + 1 := Nat.lt_floor_add_one _
  have ha : (⌊(M : ℝ) * x⌋₊ : ℝ) / M ≤ x := by rw [div_le_iff₀ hMpos]; linarith
  have hb : x - (⌊(M : ℝ) * x⌋₊ : ℝ) / M ≤ 1 / M := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]; linarith
  rw [hw']
  refine ⟨ENNReal.ofReal_le_ofReal ha, ?_⟩
  rw [← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal hb

/-- A real bound on `‖v‖²` as a bound on `‖v‖ₑ²`. -/
lemma enorm_sq_le_ofReal {F : Type*} [NormedAddCommGroup F] {v : F} {B : ℝ}
    (h : ‖v‖ ^ 2 ≤ B) : ‖v‖ₑ ^ 2 ≤ ENNReal.ofReal B := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- Laws in `𝒫₂(ℝ^ι)` are `𝒲₂`-limits of laws `ν_{k_j(μ)}` of one sequence in `𝒫₂(ℝ^ι)`, along
indices `k_j(μ)` measurable in `μ` for the evaluation σ-algebra. -/
theorem exists_seq_tendsto_wasserstein2 :
    ∃ (ν : ℕ → Measure (EuclideanSpace ℝ ι)) (k : ℕ → Measure (EuclideanSpace ℝ ι) → ℕ),
      (∀ i, ν i ∈ P2 (EuclideanSpace ℝ ι)) ∧ (∀ j, Measurable (k j)) ∧
      ∀ μ ∈ P2 (EuclideanSpace ℝ ι),
        Tendsto (fun j => (wasserstein2 μ (ν (k j μ))).toReal) atTop (𝓝 0) := by
  obtain ⟨e, he⟩ := exists_injective_nat (Σ j : ℕ, (gridIdx (ι := ι) j → ℕ))
  classical
  set ν : ℕ → Measure (EuclideanSpace ℝ ι) := fun i =>
    if h : ∃ x, e x = i then gridLaw h.choose else Measure.dirac 0 with hνdef
  have hν : ∀ x, ν (e x) = gridLaw x := by
    intro x
    have h : ∃ y, e y = e x := ⟨x, rfl⟩
    simp only [hνdef, dif_pos h]
    rw [he h.choose_spec]
  set v : (j : ℕ) → Measure (EuclideanSpace ℝ ι) → gridIdx (ι := ι) j → ℕ := fun j μ g =>
    ⌊(gridDen (ι := ι) j : ℝ) * (μ (gridCell j g.1)).toReal⌋₊ with hvdef
  refine ⟨ν, fun j μ => e ⟨j, v j μ⟩, fun i => ?_, fun j => ?_, fun μ hμ => ?_⟩
  · simp only [hνdef]
    split_ifs with h
    · exact gridLaw_mem_P2 _
    · exact dirac_zero_mem_P2
  · refine (measurable_of_countable (fun w : gridIdx (ι := ι) j → ℕ => e ⟨j, w⟩)).comp ?_
    exact measurable_pi_lambda _ fun g => Nat.measurable_floor.comp (measurable_const.mul
      (ENNReal.measurable_toReal.comp (Measure.measurable_coe (measurableSet_gridCell _ _))))
  haveI := hμ.1
  have hM : ∀ j, 0 < gridDen (ι := ι) j := fun j => Nat.succ_pos _
  -- the weights of the cells
  have hfl : ∀ j (g : gridIdx (ι := ι) j), gridWeight j (v j μ) g ≤ μ (gridCell j g.1) ∧
      μ (gridCell j g.1) - gridWeight j (v j μ) g ≤ ENNReal.ofReal (1 / gridDen (ι := ι) j) :=
    fun j g => ofReal_floor_div_le (measure_ne_top μ _) (hM j)
  have hlaw : ∀ j, ν (e ⟨j, v j μ⟩) =
      discreteLaw (fun g : gridIdx (ι := ι) j => gridPt j g.1) (gridWeight j (v j μ)) := by
    intro j
    rw [hν, gridLaw, if_pos]
    calc ∑ g, gridWeight j (v j μ) g ≤ ∑ g : gridIdx (ι := ι) j, μ (gridCell j g.1) :=
          Finset.sum_le_sum fun g _ => (hfl j g).1
      _ = μ (⋃ g : gridIdx (ι := ι) j, gridCell j g.1) :=
          sum_measure_eq_iUnion (fun g => measurableSet_gridCell j g.1)
            (pairwise_disjoint_gridCell j)
      _ ≤ 1 := prob_le_one
  set B : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (Fintype.card ι * (1 / ((j : ℝ) + 1)) ^ 2) +
      (∫⁻ x in (⋃ g : gridIdx (ι := ι) j, gridCell j g.1)ᶜ, ‖x‖ₑ ^ 2 ∂μ) +
      Fintype.card (gridIdx (ι := ι) j) * (ENNReal.ofReal (Fintype.card ι * ((j : ℝ) + 1) ^ 2) *
        ENNReal.ofReal (1 / gridDen (ι := ι) j)) with hBdef
  have hW : ∀ j, wasserstein2 μ (ν (e ⟨j, v j μ⟩)) ≤ B j ^ (1 / 2 : ℝ) := by
    intro j
    rw [hlaw]
    have := wasserstein2_discreteLaw_le (μ := μ) (G := gridIdx (ι := ι) j)
      (A := fun g => gridCell j g.1) (fun g => measurableSet_gridCell j g.1)
      (pairwise_disjoint_gridCell j) (fun g => gridPt j g.1) (r := gridWeight j (v j μ))
      (a := ENNReal.ofReal (Fintype.card ι * (1 / ((j : ℝ) + 1)) ^ 2))
      (b := ENNReal.ofReal (Fintype.card ι * ((j : ℝ) + 1) ^ 2))
      (δ := ENNReal.ofReal (1 / gridDen (ι := ι) j))
      (fun g => (hfl j g).1) (fun g => (hfl j g).2)
      (fun g x hx => enorm_sq_le_ofReal (norm_sub_gridPt_sq_le hx))
      (fun g x hx => enorm_sq_le_ofReal (norm_sq_le_of_mem_gridCell g.2 hx))
    exact this
  -- the bound tends to `0`
  have h1 : Tendsto (fun j : ℕ => ENNReal.ofReal (Fintype.card ι * (1 / ((j : ℝ) + 1)) ^ 2))
      atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (Fintype.card ι : ℝ))
    simpa using this
  have h3 : Tendsto (fun j : ℕ => (Fintype.card (gridIdx (ι := ι) j) : ℝ≥0∞) *
      (ENNReal.ofReal (Fintype.card ι * ((j : ℝ) + 1) ^ 2) *
        ENNReal.ofReal (1 / gridDen (ι := ι) j))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun j => ?_
    have hJ : (0 : ℝ) < j + 1 := by positivity
    have hMr : (0 : ℝ) < gridDen (ι := ι) j := by exact_mod_cast hM j
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (Fintype.card (gridIdx (ι := ι) j) : ℝ) *
        (Fintype.card ι * ((j : ℝ) + 1) ^ 2 * (1 / gridDen (ι := ι) j)) =
        Fintype.card (gridIdx (ι := ι) j) * Fintype.card ι * ((j : ℝ) + 1) ^ 2 /
          gridDen (ι := ι) j by ring, div_le_div_iff₀ hMr hJ]
    simp only [gridDen]
    push_cast
    nlinarith [sq_nonneg ((j : ℝ) + 1)]
  have hB : Tendsto B atTop (𝓝 0) := by
    have := (h1.add (tendsto_lintegral_compl_gridUnion hμ)).add h3
    rw [add_zero, add_zero] at this
    exact this
  have hB' : Tendsto (fun j => B j ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hB
    rwa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have hW0 : Tendsto (fun j => wasserstein2 μ (ν (e ⟨j, v j μ⟩))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB' (fun _ => zero_le) hW
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW0
  rw [ENNReal.toReal_zero] at this
  exact this

end Grid

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d : ℕ}

/-- Every law in `𝒫₂` on the triples is the `𝒲₂`-limit of laws `ν_{k_j(μ)}` taken from one
sequence `ν` of laws in `𝒫₂`, along indices `k_j(μ)` that depend measurably on `μ` for the
evaluation σ-algebra. -/
def P2Law.HasW2Approx (n m d : ℕ) : Prop :=
  ∃ (ν : ℕ → P2Law n m d) (k : ℕ → P2Law n m d → ℕ), (∀ j, Measurable (k j)) ∧
    ∀ μ : P2Law n m d, Tendsto (fun j => (wasserstein2 μ.1 (ν (k j μ)).1).toReal) atTop (𝓝 0)

/-- The joint measurability field of `Generator.IsMeasurableLawσ`: the map
`(ω, s, θ, μ) ↦ 1_{[0, T]}(s) σ(ω, s, θ, μ)` is measurable on `Ω × ℝ × Triple × 𝒫₂`. -/
def Generator.IsJointlyMeasurableLawσ {Ω : Type*} [MeasurableSpace Ω] (T : ℝ)
    (gen : Generator Ω n m d) : Prop :=
  Measurable fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
    (Set.Icc 0 T).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2.1) q.1.2

/-- `Generator.IsJointlyMeasurableLawσ` is the `joint` field of `Generator.IsMeasurableLawσ`. -/
lemma Generator.IsMeasurableLawσ.isJointlyMeasurableLawσ {𝓕 : Filtration ℝ m0} {T : ℝ}
    {gen : Generator Ω n m d} (h : gen.IsMeasurableLawσ 𝓕 T) : gen.IsJointlyMeasurableLawσ T :=
  h.joint

/-- Under `P2Law.HasW2Approx`, a diffusion that is jointly measurable, adapted at each fixed law
in `𝒫₂` and almost surely Lipschitz in the law for `𝒲₂` (part of (H.1)(2)) satisfies
`Generator.IsMeasurableLawσ`, when `𝓕_0` contains the measurable `P`-null sets. -/
theorem Generator.isMeasurableLawσ_of_hasW2Approx (hA : P2Law.HasW2Approx n m d)
    {P : Measure Ω} {𝓕 : Filtration ℝ m0}
    (hnull : ∀ s : Set Ω, MeasurableSet[m0] s → P s = 0 → MeasurableSet[𝓕 0] s)
    {T L : ℝ} {gen : Generator Ω n m d} (hjoint : gen.IsJointlyMeasurableLawσ T)
    (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L) :
    gen.IsMeasurableLawσ 𝓕 T := by
  obtain ⟨ν, k, hk, hlim⟩ := hA
  refine ⟨fun t ht => ?_, hjoint⟩
  obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hlip.ae)
  have hgood : ∀ ω, ω ∉ N → IsLipschitzW2 L (gen.σ ω t) := fun ω hω =>
    ((not_not.1 fun h => hω (hsubN h)).1 t ht).2.1
  have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono ht.1 _ (hnull N hNm hN0)
  set F : (Ω × Triple n m d) × P2Law n m d → Mat n d := fun q => gen.σ q.1.1 t q.1.2 q.2.1
    with hFdef
  set B : Set ((Ω × Triple n m d) × P2Law n m d) :=
    (N ×ˢ (Set.univ : Set (Triple n m d))) ×ˢ (Set.univ : Set (P2Law n m d)) with hBdef
  have hBt : MeasurableSet[((𝓕 t).prod inferInstance).prod inferInstance] B := by
    letI : MeasurableSpace Ω := 𝓕 t
    exact (hNt.prod MeasurableSet.univ).prod MeasurableSet.univ
  -- the part on the null set, from joint measurability
  set F' : Ω × (Triple n m d × P2Law n m d) → Mat n d := fun p => gen.σ p.1 t p.2.1 p.2.2.1
    with hF'def
  have hF' : Measurable F' := by
    have hq : Measurable fun p : Ω × (Triple n m d × P2Law n m d) => ((p.1, t), p.2) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have heq : F' = (fun q : (Ω × ℝ) × (Triple n m d × P2Law n m d) =>
        (Set.Icc 0 T).indicator (fun s => gen.σ q.1.1 s q.2.1 q.2.2.1) q.1.2) ∘
        fun p : Ω × (Triple n m d × P2Law n m d) => ((p.1, t), p.2) := by
      funext p
      simp only [hF'def, Function.comp, Set.indicator_of_mem ht]
    rw [heq]
    exact hjoint.comp hq
  have h1' := measurable_indicator_null_prod (fun s hs h0 => 𝓕.mono ht.1 _ (hnull s hs h0))
    hNm hN0 hF'
  have hpart1 : Measurable[((𝓕 t).prod inferInstance).prod inferInstance]
      (B.indicator F) := by
    letI : MeasurableSpace Ω := 𝓕 t
    have hq : Measurable fun q : (Ω × Triple n m d) × P2Law n m d => (q.1.1, (q.1.2, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have heq : B.indicator F
        = (fun p => (N ×ˢ (Set.univ : Set (Triple n m d × P2Law n m d))).indicator F' p) ∘
          fun q : (Ω × Triple n m d) × P2Law n m d => (q.1.1, (q.1.2, q.2)) := by
      funext q
      by_cases hq : q.1.1 ∈ N
      · rw [Function.comp_apply, Set.indicator_of_mem (by simp [hBdef, hq]),
          Set.indicator_of_mem (by simp [hq])]
      · rw [Function.comp_apply, Set.indicator_of_notMem (by simp [hBdef, hq]),
          Set.indicator_of_notMem (by simp [hq])]
    rw [heq]
    exact h1'.comp hq
  -- the part off the null set, as a limit along the approximating laws
  set A : ℕ → (Ω × Triple n m d) × P2Law n m d → Mat n d := fun j =>
    Bᶜ.indicator fun q => gen.σ q.1.1 t q.1.2 (ν (k j q.2)).1 with hAdef
  have hA : ∀ j, Measurable[((𝓕 t).prod inferInstance).prod inferInstance] (A j) := by
    intro j
    letI : MeasurableSpace Ω := 𝓕 t
    have hΦ : Measurable fun q : (Ω × Triple n m d) × ℕ => gen.σ q.1.1 t q.1.2 (ν q.2).1 :=
      measurable_from_prod_countable_left fun i => had.σ t ht (ν i).1 (ν i).2
    have h1 : Measurable fun q : (Ω × Triple n m d) × P2Law n m d =>
        gen.σ q.1.1 t q.1.2 (ν (k j q.2)).1 :=
      hΦ.comp (measurable_fst.prodMk ((hk j).comp measurable_snd))
    exact h1.indicator hBt.compl
  have hlimA : ∀ q, Tendsto (fun j => A j q) atTop
      (𝓝 (Bᶜ.indicator F q)) := by
    rintro ⟨⟨ω, θ⟩, μ⟩
    by_cases hω : ω ∈ N
    · have h1 : ∀ j, A j ((ω, θ), μ) = 0 := fun j =>
        Set.indicator_of_notMem (show ((ω, θ), μ) ∉ Bᶜ from fun h => h ⟨⟨hω, trivial⟩, trivial⟩) _
      have h2 : Bᶜ.indicator F ((ω, θ), μ) = 0 :=
        Set.indicator_of_notMem (show ((ω, θ), μ) ∉ Bᶜ from fun h => h ⟨⟨hω, trivial⟩, trivial⟩) _
      simp only [h1, h2]
      exact tendsto_const_nhds
    · have hmem : ((ω, θ), μ) ∈ Bᶜ := fun h => hω h.1.1
      simp only [hAdef, Set.indicator_of_mem hmem, hFdef]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ j, ‖gen.σ ω t θ (ν (k j μ)).1 - gen.σ ω t θ μ.1‖
          ≤ L * (wasserstein2 μ.1 (ν (k j μ)).1).toReal := by
        intro j
        have := hgood ω hω θ θ μ.1 μ.2 (ν (k j μ)).1 (ν (k j μ)).2
        rw [norm_sub_rev, sub_self, norm_zero, zero_add] at this
        exact this
      have hr : Tendsto (fun j => L * (wasserstein2 μ.1 (ν (k j μ)).1).toReal) atTop (𝓝 0) := by
        simpa using (hlim μ).const_mul L
      exact squeeze_zero (fun _ => norm_nonneg _) hbound hr
  have hpart2 : Measurable[((𝓕 t).prod inferInstance).prod inferInstance]
      (Bᶜ.indicator F) := by
    letI : MeasurableSpace Ω := 𝓕 t
    exact measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.2 hlimA)
  have hsum : F = B.indicator F + Bᶜ.indicator F :=
    (Set.indicator_self_add_compl _ F).symm
  change Measurable[((𝓕 t).prod inferInstance).prod inferInstance] F
  rw [hsum]
  letI : MeasurableSpace Ω := 𝓕 t
  exact hpart1.add hpart2

/-- Laws in `𝒫₂` on the triples are `𝒲₂`-limits along one sequence of laws in `𝒫₂`, with
indices measurable for the evaluation σ-algebra. -/
theorem P2Law.hasW2Approx (n m d : ℕ) : P2Law.HasW2Approx n m d := by
  obtain ⟨ν, k, hν, hk, hlim⟩ :=
    exists_seq_tendsto_wasserstein2 (ι := Fin n ⊕ Fin m ⊕ (Fin m × Fin d))
  exact ⟨fun i => ⟨ν i, hν i⟩, fun j μ => k j μ.1, fun j => (hk j).comp measurable_subtype_coe,
    fun μ => hlim μ.1 μ.2⟩

/-- A diffusion that is jointly measurable (`Generator.IsJointlyMeasurableLawσ`), adapted at each
fixed law in `𝒫₂` (`Generator.IsAdapted`) and almost surely Lipschitz in the law for `𝒲₂`
(`LipschitzH1`) satisfies `Generator.IsMeasurableLawσ`, when `𝓕_0` contains the measurable
`P`-null sets. -/
theorem Generator.isMeasurableLawσ_of_isAdapted {P : Measure Ω} {𝓕 : Filtration ℝ m0}
    (hnull : ∀ s : Set Ω, MeasurableSet[m0] s → P s = 0 → MeasurableSet[𝓕 0] s)
    {T L : ℝ} {gen : Generator Ω n m d} (hjoint : gen.IsJointlyMeasurableLawσ T)
    (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L) :
    gen.IsMeasurableLawσ 𝓕 T :=
  Generator.isMeasurableLawσ_of_hasW2Approx (P2Law.hasW2Approx n m d) hnull hjoint had hlip

section Transfer

open MVFBSDE.ItoStep MVFBSDE.PathReg

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A solution `(X, Y, Z)` of (1.1) in the paper's class, under (H.1), (H.2),
`Generator.IsAdapted` and the joint measurability `Generator.IsJointlyMeasurableLawσ` of the
diffusion, has modifications `X'` of `X` and `Y'` of `Y` on `[0, T]` and a version `Z'` of `Z`
(equal to it `dt ⊗ dP`-almost everywhere on `[0, T]`) such that `(X', Y', Z')` solves
`SolvesMVFBSDE`. -/
theorem SolvesMVFBSDEM2.exists_modification_solvesMVFBSDE_of_isAdapted
    {S : BrownianSetting P d} {T : ℝ} (hT : 0 < T) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) (hAd : gen.IsAdapted S.filtration T)
    (hjoint : gen.IsJointlyMeasurableLawσ T)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : SolvesMVFBSDEM2 S T ξ₀ gen X Y Z) :
    ∃ (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d),
      (∀ t ∈ Set.Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Set.Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      AeEqOn P T Z' Z ∧ SolvesMVFBSDE S T ξ₀ gen X' Y' Z' :=
  h.exists_modification_solvesMVFBSDE_of_isMeasurableLawσ hT hH hρ
    (Generator.isMeasurableLawσ_of_isAdapted
      (fun _ hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hjoint hAd hH.lipschitz)

end Transfer

namespace PaperSpec

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients, as
`time_error_adapted` states it, holds for every solution of (1.1) in the paper's class, for
generators whose diffusion is jointly measurable (`Generator.IsJointlyMeasurableLawσ`). -/
theorem time_error_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσ (H : time_error_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσ T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  exact H.of_solvesMVFBSDEM2_isMeasurableLawσ n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1
    hAd (Generator.isMeasurableLawσ_of_isAdapted
      (fun _ hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hjoint hAd hH1.lipschitz)
    ρ hρ X Y Z hsol

/-- The corrected Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, as
`a_posterior_conts_errGrid_adapted` states it, holds for every solution of (1.1) in the paper's
class, for generators whose diffusion is jointly measurable
(`Generator.IsJointlyMeasurableLawσ`). -/
theorem a_posterior_conts_errGrid_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσ
    (H : a_posterior_conts_errGrid_adapted) :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.IsJointlyMeasurableLawσ T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEM2 S T ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH1 hAd hjoint ρ hρ X Y Z hsol
  exact H.of_solvesMVFBSDEM2_isMeasurableLawσ n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH1
    hAd (Generator.isMeasurableLawσ_of_isAdapted
      (fun _ hs h0 => S.measurableSet_filtration_zero_of_null hs h0) hjoint hAd hH1.lipschitz)
    ρ hρ X Y Z hsol

end PaperSpec

end MVFBSDE
