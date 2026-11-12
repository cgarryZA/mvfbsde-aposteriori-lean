/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.AprioriBound
import MVFBSDE.Efficiency

/-!
# The a priori estimate of Lemma A.2 for adapted coefficients

For two solutions in `𝒮_N` of the family (2.3) with the same `λ₀`, the first generator
satisfying (H.1) with constants `G, α, β₁, β₂, L` and both generators adapted, the inequality
`StabAprioriEstimate` holds with the constant `aprioriConstant G β₁ β₂ L`, a function of
`G, β₁, β₂, L` only.

* `MVFBSDE.aprioriConstant` is the constant.
* `MVFBSDE.stabAprioriEstimate_of_adapted` is the estimate.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}

/-- The constant of Lemma A.2: `‖G‖² (2 β₁² ‖G^*‖² + 8 L²) + 2 β₂² ‖G‖² + 8 L² + 1`, with the
spectral norms of `G` and of `G^*`. -/
def aprioriConstant (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ L : ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2
      * (2 * β₁ ^ 2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖ ^ 2
        + 8 * L ^ 2)
    + 2 * β₂ ^ 2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2
    + 8 * L ^ 2 + 1

lemma aprioriConstant_pos (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ L : ℝ) :
    0 < aprioriConstant G β₁ β₂ L := by
  unfold aprioriConstant
  positivity

/-- The telescoping sum `∑_{i < N} (f_{i+1} - f_i) = f_N - f_0`. -/
lemma Fin.sum_succ_sub_castSucc {M : Type*} [AddCommGroup M] :
    ∀ (N : ℕ) (f : Fin (N + 1) → M), ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have h := Fin.sum_succ_sub_castSucc N (fun j => f j.castSucc)
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h, Fin.succ_last]
    simp only [Fin.castSucc_zero]
    abel

lemma ofReal_mul_enorm_sq {E : Type*} [NormedAddCommGroup E] {c : ℝ} (hc : 0 ≤ c) (a : E) :
    ENNReal.ofReal c * ‖a‖ₑ ^ 2 = ENNReal.ofReal (c * ‖a‖ ^ 2) := by
  rw [enorm_sq_eq_ofReal, ENNReal.ofReal_mul hc]

lemma lt_top_of_ofReal_mul_le {c : ℝ} (hc : 0 < c) {x y : ℝ≥0∞} (h : ENNReal.ofReal c * x ≤ y)
    (hy : y < ∞) : x < ∞ := by
  have h1 := h.trans_lt hy
  rw [ENNReal.mul_lt_top_iff] at h1
  rcases h1 with ⟨_, h1⟩ | h1 | h1
  · exact h1
  · exact absurd h1 (by simpa using hc)
  · simp [h1]

/-- A lower integral of the `ofReal` of an integrable nonnegative function. -/
lemma lintegral_eq_ofReal_integral {F : Ω → ℝ≥0∞} {f : Ω → ℝ} (hf : Integrable f P)
    (hnn : ∀ ω, 0 ≤ f ω) (h : ∀ ω, F ω = ENNReal.ofReal (f ω)) :
    ∫⁻ ω, F ω ∂P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hnn)]
  exact lintegral_congr h

set_option maxHeartbeats 800000 in
-- The proof is one long chain of steps over many local definitions; elaborating it needs more
-- than the default budget.
/-- **Lemma A.2 with adapted coefficients.** For a generator `gen` with (H.1) for
`(G, α, β₁, β₂, L)`, a second generator `gen'`, both adapted, and two solutions `u, v ∈ 𝒮_N`
of (2.3) at the same `λ₀ ∈ [0, 1]` with the data `(s, ξ₀)` and `(s', ξ₀')`, the inequality
`StabAprioriEstimate` holds for all `ε₁, ε₂, ε₃ > 0` with the constant `aprioriConstant`. -/
theorem stabAprioriEstimate_of_adapted [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
    (hT : 0 < T) {gen gen' : Generator Ω n m d} {ξ₀ ξ₀' : Ω → Vec n}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (had' : gen'.IsAdapted 𝓕 T) {N : ℕ} (hN : 1 ≤ N)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {s s' : Sources Ω n m d N}
    (hs : s.Admissible P 𝓕 T N) (hs' : s'.Admissible P 𝓕 T N)
    (hξ : MemL2At P (𝓕 0) ξ₀) (hξ' : MemL2At P (𝓕 0) ξ₀')
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W)
    {u v : Tuple Ω n m d N}
    (hu : InSN P 𝓕 T N W u) (husol : SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u)
    (hv : InSN P 𝓕 T N W v) (hvsol : SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W v)
    {ε₁ ε₂ ε₃ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (h₃ : 0 < ε₃) :
    StabAprioriEstimate P T N G α β₁ β₂ lam gen gen' s s' ξ₀ ξ₀' u v ε₁ ε₂ ε₃
      (aprioriConstant G β₁ β₂ L) := by
  unfold StabAprioriEstimate
  intro τ Gx Gty Gtz normG δX δY δZ db dσ df dg
  -- constants
  have hτ : 0 < τ := div_pos hT (by exact_mod_cast hN)
  set normGt := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖
  have hn : 0 ≤ normG := norm_nonneg _
  have hGx : ∀ v, ‖Gx v‖ ≤ normG * ‖v‖ := fun v =>
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)).le_opNorm v
  have hGt : ∀ v, ‖Gty v‖ ≤ normGt * ‖v‖ := fun v =>
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)).le_opNorm v
  set C₀ := normG ^ 2 * (2 * β₁ ^ 2 * normGt ^ 2 + 8 * L ^ 2) + 2 * β₂ ^ 2 * normG ^ 2
    + 8 * L ^ 2 with hC₀
  have hC : aprioriConstant G β₁ β₂ L = C₀ + 1 := rfl
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hcst := hH.monotone.constants
  have hα := hcst.alpha_nonneg
  have hβ₁ := hcst.beta₁_nonneg
  have hβ₂ := hcst.beta₂_nonneg
  obtain ⟨hl0, hl1⟩ := hlam
  set t : Fin N → ℝ := fun i => gridTime T N i with ht_def
  have ht : ∀ i : Fin N, t i ∈ Set.Icc 0 T := fun i => gridTime_mem_Icc hT.le hN i.2.le
  -- the finiteness of the right-hand side
  by_contra! hcon
  have hRfin := hcon.trans_le le_top
  simp only [ENNReal.add_lt_top] at hRfin
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hdgfin⟩, hSfin⟩, -⟩ := hRfin
  rw [ENNReal.sum_lt_top] at hSfin
  have hint : ∀ i : Fin N, _ := fun i =>
    lt_top_of_ofReal_mul_le hτ (mul_comm _ _).le (hSfin i (Finset.mem_univ i))
  -- measurability of the coefficients along a tuple of `𝒮_N`
  have coefA : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology F] (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ r ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
        Measurable[(𝓕 r).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 r p.2 μ) →
      ∀ w : Tuple Ω n m d N, InSN P 𝓕 T N W w → ∀ j : Fin N,
        StronglyMeasurable[𝓕 (t j)] fun ω => φ ω (t j) (w.Θ j ω) (law P (w.Θ j)) := by
    intro F _ _ _ _ φ hφ w hw j
    exact (measurable_comp_prodMk (φ := fun ω θ => φ ω (t j) θ (law P (w.Θ j)))
      (hφ _ (ht j) _ (law_mem_P2 (hw.memLp_Θ j)))
      (hw.stronglyMeasurable_Θ j).measurable).stronglyMeasurable
  -- the differences of the two tuples
  have hδX : ∀ j : Fin (N + 1), MemL2At P (𝓕 (gridTime T N j)) (δX j) := fun j =>
    (hu.X j).sub (hv.X j)
  have hδY : ∀ j : Fin (N + 1), MemL2At P (𝓕 (gridTime T N j)) (δY j) := fun j =>
    (hu.Y j).sub (hv.Y j)
  have hδZ : ∀ j : Fin N, MemL2At P (𝓕 (gridTime T N j)) (δZ j) := fun j =>
    (hu.Z j).sub (hv.Z j)
  have hΘ : ∀ (i : Fin N) ω, ‖u.Θ i ω - v.Θ i ω‖ ^ 2
      = ‖δX i.castSucc ω‖ ^ 2 + ‖δY i.castSucc ω‖ ^ 2 + ‖δZ i ω‖ ^ 2 := by
    intro i ω
    simp only [Tuple.Θ]
    rw [Triple.mk_sub, Triple.norm_sq_mk]
  -- the differences of the coefficients of `gen` at the two tuples
  have hLip : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
      [BorelSpace F] [SecondCountableTopology F]
      (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ r ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
        Measurable[(𝓕 r).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 r p.2 μ) →
      (∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω (t j))) → ∀ i : Fin N,
      MemL2At P (𝓕 (t i)) (fun ω => φ ω (t i) (u.Θ i ω) (law P (u.Θ i))
          - φ ω (t i) (v.Θ i ω) (law P (v.Θ i))) ∧
        ∫ ω, ‖φ ω (t i) (u.Θ i ω) (law P (u.Θ i)) - φ ω (t i) (v.Θ i ω) (law P (v.Θ i))‖ ^ 2 ∂P
          ≤ 4 * L ^ 2 * ∫ ω, (‖δX i.castSucc ω‖ ^ 2 + ‖δY i.castSucc ω‖ ^ 2 + ‖δZ i ω‖ ^ 2) ∂P := by
    intro F _ _ _ _ _ φ hφ hφL i
    have hm := (coefA φ hφ u hu i).sub (coefA φ hφ v hv i)
    obtain ⟨h1, h2⟩ := lipschitz_diff_bound (φ := fun ω => φ ω (t i)) (hφL i) (hu.memLp_Θ i)
      (hv.memLp_Θ i) (hm.mono (𝓕.le _)).aestronglyMeasurable
    refine ⟨⟨hm, h1⟩, ?_⟩
    rwa [integral_congr_ae (ae_of_all _ (hΘ i))] at h2
  have hLb : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω (t j)) := fun j =>
    hH.lipschitz.ae.mono fun ω h => (h.1 _ (ht j)).1
  have hLσ : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω (t j)) := fun j =>
    hH.lipschitz.ae.mono fun ω h => (h.1 _ (ht j)).2.1
  have hLf : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω (t j)) := fun j =>
    hH.lipschitz.ae.mono fun ω h => (h.1 _ (ht j)).2.2
  have hΔb := hLip gen.b had.b hLb
  have hΔσ := hLip gen.σ had.σ hLσ
  have hΔf := hLip gen.f had.f hLf
  -- the differences of the data
  have hdbm : ∀ i : Fin N, StronglyMeasurable[𝓕 (t i)] (db i) := fun i =>
    (((coefA gen.b had.b v hv i).sub (coefA gen'.b had'.b v hv i)).const_smul lam).add
      ((hs.φ i).1.sub (hs'.φ i).1)
  have hdσm : ∀ i : Fin N, StronglyMeasurable[𝓕 (t i)] (dσ i) := fun i =>
    (((coefA gen.σ had.σ v hv i).sub (coefA gen'.σ had'.σ v hv i)).const_smul lam).add
      ((hs.ψ i).1.sub (hs'.ψ i).1)
  have hdfm : ∀ i : Fin N, StronglyMeasurable[𝓕 (t i)] (df i) := fun i =>
    (((coefA gen.f had.f v hv i).sub (coefA gen'.f had'.f v hv i)).const_smul lam).add
      ((hs.γ i).1.sub (hs'.γ i).1)
  have hdb : ∀ i : Fin N, MemL2At P (𝓕 (t i)) (db i) := fun i => by
    refine ⟨hdbm i, memLp_of_meanSq_lt_top ((hdbm i).mono (𝓕.le _)).aestronglyMeasurable ?_⟩
    refine lt_top_of_ofReal_mul_le (c := 1 / (4 * ε₃) + τ * normG ^ 2) (by positivity) ?_
      (hint i)
    unfold meanSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ω => le_add_self.trans le_self_add
  have hdσ : ∀ i : Fin N, MemL2At P (𝓕 (t i)) (dσ i) := fun i => by
    refine ⟨hdσm i, memLp_of_meanSq_lt_top ((hdσm i).mono (𝓕.le _)).aestronglyMeasurable ?_⟩
    refine lt_top_of_ofReal_mul_le (c := 1 / (4 * ε₃)) (by positivity) ?_ (hint i)
    unfold meanSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ω => le_add_self
  have hdf : ∀ i : Fin N, MemL2At P (𝓕 (t i)) (df i) := fun i => by
    refine ⟨hdfm i, memLp_of_meanSq_lt_top ((hdfm i).mono (𝓕.le _)).aestronglyMeasurable ?_⟩
    refine lt_top_of_ofReal_mul_le (c := 1 / (4 * ε₂) + τ) (by positivity) ?_ (hint i)
    unfold meanSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ω => le_add_self.trans (le_self_add.trans le_self_add)
  -- the difference of the orthogonal martingales
  set dM : Fin (N + 1) → Ω → Vec m := fun j ω => u.M j ω - v.M j ω with hdM_def
  have hdML2 : GridAdaptedL2 P 𝓕 T N dM := fun j => (hu.M j).sub (hv.M j)
  have hdMmart : IsGridMartingale P 𝓕 T N dM := hu.martingale.sub hv.martingale
  have hdMorth : StronglyOrthogonal P 𝓕 T N dM W := by
    have h := hu.orthogonal.sub hv.orthogonal
    have e : (fun j ω => Mat.outer (dM j ω) (W j ω)) =
        fun j ω => Mat.outer (u.M j ω) (W j ω) - Mat.outer (v.M j ω) (W j ω) := by
      funext j ω; ext ⟨a, b⟩; simp [dM, sub_mul]
    unfold StronglyOrthogonal
    rw [e]
    exact h
  -- the difference equations
  have mv : ∀ (A : Mat n d) (w : Vec d), Mat.mulVec A w = Mat.mulVecL A w := fun _ _ => rfl
  have mv' : ∀ (A : Mat m d) (w : Vec d), Mat.mulVec A w = Mat.mulVecL A w := fun _ _ => rfl
  have lm : ∀ A : Mat m d, Mat.leftMul G.transpose A = Mat.leftMulL G.transpose A :=
    fun _ => rfl
  have hfwd : ∀ i : Fin N, ∀ᵐ ω ∂P, δX i.succ ω = δX i.castSucc ω
      + τ • (((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (δY i.castSucc ω)
        + lam • (gen.b ω (t i) (u.Θ i ω) (law P (u.Θ i))
          - gen.b ω (t i) (v.Θ i ω) (law P (v.Θ i)))) + db i ω)
      + Mat.mulVec (((1 - lam) • β₁ • -Mat.leftMul G.transpose (δZ i ω)
        + lam • (gen.σ ω (t i) (u.Θ i ω) (law P (u.Θ i))
          - gen.σ ω (t i) (v.Θ i ω) (law P (v.Θ i)))) + dσ i ω) (increment W i ω) := by
    intro i
    filter_upwards [husol.forward i, hvsol.forward i] with ω h1 h2
    rw [increment_apply] at h1 h2
    change u.X i.succ ω - v.X i.succ ω = _
    rw [eq_add_of_sub_eq' h1, eq_add_of_sub_eq' h2]
    simp only [δX, δY, δZ, db, dσ, t, τ, mv, lm, map_sub, map_add, map_smul, map_neg,
      sub_apply, add_apply,
      smul_apply, neg_apply]
    module
  have hbwd : ∀ i : Fin N, ∀ᵐ ω ∂P, δY i.succ ω = δY i.castSucc ω
      - τ • (((1 - lam) • β₂ • Matrix.toEuclideanLin G (δX i.castSucc ω)
        + lam • (gen.f ω (t i) (u.Θ i ω) (law P (u.Θ i))
          - gen.f ω (t i) (v.Θ i ω) (law P (v.Θ i)))) + df i ω)
      + Mat.mulVec (δZ i ω) (increment W i ω) + increment dM i ω := by
    intro i
    filter_upwards [husol.backward i, hvsol.backward i] with ω h1 h2
    rw [increment_apply] at h1 h2
    change u.Y i.succ ω - v.Y i.succ ω = _
    rw [eq_add_of_sub_eq' h1, eq_add_of_sub_eq' h2]
    simp only [δX, δY, δZ, df, dM, t, τ, increment_apply, map_sub, mv', sub_apply]
    module
  -- one step
  set I : Fin (N + 1) → ℝ := fun j => ∫ ω, ⟪Gx (δX j ω), δY j ω⟫_ℝ ∂P with hI_def
  set l : Fin N → ℝ := fun i => ∫ ω, (β₂ * ‖Gx (δX i.castSucc ω)‖ ^ 2
    + β₁ * (‖Gty (δY i.castSucc ω)‖ ^ 2 + ‖Gtz (δZ i ω)‖ ^ 2)) ∂P with hl_def
  set r : Fin N → ℝ := fun i => ∫ ω, (ε₂ * ‖Gx (δX i.castSucc ω)‖ ^ 2
    + ε₃ * (‖Gty (δY i.castSucc ω)‖ ^ 2 + ‖Gtz (δZ i ω)‖ ^ 2)
    + (1 / (4 * ε₂) + τ) * ‖df i ω‖ ^ 2 + (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db i ω‖ ^ 2
    + 1 / (4 * ε₃) * ‖dσ i ω‖ ^ 2) ∂P with hr_def
  set D : Fin N → ℝ := fun i => ∫ ω, (‖δX i.castSucc ω‖ ^ 2 + ‖δY i.castSucc ω‖ ^ 2
    + ‖δZ i ω‖ ^ 2) ∂P with hD_def
  have hstep : ∀ i : Fin N, I i.succ - I i.castSucc ≤ τ * (-l i + r i + τ * (C₀ * D i)) := by
    intro i
    have hmono := integral_lambda_monotone hH.monotone (ht i) hl0 (hu.X i.castSucc).2
      (hv.X i.castSucc).2 (hu.Y i.castSucc).2 (hv.Y i.castSucc).2 (hu.Z i).2 (hv.Z i).2
      (hΔb i).1.2 (hΔσ i).1.2 (hΔf i).1.2
    have hdrift := integral_drift_sq_le G (β₁ := β₁) (β₂ := β₂) hGx hGt ⟨hl0, hl1⟩
      (hδX i.castSucc).2
      (hδY i.castSucc).2 (hδZ i).2 (hΔb i).1.2 (hΔf i).1.2 (hΔb i).2 (hΔf i).2
    have hμ : MemLp (increment dM i) 2 P := (hdML2 i.succ).2.sub (hdML2 i.castSucc).2
    exact step_bound hT.le hW i G hn hGx h₂ h₃ (hδX i.castSucc) (hδY i.castSucc) (hδZ i)
      (hΔb i).1 (hΔσ i).1 (hΔf i).1 (hdb i) (hdσ i) (hdf i) hμ (hdMmart.condExp_increment i)
      (condExp_outer_increment_eq_zero hW hdML2 hdMmart hdMorth i) (hfwd i) (hbwd i) hmono
      hdrift
  -- the sum over the grid
  have hsum : I (Fin.last N) - I 0
      ≤ -(∑ i : Fin N, l i * τ) + ∑ i : Fin N, r i * τ + C₀ * ∑ i : Fin N, D i * τ ^ 2 := by
    rw [← Fin.sum_succ_sub_castSucc N I]
    refine (Finset.sum_le_sum fun i _ => hstep i).trans_eq ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the terminal term
  set XN := u.X (Fin.last N)
  set XN' := v.X (Fin.last N)
  have hXN := (hu.X (Fin.last N)).2
  have hXN' := (hv.X (Fin.last N)).2
  have hgx : MemLp (fun ω => Gx (δX (Fin.last N) ω)) 2 P :=
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)).comp_memLp' (hδX _).2
  have hTN : gridTime T N (Fin.last N : ℕ) ≤ T := (gridTime_mem_Icc hT.le hN le_rfl).2
  have hΔg := lipschitz_diff_bound (φ := gen.g) (hH.lipschitz.ae.mono fun ω h => h.2) hXN hXN'
    (((measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN))
      (hH.measurable.g _ (law_mem_P2 hXN)) ((hu.X _).1.mono (𝓕.le _)).measurable).sub
      (measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN'))
      (hH.measurable.g _ (law_mem_P2 hXN')) ((hv.X _).1.mono (𝓕.le _)).measurable)).aemeasurable
      |>.aestronglyMeasurable)
  have hdgm : AEStronglyMeasurable dg P := by
    have h1 : Measurable[𝓕 T] fun ω => gen.g ω (XN' ω) (law P XN') :=
      measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN'))
        (had.g _ (law_mem_P2 hXN')) ((hv.X _).1.mono (𝓕.mono hTN)).measurable
    have h2 : Measurable[𝓕 T] fun ω => gen'.g ω (XN' ω) (law P XN') :=
      measurable_comp_prodMk (φ := fun ω x => gen'.g ω x (law P XN'))
        (had'.g _ (law_mem_P2 hXN')) ((hv.X _).1.mono (𝓕.mono hTN)).measurable
    exact ((((h1.sub h2).const_smul lam).add ((hs.η.1.sub hs'.η.1).measurable)).mono
      (𝓕.le T) le_rfl).aestronglyMeasurable
  have hdg : MemLp dg 2 P :=
    memLp_of_meanSq_lt_top hdgm (lt_top_of_ofReal_mul_le (by positivity) le_rfl hdgfin)
  have hterm : ∀ᵐ ω ∂P, ⟪Gx (δX (Fin.last N) ω), δY (Fin.last N) ω⟫_ℝ
      = (1 - lam) * ‖Gx (δX (Fin.last N) ω)‖ ^ 2
        + lam * ⟪gen.g ω (XN ω) (law P XN) - gen.g ω (XN' ω) (law P XN'),
          Gx (δX (Fin.last N) ω)⟫_ℝ
        - ⟪-dg ω, Gx (δX (Fin.last N) ω)⟫_ℝ := by
    filter_upwards [husol.terminal, hvsol.terminal] with ω h1 h2
    have e : δY (Fin.last N) ω = (1 - lam) • Gx (δX (Fin.last N) ω)
        + lam • (gen.g ω (XN ω) (law P XN) - gen.g ω (XN' ω) (law P XN')) + dg ω := by
      change u.Y (Fin.last N) ω - v.Y (Fin.last N) ω = _
      rw [h1, h2]
      simp only [dg, δX, Gx, XN, XN', map_sub]
      module
    rw [e]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_neg_left]
    rw [real_inner_comm (Gx (δX (Fin.last N) ω)), real_inner_comm (Gx (δX (Fin.last N) ω)) (dg ω)]
    ring
  have hmonoT := hH.monotone.terminal XN XN' hXN hXN'
  have iN : Integrable (fun ω => ‖Gx (δX (Fin.last N) ω)‖ ^ 2) P := hgx.norm.integrable_sq
  have iNg : Integrable (fun ω => ⟪gen.g ω (XN ω) (law P XN) - gen.g ω (XN' ω) (law P XN'),
      Gx (δX (Fin.last N) ω)⟫_ℝ) P := integrable_inner_of_memLp hΔg.1 hgx
  have iNd : Integrable (fun ω => ⟪-dg ω, Gx (δX (Fin.last N) ω)⟫_ℝ) P :=
    integrable_inner_of_memLp hdg.neg hgx
  have idg : Integrable (fun ω => ‖dg ω‖ ^ 2) P := hdg.norm.integrable_sq
  have hyoungN : ∫ ω, ⟪-dg ω, Gx (δX (Fin.last N) ω)⟫_ℝ ∂P
      ≤ ε₂ * ∫ ω, ‖Gx (δX (Fin.last N) ω)‖ ^ 2 ∂P + 1 / (4 * ε₂) * ∫ ω, ‖dg ω‖ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iN.const_mul _)
      (idg.const_mul _)]
    refine integral_mono iNd ((iN.const_mul _).add (idg.const_mul _)) fun ω => ?_
    have := inner_le_young (-dg ω) (Gx (δX (Fin.last N) ω)) h₂
    rw [norm_neg] at this
    exact this
  have hIN : I (Fin.last N) = (1 - lam) * ∫ ω, ‖Gx (δX (Fin.last N) ω)‖ ^ 2 ∂P
      + lam * ∫ ω, ⟪gen.g ω (XN ω) (law P XN) - gen.g ω (XN' ω) (law P XN'),
          Gx (δX (Fin.last N) ω)⟫_ℝ ∂P
      - ∫ ω, ⟪-dg ω, Gx (δX (Fin.last N) ω)⟫_ℝ ∂P := by
    have iA : Integrable (fun ω => (1 - lam) * ‖Gx (δX (Fin.last N) ω)‖ ^ 2
        + lam * ⟪gen.g ω (XN ω) (law P XN) - gen.g ω (XN' ω) (law P XN'),
          Gx (δX (Fin.last N) ω)⟫_ℝ) P := (iN.const_mul _).add (iNg.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iN.const_mul _)
      (iNg.const_mul _), ← integral_sub iA iNd]
    exact integral_congr_ae hterm
  -- the initial term
  have hY0 : MemLp (fun ω => Gty (δY 0 ω)) 2 P :=
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)).comp_memLp'
      (hδY 0).2
  have hξd : MemLp (fun ω => ξ₀ ω - ξ₀' ω) 2 P := hξ.2.sub hξ'.2
  have hI0 : I 0 ≤ ε₁ * ∫ ω, ‖Gty (δY 0 ω)‖ ^ 2 ∂P
      + 1 / (4 * ε₁) * ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P := by
    have hX0 : ∀ᵐ ω ∂P, δX 0 ω = ξ₀ ω - ξ₀' ω := by
      filter_upwards [husol.initial, hvsol.initial] with ω h1 h2
      change u.X 0 ω - v.X 0 ω = _
      rw [h1, h2]
    have i1 := hY0.norm.integrable_sq
    have i2 := hξd.norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
      (i2.const_mul _)]
    change ∫ ω, ⟪Gx (δX 0 ω), δY 0 ω⟫_ℝ ∂P ≤ _
    refine integral_mono_ae (integrable_inner_of_memLp ((LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin G)).comp_memLp' (hδX 0).2) (hδY 0).2)
      ((i1.const_mul _).add (i2.const_mul _)) ?_
    filter_upwards [hX0] with ω hω
    have := inner_le_young (δX 0 ω) (Gty (δY 0 ω)) h₁
    rw [hω] at this
    simp only [Gx, Gty] at this ⊢
    rw [inner_toEuclideanLin_left, ← hω]
    rw [hω]
    exact this
  -- the real inequality
  set J := ∫ ω, ‖Gx (δX (Fin.last N) ω)‖ ^ 2 ∂P with hJ_def
  set Y0 := ∫ ω, ‖Gty (δY 0 ω)‖ ^ 2 ∂P with hY0_def
  set Xi := ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P with hXi_def
  set Dg := ∫ ω, ‖dg ω‖ ^ 2 ∂P with hDg_def
  have hJ0 : 0 ≤ J := integral_nonneg fun ω => by positivity
  have hl0' : ∀ i, 0 ≤ l i := fun i => integral_nonneg fun ω => by positivity
  have hr0 : ∀ i, 0 ≤ r i := fun i => integral_nonneg fun ω => by positivity
  have hD0 : ∀ i, 0 ≤ D i := fun i => integral_nonneg fun ω => by positivity
  have hsD : 0 ≤ ∑ i : Fin N, D i * τ ^ 2 := Finset.sum_nonneg fun i _ => by
    have := hD0 i; positivity
  have hreal : min 1 α * J + ∑ i : Fin N, l i * τ
      ≤ ε₁ * Y0 + 1 / (4 * ε₁) * Xi + ε₂ * J + 1 / (4 * ε₂) * Dg + ∑ i : Fin N, r i * τ
        + aprioriConstant G β₁ β₂ L * ∑ i : Fin N, D i * τ ^ 2 := by
    rw [hC]
    have hmonoT' : α * J ≤ ∫ ω, ⟪gen.g ω (XN ω) (law P XN) - gen.g ω (XN' ω) (law P XN'),
        Gx (δX (Fin.last N) ω)⟫_ℝ ∂P := hmonoT
    have f1 : min 1 α * J ≤ 1 * J := mul_le_mul_of_nonneg_right (min_le_left _ _) hJ0
    have f2 : min 1 α * J ≤ α * J := mul_le_mul_of_nonneg_right (min_le_right _ _) hJ0
    have f3 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 1 - lam by linarith)
    have f4 := mul_le_mul_of_nonneg_left f2 hl0
    have f5 := mul_le_mul_of_nonneg_left hmonoT' hl0
    linarith [hIN, hyoungN, hI0, hsum, hsD]
  -- back to `[0, ∞]`
  have iGx : ∀ j, Integrable (fun ω => ‖Gx (δX j ω)‖ ^ 2) P := fun j =>
    ((hδX j).clm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G))).2.norm.integrable_sq
  have iGy : ∀ j, Integrable (fun ω => ‖Gty (δY j ω)‖ ^ 2) P := fun j =>
    ((hδY j).clm (LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin G.transpose))).2.norm.integrable_sq
  have iGz : ∀ i, Integrable (fun ω => ‖Gtz (δZ i ω)‖ ^ 2) P := fun i =>
    ((hδZ i).clm (Mat.leftMulL G.transpose)).2.norm.integrable_sq
  have hlE : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal β₂ * ‖Gx (δX i.castSucc ω)‖ₑ ^ 2
      + ENNReal.ofReal β₁ * (‖Gty (δY i.castSucc ω)‖ₑ ^ 2 + ‖Gtz (δZ i ω)‖ₑ ^ 2) ∂P
      = ENNReal.ofReal (l i) := fun i =>
    lintegral_eq_ofReal_integral (f := fun ω => β₂ * ‖Gx (δX i.castSucc ω)‖ ^ 2
      + β₁ * (‖Gty (δY i.castSucc ω)‖ ^ 2 + ‖Gtz (δZ i ω)‖ ^ 2))
      (((iGx _).const_mul _).add (((iGy _).add (iGz i)).const_mul _))
      (fun ω => by positivity)
      (fun ω => by simp (disch := positivity) only [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul,
        ← ENNReal.ofReal_add])
  have hrE : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal ε₂ * ‖Gx (δX i.castSucc ω)‖ₑ ^ 2
      + ENNReal.ofReal ε₃ * (‖Gty (δY i.castSucc ω)‖ₑ ^ 2 + ‖Gtz (δZ i ω)‖ₑ ^ 2)
      + ENNReal.ofReal (1 / (4 * ε₂) + τ) * ‖df i ω‖ₑ ^ 2
      + ENNReal.ofReal (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db i ω‖ₑ ^ 2
      + ENNReal.ofReal (1 / (4 * ε₃)) * ‖dσ i ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (r i) := fun i =>
    lintegral_eq_ofReal_integral (f := fun ω => ε₂ * ‖Gx (δX i.castSucc ω)‖ ^ 2
      + ε₃ * (‖Gty (δY i.castSucc ω)‖ ^ 2 + ‖Gtz (δZ i ω)‖ ^ 2)
      + (1 / (4 * ε₂) + τ) * ‖df i ω‖ ^ 2 + (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db i ω‖ ^ 2
      + 1 / (4 * ε₃) * ‖dσ i ω‖ ^ 2)
      ((((((iGx _).const_mul _).add (((iGy _).add (iGz i)).const_mul _)).add
        ((hdf i).2.norm.integrable_sq.const_mul _)).add
        ((hdb i).2.norm.integrable_sq.const_mul _)).add
        ((hdσ i).2.norm.integrable_sq.const_mul _))
      (fun ω => by positivity)
      (fun ω => by simp (disch := positivity) only [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul,
        ← ENNReal.ofReal_add])
  have hDE : ∀ i : Fin N, ∫⁻ ω, ‖δX i.castSucc ω‖ₑ ^ 2 + ‖δY i.castSucc ω‖ₑ ^ 2
      + ‖δZ i ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (D i) := fun i =>
    lintegral_eq_ofReal_integral (f := fun ω => ‖δX i.castSucc ω‖ ^ 2 + ‖δY i.castSucc ω‖ ^ 2
      + ‖δZ i ω‖ ^ 2)
      (((hδX _).2.norm.integrable_sq.add (hδY _).2.norm.integrable_sq).add
        (hδZ i).2.norm.integrable_sq)
      (fun ω => by positivity)
      (fun ω => by simp (disch := positivity) only [enorm_sq_eq_ofReal, ← ENNReal.ofReal_add])
  rw [meanSq_eq_ofReal_integral hgx, meanSq_eq_ofReal_integral hY0,
    meanSq_eq_ofReal_integral hξd, meanSq_eq_ofReal_integral hdg] at hcon
  simp only [hlE, hrE, hDE] at hcon
  have eL : ENNReal.ofReal (min 1 α * J + ∑ i : Fin N, l i * τ)
      = ENNReal.ofReal (min 1 α) * ENNReal.ofReal J
        + ∑ i : Fin N, ENNReal.ofReal (l i) * ENNReal.ofReal τ := by
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => by
        have := hl0' i; positivity),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hl0' i; positivity]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hl0' i)
  have eR : ENNReal.ofReal (ε₁ * Y0 + 1 / (4 * ε₁) * Xi + ε₂ * J + 1 / (4 * ε₂) * Dg
        + ∑ i : Fin N, r i * τ + aprioriConstant G β₁ β₂ L * ∑ i : Fin N, D i * τ ^ 2)
      = ENNReal.ofReal ε₁ * ENNReal.ofReal Y0 + ENNReal.ofReal (1 / (4 * ε₁)) * ENNReal.ofReal Xi
        + ENNReal.ofReal ε₂ * ENNReal.ofReal J + ENNReal.ofReal (1 / (4 * ε₂)) * ENNReal.ofReal Dg
        + ∑ i : Fin N, ENNReal.ofReal (r i) * ENNReal.ofReal τ
        + ENNReal.ofReal (aprioriConstant G β₁ β₂ L)
          * ∑ i : Fin N, ENNReal.ofReal (D i) * ENNReal.ofReal (τ ^ 2) := by
    have hY00 : 0 ≤ Y0 := integral_nonneg fun ω => by positivity
    have hXi0 : 0 ≤ Xi := integral_nonneg fun ω => by positivity
    have hDg0 : 0 ≤ Dg := integral_nonneg fun ω => by positivity
    have hsr : 0 ≤ ∑ i : Fin N, r i * τ := Finset.sum_nonneg fun i _ => by
      have := hr0 i; positivity
    have hCp := (aprioriConstant_pos G β₁ β₂ L).le
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) hsr, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul h₁.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h₂.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCp,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hr0 i; positivity,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hD0 i; positivity]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hr0 i)
    · exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hD0 i)
  have key := ENNReal.ofReal_le_ofReal hreal
  rw [eL, eR] at key
  exact absurd key (not_le.2 hcon)

end MVFBSDE
