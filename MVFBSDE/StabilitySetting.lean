/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.StabilityTools

/-!
# The setting of the proof of Proposition 2.1

Two solutions `u = (X, Y, Z, M)` and `v = (X̄, Ȳ, Z̄, M̄)` in `𝒮_N` of the family (2.3) with the
same `λ₀`, the first with a generator `gen` satisfying (H.1), the second with a generator `gen'`,
both adapted, and square-integrable data terms. This is the situation of the proof of
Proposition 2.1 of the paper (arXiv v3; Proposition 2.4 of the journal version) once the
right-hand side of the estimate is finite.

* `Stab.db`, `Stab.dσ`, `Stab.df`, `Stab.dg` are the data terms
  `λ₀(ĥ - h̄)_i + δ(source)_i`, the coefficients taken at `Θ̄_i`, and
  `λ₀(g - ḡ)(X̄_N, ℙ_{X̄_N}) + δη`.
* `Stab.Setting` collects the hypotheses.
* `Stab.Setting.forward`, `Stab.Setting.backward`, `Stab.Setting.terminal` are the difference
  equations of `δX = X - X̄` and `δY = Y - Ȳ`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

namespace Stab

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The drift data term `λ₀(b̂ - b̄)_i + δφ_i`, the coefficients at `(t_i, Θ̄_i, ℙ_{Θ̄_i})`. -/
def db (P : Measure Ω) (T : ℝ) (N : ℕ) (lam : ℝ) (gen gen' : Generator Ω n m d)
    (s s' : Sources Ω n m d N) (v : Tuple Ω n m d N) (i : Fin N) (ω : Ω) : Vec n :=
  lam • (gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
    - gen'.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + (s.φ i ω - s'.φ i ω)

/-- The diffusion data term `λ₀(σ̂ - σ̄)_i + δψ_i`. -/
def dσ (P : Measure Ω) (T : ℝ) (N : ℕ) (lam : ℝ) (gen gen' : Generator Ω n m d)
    (s s' : Sources Ω n m d N) (v : Tuple Ω n m d N) (i : Fin N) (ω : Ω) : Mat n d :=
  lam • (gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
    - gen'.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + (s.ψ i ω - s'.ψ i ω)

/-- The driver data term `λ₀(f̂ - f̄)_i + δγ_i`. -/
def df (P : Measure Ω) (T : ℝ) (N : ℕ) (lam : ℝ) (gen gen' : Generator Ω n m d)
    (s s' : Sources Ω n m d N) (v : Tuple Ω n m d N) (i : Fin N) (ω : Ω) : Vec m :=
  lam • (gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
    - gen'.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + (s.γ i ω - s'.γ i ω)

/-- The terminal data term `λ₀(g - ḡ)(X̄_N, ℙ_{X̄_N}) + δη`. -/
def dg (P : Measure Ω) (N : ℕ) (lam : ℝ) (gen gen' : Generator Ω n m d)
    (s s' : Sources Ω n m d N) (v : Tuple Ω n m d N) (ω : Ω) : Vec m :=
  lam • (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
    - gen'.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))) + (s.η ω - s'.η ω)

/-- The hypotheses of the proof of Proposition 2.1 with adapted coefficients and a finite
right-hand side. -/
structure Setting (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L lam : ℝ) (gen gen' : Generator Ω n m d)
    (s s' : Sources Ω n m d N) (ξ₀ ξ₀' : Ω → Vec n) (W : Fin (N + 1) → Ω → Vec d)
    (u v : Tuple Ω n m d N) : Prop where
  T_pos : 0 < T
  H1 : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L
  adapted : gen.IsAdapted 𝓕 T
  adapted' : gen'.IsAdapted 𝓕 T
  N_pos : 1 ≤ N
  lam_mem : lam ∈ Set.Icc (0 : ℝ) 1
  src : s.Admissible P 𝓕 T N
  src' : s'.Admissible P 𝓕 T N
  init : MemL2At P (𝓕 0) ξ₀
  init' : MemL2At P (𝓕 0) ξ₀'
  drv : IsDrivingMartingale P 𝓕 T N W
  u_mem : InSN P 𝓕 T N W u
  u_sol : SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u
  v_mem : InSN P 𝓕 T N W v
  v_sol : SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W v
  db_L2 : ∀ i, MemLp (db P T N lam gen gen' s s' v i) 2 P
  dσ_L2 : ∀ i, MemLp (dσ P T N lam gen gen' s s' v i) 2 P
  df_L2 : ∀ i, MemLp (df P T N lam gen gen' s s' v i) 2 P
  dg_L2 : MemLp (dg P N lam gen gen' s s' v) 2 P

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d}

/-- A coefficient adapted in the sense of `Generator.IsAdapted`, taken along a tuple of `𝒮_N`
at a grid time, is measurable for the grid σ-algebra. -/
lemma coef_sm (hT : 0 ≤ T) (hN : 1 ≤ N) {F : Type} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hφ : ∀ r ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 r).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 r p.2 μ)
    {w : Tuple Ω n m d N} (hw : InSN P 𝓕 T N W w) (j : Fin N) :
    StronglyMeasurable[𝓕 (gridTime T N j)]
      fun ω => φ ω (gridTime T N j) (w.Θ j ω) (law P (w.Θ j)) :=
  (measurable_comp_prodMk (φ := fun ω θ => φ ω (gridTime T N j) θ (law P (w.Θ j)))
    (hφ _ (gridTime_mem_Icc hT hN j.2.le) _ (law_mem_P2 (hw.memLp_Θ j)))
    (hw.stronglyMeasurable_Θ j).measurable).stronglyMeasurable

/-- The difference of a Lipschitz adapted coefficient along two tuples of `𝒮_N` lies in
`L²(𝓕_{t_j})` and `𝔼|φ(Θ_j) - φ(Θ̄_j)|² ≤ 4 L² (𝔼|δX_j|² + 𝔼|δY_j|² + 𝔼|δZ_j|²)`. -/
lemma coef_diff (hT : 0 ≤ T) (hN : 1 ≤ N) {L : ℝ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hφ : ∀ r ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 r).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 r p.2 μ)
    (hL : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω (gridTime T N j)))
    {u v : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) (hv : InSN P 𝓕 T N W v) (j : Fin N) :
    MemL2At P (𝓕 (gridTime T N j)) (fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
        - φ ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j))) ∧
      ∫ ω, ‖φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
          - φ ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j))‖ ^ 2 ∂P
        ≤ 4 * L ^ 2 * (∫ ω, ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2 ∂P
          + ∫ ω, ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 ∂P
          + ∫ ω, ‖u.Z j ω - v.Z j ω‖ ^ 2 ∂P) := by
  have hm := (coef_sm hT hN φ hφ hu j).sub (coef_sm hT hN φ hφ hv j)
  obtain ⟨h1, h2⟩ := lipschitz_diff_bound (φ := fun ω => φ ω (gridTime T N j)) (hL j)
    (hu.memLp_Θ j) (hv.memLp_Θ j) (hm.mono (𝓕.le _)).aestronglyMeasurable
  refine ⟨⟨hm, h1⟩, h2.trans_eq ?_⟩
  have ix := ((hu.X j.castSucc).2.sub (hv.X j.castSucc).2).norm.integrable_sq
  have iy := ((hu.Y j.castSucc).2.sub (hv.Y j.castSucc).2).norm.integrable_sq
  have iz := ((hu.Z j).2.sub (hv.Z j).2).norm.integrable_sq
  have hΘ : ∀ ω, ‖u.Θ j ω - v.Θ j ω‖ ^ 2 = ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2
      + ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 + ‖u.Z j ω - v.Z j ω‖ ^ 2 := by
    intro ω
    simp only [Tuple.Θ]
    rw [Triple.mk_sub, Triple.norm_sq_mk]
  rw [integral_congr_ae (ae_of_all _ hΘ)]
  have e1 := integral_add (ix.add iy) iz
  have e2 := integral_add ix iy
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2
  rw [e1, e2]

variable {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ} {gen gen' : Generator Ω n m d}
  {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N}

namespace Setting

variable (S : Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v)
include S

lemma lip_b (j : Fin N) : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω (gridTime T N j)) :=
  S.H1.lipschitz.ae.mono fun _ h => (h.1 _ (gridTime_mem_Icc S.T_pos.le S.N_pos j.2.le)).1

lemma lip_σ (j : Fin N) : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω (gridTime T N j)) :=
  S.H1.lipschitz.ae.mono fun _ h => (h.1 _ (gridTime_mem_Icc S.T_pos.le S.N_pos j.2.le)).2.1

lemma lip_f (j : Fin N) : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω (gridTime T N j)) :=
  S.H1.lipschitz.ae.mono fun _ h => (h.1 _ (gridTime_mem_Icc S.T_pos.le S.N_pos j.2.le)).2.2

lemma db_mem (i : Fin N) : MemL2At P (𝓕 (gridTime T N i)) (db P T N lam gen gen' s s' v i) :=
  ⟨(((coef_sm S.T_pos.le S.N_pos gen.b S.adapted.b S.v_mem i).sub
    (coef_sm S.T_pos.le S.N_pos gen'.b S.adapted'.b S.v_mem i)).const_smul lam).add
      ((S.src.φ i).1.sub (S.src'.φ i).1), S.db_L2 i⟩

lemma dσ_mem (i : Fin N) : MemL2At P (𝓕 (gridTime T N i)) (dσ P T N lam gen gen' s s' v i) :=
  ⟨(((coef_sm S.T_pos.le S.N_pos gen.σ S.adapted.σ S.v_mem i).sub
    (coef_sm S.T_pos.le S.N_pos gen'.σ S.adapted'.σ S.v_mem i)).const_smul lam).add
      ((S.src.ψ i).1.sub (S.src'.ψ i).1), S.dσ_L2 i⟩

lemma df_mem (i : Fin N) : MemL2At P (𝓕 (gridTime T N i)) (df P T N lam gen gen' s s' v i) :=
  ⟨(((coef_sm S.T_pos.le S.N_pos gen.f S.adapted.f S.v_mem i).sub
    (coef_sm S.T_pos.le S.N_pos gen'.f S.adapted'.f S.v_mem i)).const_smul lam).add
      ((S.src.γ i).1.sub (S.src'.γ i).1), S.df_L2 i⟩

lemma dX_mem (j : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N j)) (fun ω => u.X j ω - v.X j ω) :=
  (S.u_mem.X j).sub (S.v_mem.X j)

lemma dY_mem (j : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N j)) (fun ω => u.Y j ω - v.Y j ω) :=
  (S.u_mem.Y j).sub (S.v_mem.Y j)

lemma dZ_mem (j : Fin N) : MemL2At P (𝓕 (gridTime T N j)) (fun ω => u.Z j ω - v.Z j ω) :=
  (S.u_mem.Z j).sub (S.v_mem.Z j)

lemma dM_mem (j : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N j)) (fun ω => u.M j ω - v.M j ω) :=
  (S.u_mem.M j).sub (S.v_mem.M j)

lemma dM_mart : IsGridMartingale P 𝓕 T N fun j ω => u.M j ω - v.M j ω :=
  S.u_mem.martingale.sub S.v_mem.martingale

lemma dM_orth : StronglyOrthogonal P 𝓕 T N (fun j ω => u.M j ω - v.M j ω) W := by
  have h := S.u_mem.orthogonal.sub S.v_mem.orthogonal
  have e : (fun j ω => Mat.outer (u.M j ω - v.M j ω) (W j ω)) =
      fun j ω => Mat.outer (u.M j ω) (W j ω) - Mat.outer (v.M j ω) (W j ω) := by
    funext j ω; ext ⟨a, b⟩; simp [sub_mul]
  unfold StronglyOrthogonal
  rw [e]
  exact h

/-- The forward difference equation:
`δX_{i+1} = δX_i + τ_N [(1-λ₀)β₁(-G^*δY_i) + λ₀ δb_i + db_i]
  + [(1-λ₀)β₁(-G^*δZ_i) + λ₀ δσ_i + dσ_i] ΔW_i`. -/
lemma forward (i : Fin N) : ∀ᵐ ω ∂P, u.X i.succ ω - v.X i.succ ω =
    (u.X i.castSucc ω - v.X i.castSucc ω)
      + stepSize T N • ((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose
          (u.Y i.castSucc ω - v.Y i.castSucc ω)
        + lam • (gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
          - gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i)))
        + db P T N lam gen gen' s s' v i ω)
      + Mat.mulVec ((1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)
        + lam • (gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
          - gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i)))
        + dσ P T N lam gen gen' s s' v i ω) (increment W i ω) := by
  have mv : ∀ (A : Mat n d) (w : Vec d), Mat.mulVec A w = Mat.mulVecL A w := fun _ _ => rfl
  have lm : ∀ A : Mat m d, Mat.leftMul G.transpose A = Mat.leftMulL G.transpose A :=
    fun _ => rfl
  filter_upwards [S.u_sol.forward i, S.v_sol.forward i] with ω h1 h2
  rw [increment_apply] at h1 h2
  rw [eq_add_of_sub_eq' h1, eq_add_of_sub_eq' h2]
  simp only [db, dσ, mv, lm, map_sub, map_add, map_smul, map_neg, sub_apply, add_apply,
    smul_apply, neg_apply]
  module

/-- The backward difference equation:
`δY_{i+1} = δY_i - τ_N [(1-λ₀)β₂ G δX_i + λ₀ δf_i + df_i] + δZ_i ΔW_i + ΔδM_i`. -/
lemma backward (i : Fin N) : ∀ᵐ ω ∂P, u.Y i.succ ω - v.Y i.succ ω =
    (u.Y i.castSucc ω - v.Y i.castSucc ω)
      - stepSize T N • ((1 - lam) • β₂ • Matrix.toEuclideanLin G
          (u.X i.castSucc ω - v.X i.castSucc ω)
        + lam • (gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
          - gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i)))
        + df P T N lam gen gen' s s' v i ω)
      + Mat.mulVec (u.Z i ω - v.Z i ω) (increment W i ω)
      + increment (fun j ω => u.M j ω - v.M j ω) i ω := by
  have mv' : ∀ (A : Mat m d) (w : Vec d), Mat.mulVec A w = Mat.mulVecL A w := fun _ _ => rfl
  filter_upwards [S.u_sol.backward i, S.v_sol.backward i] with ω h1 h2
  rw [increment_apply] at h1 h2
  rw [eq_add_of_sub_eq' h1, eq_add_of_sub_eq' h2]
  simp only [df, increment_apply, map_sub, mv', sub_apply]
  module

/-- The terminal condition of the differences:
`δY_N = (1-λ₀) G δX_N + λ₀ (g(X_N, ℙ_{X_N}) - g(X̄_N, ℙ_{X̄_N})) + dg`. -/
lemma terminal : ∀ᵐ ω ∂P, u.Y (Fin.last N) ω - v.Y (Fin.last N) ω =
    (1 - lam) • Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)
      + lam • (gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))
        - gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N))))
      + dg P N lam gen gen' s s' v ω := by
  filter_upwards [S.u_sol.terminal, S.v_sol.terminal] with ω h1 h2
  rw [h1, h2]
  simp only [dg, map_sub]
  module

lemma initial : ∀ᵐ ω ∂P, u.X 0 ω - v.X 0 ω = ξ₀ ω - ξ₀' ω := by
  filter_upwards [S.u_sol.initial, S.v_sol.initial] with ω h1 h2
  rw [h1, h2]

end Setting

end Stab

end MVFBSDE
