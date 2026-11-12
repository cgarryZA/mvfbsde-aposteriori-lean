/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.AprioriTheorem
import MVFBSDE.Efficiency
import MVFBSDE.LinearScheme

/-!
# The continuation step for the family (2.3)

The method of continuation behind Proposition 2.4 of the paper (arXiv v3, lines 1353–1474;
Proposition 2.7 of the journal version). If the system (2.3) is uniquely solvable at `λ₀` for
all sources and its solutions depend stably on the sources, then the map that sends a triple
`θ = (x, y, z)` to the solution of (2.3) at `λ₀` with the sources perturbed by `c` times the
coefficients at `θ` is a contraction for small `c`, and its fixed point solves (2.3) at
`λ₀ + c`.

* `tripleErrorSq u v` is the part of `errorSq u v` without the martingale component; the
  continuation map does not depend on the martingale component of its argument.
* `exists_memL2At_tendsto` is the completeness used: a sequence in `L²(m)` with geometrically
  decreasing increments converges in `L²` to an element of `L²(m)`.
* `contSources` are the perturbed sources `(φ^c, ψ^c, γ^c, η^c)` of the proof.
* `sourceGap s s'` is the right side of Proposition 2.1 for one generator and one initial value.
* `SourceStable` is that estimate for the system (2.3) at one `λ`, and `UniquelySolvable` the
  unique solvability of (2.3) at one `λ` for all sources.
* `uniquelySolvable_add` is the continuation step.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

section Completeness

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma meanSq_le_iff_eLpNorm_le {U : Ω → E} {a : ℝ≥0∞} :
    meanSq P U ≤ a ^ 2 ↔ eLpNorm U 2 P ≤ a := by
  rw [meanSq_eq_eLpNorm_sq]
  exact ENNReal.pow_le_pow_left_iff two_ne_zero

/-- **Completeness of `L²(m)`.** A sequence in `L²(m; E)` whose increments satisfy
`𝔼|f_{k+1} - f_k|² ≤ D / 4^k` with `D < ∞` converges in `L²` to an element of `L²(m; E)`. -/
lemma exists_memL2At_tendsto {m : MeasurableSpace Ω} (hm : m ≤ m0) {f : ℕ → Ω → E}
    (hf : ∀ k, MemL2At P m (f k)) {D : ℝ≥0∞} (hD : D ≠ ∞)
    (h : ∀ k, meanSq P (fun ω => f (k + 1) ω - f k ω) ≤ D / 4 ^ k) :
    ∃ g : Ω → E, MemL2At P m g ∧
      Tendsto (fun k => meanSq P (fun ω => f k ω - g ω)) atTop (𝓝 0) := by
  set F : ℕ → Lp E 2 P := fun k => (hf k).2.toLp (f k) with hF
  set S := D ^ (1 / 2 : ℝ) with hS
  have hSsq : S ^ 2 = D := rpow_half_sq D
  have hS_ne : S ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hedist : ∀ k, edist (F k) (F (k + 1)) ≤ S / 2 ^ k := by
    intro k
    rw [hF, Lp.edist_toLp_toLp, eLpNorm_sub_comm, ← meanSq_le_iff_eLpNorm_le]
    refine (h k).trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, hSsq, ← ENNReal.inv_pow, ← pow_mul,
      mul_comm k 2, pow_mul]
    norm_num
  have hcau : CauchySeq F := cauchySeq_of_edist_le_geometric_two S hS_ne hedist
  obtain ⟨Flim, hlim⟩ := cauchySeq_tendsto_of_complete hcau
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hmem : ∀ k, F k ∈ {g : Lp E 2 P | AEStronglyMeasurable[m] g P} := fun k =>
    ⟨f k, (hf k).1, MemLp.coeFn_toLp _⟩
  have hFm : AEStronglyMeasurable[m] (Flim : Ω → E) P :=
    (isClosed_aestronglyMeasurable hm).mem_of_tendsto hlim (Eventually.of_forall hmem)
  refine ⟨hFm.mk _, ⟨hFm.stronglyMeasurable_mk, (Lp.memLp Flim).ae_eq hFm.ae_eq_mk⟩, ?_⟩
  have hed : Tendsto (fun k => edist (F k) Flim) atTop (𝓝 0) :=
    (tendsto_iff_edist_tendsto_0).1 hlim
  have hsq : Tendsto (fun k => edist (F k) Flim ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hed
    simpa [Function.comp_def] using this
  refine hsq.congr fun k => ?_
  rw [Lp.edist_def, meanSq_eq_eLpNorm_sq]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hf k).2, hFm.ae_eq_mk] with ω h1 h2
  simp [hF, h1, h2]

end Completeness

section Frobenius

variable {k l q : ℕ}

/-- The squared Frobenius norm `∑ᵢⱼ A_ij²` of a real matrix. -/
def frobSq (A : Matrix (Fin k) (Fin l) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma frobSq_nonneg (A : Matrix (Fin k) (Fin l) ℝ) : 0 ≤ frobSq A := by
  unfold frobSq; positivity

lemma frobSq_transpose (A : Matrix (Fin k) (Fin l) ℝ) : frobSq A.transpose = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

lemma norm_toEuclideanLin_sq_le (A : Matrix (Fin k) (Fin l) ℝ) (v : Vec l) :
    ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ frobSq A * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma norm_leftMul_sq_le (A : Matrix (Fin k) (Fin l) ℝ) (z : Mat l q) :
    ‖Mat.leftMul A z‖ ^ 2 ≤ frobSq A * ‖z‖ ^ 2 := by
  rw [Mat.norm_sq_eq, Mat.norm_sq_eq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (f := fun a j => z (a, j) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Mat.leftMul, Mat.ofMatrix_apply, Matrix.mul_apply, Mat.toMatrix_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Frobenius

section TripleError

variable {n m d N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The squared distance of the components `(X, Y, Z)` of two 4-tuples on `π_N`:
`max_{i ≤ N} (𝔼|X_i - X'_i|² + 𝔼|Y_i - Y'_i|²) + ∑_{i<N} 𝔼|Z_i - Z'_i|² τ_N`, the part of
`errorSq` without the martingale component. -/
def tripleErrorSq (P : Measure Ω) (T : ℝ) (N : ℕ) (u v : Tuple Ω n m d N) : ℝ≥0∞ :=
  (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
      + meanSq P (fun ω => u.Y i ω - v.Y i ω))
    + ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (stepSize T N)

lemma tripleErrorSq_le_errorSq (T : ℝ) (u v : Tuple Ω n m d N) :
    tripleErrorSq P T N u v ≤ errorSq P T N u v := le_self_add

lemma meanSq_sub_comm (U V : Ω → E) :
    meanSq P (fun ω => U ω - V ω) = meanSq P (fun ω => V ω - U ω) := by
  unfold meanSq
  simp_rw [← enorm_neg (U _ - V _), neg_sub]

lemma tripleErrorSq_comm (T : ℝ) (u v : Tuple Ω n m d N) :
    tripleErrorSq P T N u v = tripleErrorSq P T N v u := by
  simp only [tripleErrorSq, meanSq_sub_comm (u.X _), meanSq_sub_comm (u.Y _),
    meanSq_sub_comm (u.Z _)]

lemma meanSq_X_le_tripleErrorSq (T : ℝ) (u v : Tuple Ω n m d N) (i : Fin (N + 1)) :
    meanSq P (fun ω => u.X i ω - v.X i ω) ≤ tripleErrorSq P T N u v :=
  le_self_add.trans ((le_iSup (fun i => meanSq P (fun ω => u.X i ω - v.X i ω)
    + meanSq P (fun ω => u.Y i ω - v.Y i ω)) i).trans le_self_add)

lemma meanSq_Y_le_tripleErrorSq (T : ℝ) (u v : Tuple Ω n m d N) (i : Fin (N + 1)) :
    meanSq P (fun ω => u.Y i ω - v.Y i ω) ≤ tripleErrorSq P T N u v :=
  le_add_self.trans ((le_iSup (fun i => meanSq P (fun ω => u.X i ω - v.X i ω)
    + meanSq P (fun ω => u.Y i ω - v.Y i ω)) i).trans le_self_add)

lemma meanSq_Z_le_tripleErrorSq (T : ℝ) (u v : Tuple Ω n m d N) (i : Fin N) :
    meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (stepSize T N)
      ≤ tripleErrorSq P T N u v :=
  (Finset.single_le_sum (f := fun i => meanSq P (fun ω => u.Z i ω - v.Z i ω)
    * ENNReal.ofReal (stepSize T N)) (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self

/-- The maximum in `tripleErrorSq` is at most the sum. -/
lemma tripleErrorSq_le_sum (T : ℝ) (u v : Tuple Ω n m d N) :
    tripleErrorSq P T N u v ≤ (∑ i : Fin (N + 1), (meanSq P (fun ω => u.X i ω - v.X i ω)
      + meanSq P (fun ω => u.Y i ω - v.Y i ω)))
      + ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (stepSize T N) := by
  refine add_le_add_left ?_ _
  exact iSup_le fun i => Finset.single_le_sum (f := fun i =>
    meanSq P (fun ω => u.X i ω - v.X i ω) + meanSq P (fun ω => u.Y i ω - v.Y i ω))
    (fun _ _ => zero_le) (Finset.mem_univ i)

lemma meanSq_sub_le_two {U V R : Ω → E} (h : AEStronglyMeasurable (fun ω => U ω - V ω) P) :
    meanSq P (fun ω => U ω - R ω)
      ≤ 2 * meanSq P (fun ω => U ω - V ω) + 2 * meanSq P (fun ω => V ω - R ω) := by
  have := meanSq_add_le (P := P) (V := fun ω => V ω - R ω) h
  simpa only [sub_add_sub_cancel] using this

/-- The quasi-triangle inequality `D(u, w) ≤ 2 D(u, v) + 2 D(v, w)`. -/
lemma tripleErrorSq_triangle (T : ℝ) {u v w : Tuple Ω n m d N}
    (hX : ∀ i, AEStronglyMeasurable (fun ω => u.X i ω - v.X i ω) P)
    (hY : ∀ i, AEStronglyMeasurable (fun ω => u.Y i ω - v.Y i ω) P)
    (hZ : ∀ i, AEStronglyMeasurable (fun ω => u.Z i ω - v.Z i ω) P) :
    tripleErrorSq P T N u w ≤ 2 * tripleErrorSq P T N u v + 2 * tripleErrorSq P T N v w := by
  unfold tripleErrorSq
  have hsup : (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - w.X i ω)
      + meanSq P (fun ω => u.Y i ω - w.Y i ω))
      ≤ 2 * (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
        + meanSq P (fun ω => u.Y i ω - v.Y i ω))
      + 2 * (⨆ i : Fin (N + 1), meanSq P (fun ω => v.X i ω - w.X i ω)
        + meanSq P (fun ω => v.Y i ω - w.Y i ω)) := by
    refine iSup_le fun i => ?_
    calc meanSq P (fun ω => u.X i ω - w.X i ω) + meanSq P (fun ω => u.Y i ω - w.Y i ω)
        ≤ (2 * meanSq P (fun ω => u.X i ω - v.X i ω) + 2 * meanSq P (fun ω => v.X i ω - w.X i ω))
          + (2 * meanSq P (fun ω => u.Y i ω - v.Y i ω)
            + 2 * meanSq P (fun ω => v.Y i ω - w.Y i ω)) :=
          add_le_add (meanSq_sub_le_two (hX i)) (meanSq_sub_le_two (hY i))
      _ = 2 * (meanSq P (fun ω => u.X i ω - v.X i ω) + meanSq P (fun ω => u.Y i ω - v.Y i ω))
          + 2 * (meanSq P (fun ω => v.X i ω - w.X i ω)
            + meanSq P (fun ω => v.Y i ω - w.Y i ω)) := by ring
      _ ≤ _ := by
          gcongr
          · exact le_iSup (fun i => meanSq P (fun ω => u.X i ω - v.X i ω)
              + meanSq P (fun ω => u.Y i ω - v.Y i ω)) i
          · exact le_iSup (fun i => meanSq P (fun ω => v.X i ω - w.X i ω)
              + meanSq P (fun ω => v.Y i ω - w.Y i ω)) i
  have hsum : ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - w.Z i ω) * ENNReal.ofReal (stepSize T N)
      ≤ 2 * ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (stepSize T N)
        + 2 * ∑ i : Fin N, meanSq P (fun ω => v.Z i ω - w.Z i ω)
          * ENNReal.ofReal (stepSize T N) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    calc meanSq P (fun ω => u.Z i ω - w.Z i ω) * ENNReal.ofReal (stepSize T N)
        ≤ (2 * meanSq P (fun ω => u.Z i ω - v.Z i ω) + 2 * meanSq P (fun ω => v.Z i ω - w.Z i ω))
          * ENNReal.ofReal (stepSize T N) := by gcongr; exact meanSq_sub_le_two (hZ i)
      _ = _ := by ring
  calc _ ≤ (2 * (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
        + meanSq P (fun ω => u.Y i ω - v.Y i ω))
      + 2 * (⨆ i : Fin (N + 1), meanSq P (fun ω => v.X i ω - w.X i ω)
        + meanSq P (fun ω => v.Y i ω - w.Y i ω)))
      + (2 * ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (stepSize T N)
        + 2 * ∑ i : Fin N, meanSq P (fun ω => v.Z i ω - w.Z i ω)
          * ENNReal.ofReal (stepSize T N)) := add_le_add hsup hsum
    _ = _ := by ring

end TripleError

section Sources

variable {n m d N : ℕ}

/-- The perturbed sources of the proof of Proposition 2.4 at a 4-tuple `u = (x, y, z, m)`:
`φ^c_i = c(β₁ G^* y_i + b(t_i, θ_i, ℙ_{θ_i})) + φ̄_i`,
`ψ^c_i = c(β₁ G^* z_i + σ(t_i, θ_i, ℙ_{θ_i})) + ψ̄_i`,
`γ^c_i = c(-β₂ G x_i + f(t_i, θ_i, ℙ_{θ_i})) + γ̄_i` and
`η^c = c(-G x_N + g(x_N, ℙ_{x_N})) + η̄`, with `θ_i = (x_i, y_i, z_i)`. -/
def contSources (P : Measure Ω) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ c : ℝ)
    (gen : Generator Ω n m d) (s : Sources Ω n m d N) (u : Tuple Ω n m d N) :
    Sources Ω n m d N where
  φ i ω := c • (β₁ • Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω)
      + gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) + s.φ i ω
  ψ i ω := c • (β₁ • Mat.leftMul G.transpose (u.Z i ω)
      + gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) + s.ψ i ω
  γ i ω := c • (-(β₂ • Matrix.toEuclideanLin G (u.X i.castSucc ω))
      + gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) + s.γ i ω
  η ω := c • (-Matrix.toEuclideanLin G (u.X (Fin.last N) ω)
      + gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))) + s.η ω

/-- The components `X, Y, Z` of a 4-tuple are adapted to the grid σ-algebras and square
integrable. -/
def Tuple.IsAdaptedL2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (u : Tuple Ω n m d N) : Prop :=
  GridAdaptedL2 P 𝓕 T N u.X ∧ GridAdaptedL2 P 𝓕 T N u.Y ∧ GridAdaptedL2 P 𝓕 T N u.Z

lemma InSN.isAdaptedL2 {𝓕 : Filtration ℝ m0} {T : ℝ} {W : Fin (N + 1) → Ω → Vec d}
    {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) : u.IsAdaptedL2 P 𝓕 T N :=
  ⟨hu.X, hu.Y, hu.Z⟩

/-- The perturbation of the data between two sets of sources, the right side of
Proposition 2.1 for one generator and one initial value:
`𝔼|η - η'|² + ∑_{i<N} (𝔼|γ_i - γ'_i|² + 𝔼|φ_i - φ'_i|² + 𝔼|ψ_i - ψ'_i|²) τ_N`. -/
def sourceGap (P : Measure Ω) (T : ℝ) (N : ℕ) (s s' : Sources Ω n m d N) : ℝ≥0∞ :=
  meanSq P (fun ω => s.η ω - s'.η ω)
    + ∑ i : Fin N,
        (meanSq P (fun ω => s.γ i ω - s'.γ i ω) * ENNReal.ofReal (stepSize T N)
          + meanSq P (fun ω => s.φ i ω - s'.φ i ω) * ENNReal.ofReal (stepSize T N)
          + meanSq P (fun ω => s.ψ i ω - s'.ψ i ω) * ENNReal.ofReal (stepSize T N))

/-- The stability of (2.3) at `λ` under a change of the sources, with constant `C`: two
solutions in `𝒮_N` for admissible sources `s`, `s'` satisfy
`errorSq u u' ≤ C · sourceGap s s'`. -/
def SourceStable (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (C : ℝ) : Prop :=
  ∀ (u : Tuple Ω n m d N) (s : Sources Ω n m d N), InSN P 𝓕 T N W u → s.Admissible P 𝓕 T N →
    SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
  ∀ (u' : Tuple Ω n m d N) (s' : Sources Ω n m d N), InSN P 𝓕 T N W u' →
    s'.Admissible P 𝓕 T N → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s' W u' →
    errorSq P T N u u' ≤ ENNReal.ofReal C * sourceGap P T N s s'

/-- The system (2.3) at `λ` has a unique solution in `𝒮_N` for all admissible sources. -/
def UniquelySolvable (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) : Prop :=
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u) ∧
    ∀ u v : Tuple Ω n m d N,
      InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
      InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v → u.AEEq P v

/-- The fixed-point identity: if the components `X, Y, Z` of `v` and `u` agree almost surely,
then `u` solves (2.3) at `λ₀` with the sources perturbed at `v` exactly when it solves (2.3) at
`λ₀ + c` with the original sources. -/
lemma solvesLambda_contSources_iff {T : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ lam₀ c : ℝ}
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {s : Sources Ω n m d N}
    {W : Fin (N + 1) → Ω → Vec d} {u v : Tuple Ω n m d N}
    (hX : ∀ i, v.X i =ᵐ[P] u.X i) (hY : ∀ i, v.Y i =ᵐ[P] u.Y i) (hZ : ∀ i, v.Z i =ᵐ[P] u.Z i) :
    SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen (contSources P T N G β₁ β₂ c gen s v) W u ↔
      SolvesLambda P T N G β₁ β₂ (lam₀ + c) ξ₀ gen s W u := by
  have hΘ : ∀ i, v.Θ i =ᵐ[P] u.Θ i := fun i => by
    filter_upwards [hX i.castSucc, hY i.castSucc, hZ i] with ω h1 h2 h3
    simp [Tuple.Θ, h1, h2, h3]
  have hlaw : ∀ i, law P (v.Θ i) = law P (u.Θ i) := fun i => Measure.map_congr (hΘ i)
  have hlawN : law P (v.X (Fin.last N)) = law P (u.X (Fin.last N)) :=
    Measure.map_congr (hX _)
  have hfwd : ∀ i : Fin N, ∀ᵐ ω ∂P,
      stepSize T N • ((1 - lam₀) • β₁ • -Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω)
        + lam₀ • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
        + (contSources P T N G β₁ β₂ c gen s v).φ i ω)
      + Mat.mulVec ((1 - lam₀) • β₁ • -Mat.leftMul G.transpose (u.Z i ω)
        + lam₀ • gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
        + (contSources P T N G β₁ β₂ c gen s v).ψ i ω) (increment W i ω)
      = stepSize T N • ((1 - (lam₀ + c)) • β₁ • -Matrix.toEuclideanLin G.transpose
          (u.Y i.castSucc ω)
        + (lam₀ + c) • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.φ i ω)
      + Mat.mulVec ((1 - (lam₀ + c)) • β₁ • -Mat.leftMul G.transpose (u.Z i ω)
        + (lam₀ + c) • gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.ψ i ω)
        (increment W i ω) := fun i => by
    filter_upwards [hY i.castSucc, hZ i, hΘ i] with ω h2 h3 h4
    simp only [contSources, h2, h3, h4, hlaw]
    congr 2 <;> module
  have hbwd : ∀ i : Fin N, ∀ᵐ ω ∂P,
      -(stepSize T N • ((1 - lam₀) • β₂ • Matrix.toEuclideanLin G (u.X i.castSucc ω)
        + lam₀ • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
        + (contSources P T N G β₁ β₂ c gen s v).γ i ω))
      = -(stepSize T N • ((1 - (lam₀ + c)) • β₂ • Matrix.toEuclideanLin G (u.X i.castSucc ω)
        + (lam₀ + c) • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.γ i ω)) :=
    fun i => by
    filter_upwards [hX i.castSucc, hΘ i] with ω h1 h4
    simp only [contSources, h1, h4, hlaw]
    congr 2
    module
  have hterm : ∀ᵐ ω ∂P,
      (1 - lam₀) • Matrix.toEuclideanLin G (u.X (Fin.last N) ω)
        + lam₀ • gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))
        + (contSources P T N G β₁ β₂ c gen s v).η ω
      = (1 - (lam₀ + c)) • Matrix.toEuclideanLin G (u.X (Fin.last N) ω)
        + (lam₀ + c) • gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))) + s.η ω := by
    filter_upwards [hX (Fin.last N)] with ω h1
    simp only [contSources, h1, hlawN]
    module
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, h.initial, ?_⟩
    · filter_upwards [h.forward i, hfwd i] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [h.backward i, hbwd i] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [h.terminal, hterm] with ω h1 h2
      rw [h1, h2]
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, h.initial, ?_⟩
    · filter_upwards [h.forward i, hfwd i] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [h.backward i, hbwd i] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [h.terminal, hterm] with ω h1 h2
      rw [h1, h2]

end Sources

section Admissible

variable {n m d N : ℕ}

/-- A coefficient that is Lipschitz in the state and the law and square integrable at
`(0, δ₀)` is square integrable at every square-integrable random variable and its law. -/
lemma memLp_of_isLipschitzW2 [IsProbabilityMeasure P] {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    {L : ℝ} {φ : Ω → E → Measure E → F} (hφ : ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω))
    (h0 : MemLp (fun ω => φ ω 0 (Measure.dirac 0)) 2 P) {X : Ω → E} (hX : MemLp X 2 P)
    (hm : AEStronglyMeasurable (fun ω => φ ω (X ω) (law P X)) P) :
    MemLp (fun ω => φ ω (X ω) (law P X)) 2 P := by
  have hlaw : law P (fun _ : Ω => (0 : E)) = Measure.dirac 0 := by
    simp [law, Measure.map_const]
  have hd := (lipschitz_diff_bound hφ hX (MemLp.zero' (μ := P) (p := 2))
    (by rw [hlaw]; exact hm.sub h0.1)).1
  rw [hlaw] at hd
  have := hd.add h0
  convert this using 1
  funext ω
  simp

/-- The perturbed sources at an adapted square-integrable tuple are admissible, for an adapted
generator satisfying (H.1)(2) and (H.1)(3). -/
lemma contSources_admissible [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
    (hT : 0 < T) (hN : 1 ≤ N) {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ c L : ℝ}
    {gen : Generator Ω n m d} (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L)
    (hci : CoeffIntegrability P 𝓕 T gen) {s : Sources Ω n m d N}
    (hs : s.Admissible P 𝓕 T N) {u : Tuple Ω n m d N} (hu : u.IsAdaptedL2 P 𝓕 T N) :
    (contSources P T N G β₁ β₂ c gen s u).Admissible P 𝓕 T N := by
  obtain ⟨hX, hY, hZ⟩ := hu
  have ht : ∀ j : Fin N, gridTime T N j ∈ Set.Icc 0 T := fun j =>
    gridTime_mem_Icc hT.le hN j.2.le
  have hΘ : ∀ j : Fin N, MemL2At P (𝓕 (gridTime T N j)) (u.Θ j) := fun j =>
    ⟨stronglyMeasurable_tripleMk (hX j.castSucc).1 (hY j.castSucc).1 (hZ j).1,
      memLp_tripleMk (hX j.castSucc).2 (hY j.castSucc).2 (hZ j).2⟩
  have coef : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology F] (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
        Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ) →
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω t)) →
      (∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => φ ω t 0 (Measure.dirac 0)) →
      ∀ j : Fin N, MemL2At P (𝓕 (gridTime T N j))
        fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)) := by
    intro F _ _ _ _ φ hφ hL h0 j
    have hsm : StronglyMeasurable[𝓕 (gridTime T N j)]
        fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)) :=
      (measurable_comp_prodMk (φ := fun ω θ => φ ω (gridTime T N j) θ (law P (u.Θ j)))
        (hφ _ (ht j) _ (law_mem_P2 (hΘ j).2)) (hΘ j).1.measurable).stronglyMeasurable
    exact ⟨hsm, memLp_of_isLipschitzW2 (hL _ (ht j)) (h0 _ (ht j)).2 (hΘ j).2
      (hsm.mono (𝓕.le _)).aestronglyMeasurable⟩
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  have hLf : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.2
  have hLg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hlip.ae.mono fun _ h => h.2
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · exact ((((hY j.castSucc).toEuclideanLin G.transpose).const_smul β₁).add
      (coef gen.b had.b hLb hci.b j)).const_smul c |>.add (hs.φ j)
  · exact ((((hZ j).leftMul G.transpose).const_smul β₁).add
      (coef gen.σ had.σ hLσ hci.σ j)).const_smul c |>.add (hs.ψ j)
  · exact ((((hX j.castSucc).toEuclideanLin G).const_smul β₂).neg.add
      (coef gen.f had.f hLf hci.f j)).const_smul c |>.add (hs.γ j)
  · have hXN : MemL2At P (𝓕 T) (u.X (Fin.last N)) := by
      have := hX (Fin.last N)
      rwa [gridTime_last hN] at this
    have hsm : StronglyMeasurable[𝓕 T]
        fun ω => gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))) :=
      (measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P (u.X (Fin.last N))))
        (had.g _ (law_mem_P2 hXN.2)) hXN.1.measurable).stronglyMeasurable
    have hg : MemL2At P (𝓕 T)
        fun ω => gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))) :=
      ⟨hsm, memLp_of_isLipschitzW2 hLg hci.g.2 hXN.2 (hsm.mono (𝓕.le _)).aestronglyMeasurable⟩
    exact ((hXN.toEuclideanLin G).neg.add hg).const_smul c |>.add hs.η

end Admissible

section Contraction

variable {n m d N : ℕ}

/-- The constant of the second inequality of the proof of Proposition 2.4:
`𝔼|η^c - η̃^c|² + ∑ (𝔼|γ^c_i - γ̃^c_i|² + 𝔼|φ^c_i - φ̃^c_i|² + 𝔼|ψ^c_i - ψ̃^c_i|²) τ_N` is at most
`c²` times this constant times the squared distance of the arguments. It is a function of
`T, G, β₁, β₂, L` only. -/
def contConstant (T : ℝ) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ L : ℝ) : ℝ :=
  (2 * β₁ ^ 2 * frobSq G + 2 * β₂ ^ 2 * frobSq G + 8 * L ^ 2 + 2 * frobSq G) * (3 * T + 4)

lemma contConstant_nonneg {T : ℝ} (hT : 0 ≤ T) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ L : ℝ) : 0 ≤ contConstant T G β₁ β₂ L := by
  unfold contConstant
  have := frobSq_nonneg G
  positivity

lemma meanSq_clm_le {k : ℕ} {E : Type*} [NormedAddCommGroup E] (A : E → Vec k) {F : ℝ}
    (hA : ∀ v, ‖A v‖ ^ 2 ≤ F * ‖v‖ ^ 2) (hF : 0 ≤ F) (U : Ω → E) :
    meanSq P (fun ω => A (U ω)) ≤ ENNReal.ofReal F * meanSq P U := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  simp only [enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_mul hF]
  exact ENNReal.ofReal_le_ofReal (hA _)

lemma meanSq_clm_le' {k q : ℕ} {E : Type*} [NormedAddCommGroup E] (A : E → Mat k q)
    {F : ℝ} (hA : ∀ v, ‖A v‖ ^ 2 ≤ F * ‖v‖ ^ 2) (hF : 0 ≤ F) (U : Ω → E) :
    meanSq P (fun ω => A (U ω)) ≤ ENNReal.ofReal F * meanSq P U := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  simp only [enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_mul hF]
  exact ENNReal.ofReal_le_ofReal (hA _)

lemma two_ofReal_comb_le {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + 2 * b ≤ K)
    {x y S : ℝ≥0∞} (hx : x ≤ S) (hy : y ≤ S) :
    2 * (ENNReal.ofReal a * x) + 2 * (ENNReal.ofReal b * y) ≤ ENNReal.ofReal K * S := by
  calc 2 * (ENNReal.ofReal a * x) + 2 * (ENNReal.ofReal b * y)
      ≤ 2 * (ENNReal.ofReal a * S) + 2 * (ENNReal.ofReal b * S) := by gcongr
    _ = ENNReal.ofReal (2 * a + 2 * b) * S := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal K * S := by gcongr

/-- **The second inequality of the proof of Proposition 2.4.** The perturbation between the
sources perturbed at two adapted square-integrable tuples is at most
`c² · contConstant · tripleErrorSq`. -/
lemma sourceGap_contSources_le [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
    (hT : 0 < T) (hN : 1 ≤ N) {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ c L : ℝ}
    {gen : Generator Ω n m d} (hlip : LipschitzH1 P T gen L) (s : Sources Ω n m d N)
    {u v : Tuple Ω n m d N} (hu : u.IsAdaptedL2 P 𝓕 T N) (hv : v.IsAdaptedL2 P 𝓕 T N) :
    sourceGap P T N (contSources P T N G β₁ β₂ c gen s u) (contSources P T N G β₁ β₂ c gen s v)
      ≤ ENNReal.ofReal (c ^ 2 * contConstant T G β₁ β₂ L) * tripleErrorSq P T N u v := by
  set F := frobSq G with hFdef
  have hF : 0 ≤ F := frobSq_nonneg G
  have hFt : frobSq G.transpose = F := frobSq_transpose G
  set K₁ := 2 * β₁ ^ 2 * F + 2 * β₂ ^ 2 * F + 8 * L ^ 2 + 2 * F with hK₁def
  have hK₁0 : 0 ≤ K₁ := by positivity
  set τ := stepSize T N with hτdef
  set τ' := ENNReal.ofReal τ with hτ'
  set D := tripleErrorSq P T N u v with hD
  have ht : ∀ j : Fin N, gridTime T N j ∈ Set.Icc 0 T := fun j =>
    gridTime_mem_Icc hT.le hN j.2.le
  have aeX : ∀ i, AEStronglyMeasurable (fun ω => u.X i ω - v.X i ω) P := fun i =>
    ((hu.1 i).2.sub (hv.1 i).2).1
  have aeY : ∀ i, AEStronglyMeasurable (fun ω => u.Y i ω - v.Y i ω) P := fun i =>
    ((hu.2.1 i).2.sub (hv.2.1 i).2).1
  have hΘu : ∀ j : Fin N, MemLp (u.Θ j) 2 P := fun j =>
    memLp_tripleMk (hu.1 j.castSucc).2 (hu.2.1 j.castSucc).2 (hu.2.2 j).2
  have hΘv : ∀ j : Fin N, MemLp (v.Θ j) 2 P := fun j =>
    memLp_tripleMk (hv.1 j.castSucc).2 (hv.2.1 j.castSucc).2 (hv.2.2 j).2
  -- the sum `S_j = 𝔼|δX_j|² + 𝔼|δY_j|² + 𝔼|δZ_j|²`
  set S : Fin N → ℝ≥0∞ := fun j => meanSq P (fun ω => u.X j.castSucc ω - v.X j.castSucc ω)
    + meanSq P (fun ω => u.Y j.castSucc ω - v.Y j.castSucc ω)
    + meanSq P (fun ω => u.Z j ω - v.Z j ω) with hSdef
  have hΘS : ∀ j, meanSq P (fun ω => u.Θ j ω - v.Θ j ω) ≤ S j := fun j =>
    meanSq_tripleMk_sub_le (aeX _) (aeY _)
  have hLip : ∀ {E : Type} [NormedAddCommGroup E] (φ : Ω → ℝ → Triple n m d →
      Measure (Triple n m d) → E), (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω t)) →
      ∀ j : Fin N, meanSq P (fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
        - φ ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j))) ≤ ENNReal.ofReal (4 * L ^ 2) * S j :=
    fun φ hφ j => (meanSq_sub_le_of_isLipschitzW2 (hφ _ (ht j)) (hΘu j) (hΘv j)).trans
      (by gcongr; exact hΘS j)
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  have hLf : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.2
  have hLg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hlip.ae.mono fun _ h => h.2
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hXS : ∀ j, meanSq P (fun ω => u.X j.castSucc ω - v.X j.castSucc ω) ≤ S j := fun j =>
    le_self_add.trans le_self_add
  have hYS : ∀ j, meanSq P (fun ω => u.Y j.castSucc ω - v.Y j.castSucc ω) ≤ S j := fun j =>
    le_add_self.trans le_self_add
  have hZS : ∀ j, meanSq P (fun ω => u.Z j ω - v.Z j ω) ≤ S j := fun j => le_add_self
  have hGx : ∀ w, ‖Matrix.toEuclideanLin G w‖ ^ 2 ≤ F * ‖w‖ ^ 2 := norm_toEuclideanLin_sq_le G
  have hGy : ∀ w, ‖Matrix.toEuclideanLin G.transpose w‖ ^ 2 ≤ F * ‖w‖ ^ 2 := fun w =>
    hFt ▸ norm_toEuclideanLin_sq_le G.transpose w
  have hGz : ∀ w : Mat m d, ‖Mat.leftMul G.transpose w‖ ^ 2 ≤ F * ‖w‖ ^ 2 := fun w =>
    hFt ▸ norm_leftMul_sq_le G.transpose w
  have hlMsub : ∀ a b : Mat m d, Mat.leftMul G.transpose (a - b)
      = Mat.leftMul G.transpose a - Mat.leftMul G.transpose b := fun a b => by
    simpa using (Mat.leftMulL (l := d) G.transpose).map_sub a b
  -- the three terms at step `j`
  have hφ : ∀ j : Fin N, meanSq P (fun ω => (contSources P T N G β₁ β₂ c gen s u).φ j ω
      - (contSources P T N G β₁ β₂ c gen s v).φ j ω)
      ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K₁ * S j) := by
    intro j
    have e : (fun ω => (contSources P T N G β₁ β₂ c gen s u).φ j ω
        - (contSources P T N G β₁ β₂ c gen s v).φ j ω) = fun ω => c • (β₁ •
          Matrix.toEuclideanLin G.transpose (u.Y j.castSucc ω - v.Y j.castSucc ω)
          + (gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.b ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j)))) := by
      funext ω; simp only [contSources, map_sub]; module
    rw [e, meanSq_smul]
    gcongr
    have hA : AEStronglyMeasurable (fun ω => β₁ •
        Matrix.toEuclideanLin G.transpose (u.Y j.castSucc ω - v.Y j.castSucc ω)) P :=
      (Continuous.comp_aestronglyMeasurable
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)).continuous
        (aeY _)).const_smul β₁
    refine (meanSq_add_le hA).trans ?_
    rw [meanSq_smul]
    have h1 := meanSq_clm_le (P := P) (Matrix.toEuclideanLin G.transpose) hGy hF
      (fun ω => u.Y j.castSucc ω - v.Y j.castSucc ω)
    calc 2 * (ENNReal.ofReal (β₁ ^ 2) * meanSq P (fun ω =>
          Matrix.toEuclideanLin G.transpose (u.Y j.castSucc ω - v.Y j.castSucc ω)))
          + 2 * meanSq P (fun ω => gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.b ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j)))
        ≤ 2 * (ENNReal.ofReal (β₁ ^ 2) * (ENNReal.ofReal F
            * meanSq P (fun ω => u.Y j.castSucc ω - v.Y j.castSucc ω)))
          + 2 * (ENNReal.ofReal (4 * L ^ 2) * S j) := by
          have h2 := hLip gen.b hLb j
          gcongr
      _ = 2 * (ENNReal.ofReal (β₁ ^ 2 * F)
            * meanSq P (fun ω => u.Y j.castSucc ω - v.Y j.castSucc ω))
          + 2 * (ENNReal.ofReal (4 * L ^ 2) * S j) := by
          rw [← mul_assoc (ENNReal.ofReal (β₁ ^ 2)), ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal K₁ * S j :=
          two_ofReal_comb_le (by positivity) (by positivity)
            (by nlinarith [sq_nonneg β₂, mul_nonneg (sq_nonneg β₂) hF]) (hYS j) le_rfl
  have hψ : ∀ j : Fin N, meanSq P (fun ω => (contSources P T N G β₁ β₂ c gen s u).ψ j ω
      - (contSources P T N G β₁ β₂ c gen s v).ψ j ω)
      ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K₁ * S j) := by
    intro j
    have e : (fun ω => (contSources P T N G β₁ β₂ c gen s u).ψ j ω
        - (contSources P T N G β₁ β₂ c gen s v).ψ j ω) = fun ω => c • (β₁ •
          Mat.leftMul G.transpose (u.Z j ω - v.Z j ω)
          + (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.σ ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j)))) := by
      funext ω; simp only [contSources, hlMsub]; module
    rw [e, meanSq_smul]
    gcongr
    have hA : AEStronglyMeasurable (fun ω => β₁ •
        Mat.leftMul G.transpose (u.Z j ω - v.Z j ω)) P :=
      ((Mat.leftMulL G.transpose).continuous.comp_aestronglyMeasurable
        ((hu.2.2 j).2.sub (hv.2.2 j).2).1).const_smul β₁
    refine (meanSq_add_le hA).trans ?_
    rw [meanSq_smul]
    have h1 := meanSq_clm_le' (P := P) (Mat.leftMul G.transpose) hGz hF
      (fun ω => u.Z j ω - v.Z j ω)
    calc 2 * (ENNReal.ofReal (β₁ ^ 2) * meanSq P (fun ω =>
          Mat.leftMul G.transpose (u.Z j ω - v.Z j ω)))
          + 2 * meanSq P (fun ω => gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.σ ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j)))
        ≤ 2 * (ENNReal.ofReal (β₁ ^ 2) * (ENNReal.ofReal F
            * meanSq P (fun ω => u.Z j ω - v.Z j ω)))
          + 2 * (ENNReal.ofReal (4 * L ^ 2) * S j) := by
          have h2 := hLip gen.σ hLσ j
          gcongr
      _ = 2 * (ENNReal.ofReal (β₁ ^ 2 * F) * meanSq P (fun ω => u.Z j ω - v.Z j ω))
          + 2 * (ENNReal.ofReal (4 * L ^ 2) * S j) := by
          rw [← mul_assoc (ENNReal.ofReal (β₁ ^ 2)), ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal K₁ * S j :=
          two_ofReal_comb_le (by positivity) (by positivity)
            (by nlinarith [sq_nonneg β₂, mul_nonneg (sq_nonneg β₂) hF]) (hZS j) le_rfl
  have hγ : ∀ j : Fin N, meanSq P (fun ω => (contSources P T N G β₁ β₂ c gen s u).γ j ω
      - (contSources P T N G β₁ β₂ c gen s v).γ j ω)
      ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K₁ * S j) := by
    intro j
    have e : (fun ω => (contSources P T N G β₁ β₂ c gen s u).γ j ω
        - (contSources P T N G β₁ β₂ c gen s v).γ j ω) = fun ω => c • ((-β₂) •
          Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)
          + (gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.f ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j)))) := by
      funext ω; simp only [contSources, map_sub]; module
    rw [e, meanSq_smul]
    gcongr
    have hA : AEStronglyMeasurable (fun ω => (-β₂) •
        Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)) P :=
      (Continuous.comp_aestronglyMeasurable
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)).continuous
        (aeX _)).const_smul (-β₂)
    refine (meanSq_add_le hA).trans ?_
    rw [meanSq_smul]
    have h1 := meanSq_clm_le (P := P) (Matrix.toEuclideanLin G) hGx hF
      (fun ω => u.X j.castSucc ω - v.X j.castSucc ω)
    calc 2 * (ENNReal.ofReal ((-β₂) ^ 2) * meanSq P (fun ω =>
          Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)))
          + 2 * meanSq P (fun ω => gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.f ω (gridTime T N j) (v.Θ j ω) (law P (v.Θ j)))
        ≤ 2 * (ENNReal.ofReal ((-β₂) ^ 2) * (ENNReal.ofReal F
            * meanSq P (fun ω => u.X j.castSucc ω - v.X j.castSucc ω)))
          + 2 * (ENNReal.ofReal (4 * L ^ 2) * S j) := by
          have h2 := hLip gen.f hLf j
          gcongr
      _ = 2 * (ENNReal.ofReal ((-β₂) ^ 2 * F)
            * meanSq P (fun ω => u.X j.castSucc ω - v.X j.castSucc ω))
          + 2 * (ENNReal.ofReal (4 * L ^ 2) * S j) := by
          rw [← mul_assoc (ENNReal.ofReal ((-β₂) ^ 2)), ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal K₁ * S j :=
          two_ofReal_comb_le (by positivity) (by positivity)
            (by nlinarith [sq_nonneg β₁, mul_nonneg (sq_nonneg β₁) hF]) (hXS j) le_rfl
  have hη : meanSq P (fun ω => (contSources P T N G β₁ β₂ c gen s u).η ω
      - (contSources P T N G β₁ β₂ c gen s v).η ω)
      ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K₁
        * meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)) := by
    have e : (fun ω => (contSources P T N G β₁ β₂ c gen s u).η ω
        - (contSources P T N G β₁ β₂ c gen s v).η ω) = fun ω => c • ((-1 : ℝ) •
          Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)
          + (gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))
            - gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N))))) := by
      funext ω; simp only [contSources, map_sub]; module
    rw [e, meanSq_smul]
    gcongr
    have hA : AEStronglyMeasurable (fun ω => (-1 : ℝ) •
        Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)) P :=
      (Continuous.comp_aestronglyMeasurable
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)).continuous
        (aeX _)).const_smul (-1 : ℝ)
    refine (meanSq_add_le hA).trans ?_
    rw [meanSq_smul]
    have h1 := meanSq_clm_le (P := P) (Matrix.toEuclideanLin G) hGx hF
      (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)
    have h2 := meanSq_sub_le_of_isLipschitzW2 hLg (hu.1 (Fin.last N)).2 (hv.1 (Fin.last N)).2
    calc 2 * (ENNReal.ofReal ((-1 : ℝ) ^ 2) * meanSq P (fun ω =>
          Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)))
          + 2 * meanSq P (fun ω => gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))
            - gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N))))
        ≤ 2 * (ENNReal.ofReal ((-1 : ℝ) ^ 2) * (ENNReal.ofReal F
            * meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)))
          + 2 * (ENNReal.ofReal (4 * L ^ 2)
            * meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)) := by
          gcongr
      _ = 2 * (ENNReal.ofReal ((-1 : ℝ) ^ 2 * F)
            * meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω))
          + 2 * (ENNReal.ofReal (4 * L ^ 2)
            * meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)) := by
          rw [← mul_assoc (ENNReal.ofReal ((-1 : ℝ) ^ 2)), ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ _ :=
          two_ofReal_comb_le (by positivity) (by positivity)
            (by nlinarith [mul_nonneg (sq_nonneg β₁) hF, mul_nonneg (sq_nonneg β₂) hF])
            le_rfl le_rfl
  -- the sum over the steps
  set DXY := ⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
      + meanSq P (fun ω => u.Y i ω - v.Y i ω) with hDXY
  have hNτ : (N : ℝ≥0∞) * τ' = ENNReal.ofReal T := by
    rw [hτ', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [τ, stepSize]
    field_simp
  have hSsum : ∑ j : Fin N, S j * τ' ≤ ENNReal.ofReal T * D + D := by
    have h1 : ∑ j : Fin N, S j * τ' = ∑ j : Fin N,
        (meanSq P (fun ω => u.X j.castSucc ω - v.X j.castSucc ω)
          + meanSq P (fun ω => u.Y j.castSucc ω - v.Y j.castSucc ω)) * τ'
        + ∑ j : Fin N, meanSq P (fun ω => u.Z j ω - v.Z j ω) * τ' := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
    rw [h1]
    gcongr
    · calc ∑ j : Fin N, (meanSq P (fun ω => u.X j.castSucc ω - v.X j.castSucc ω)
            + meanSq P (fun ω => u.Y j.castSucc ω - v.Y j.castSucc ω)) * τ'
          ≤ ∑ _j : Fin N, DXY * τ' := Finset.sum_le_sum fun j _ => by
            gcongr
            exact le_iSup (fun i => meanSq P (fun ω => u.X i ω - v.X i ω)
              + meanSq P (fun ω => u.Y i ω - v.Y i ω)) j.castSucc
        _ = ENNReal.ofReal T * DXY := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hNτ]
            ring
        _ ≤ ENNReal.ofReal T * D := by gcongr; exact le_self_add
    · exact le_add_self
  have hXN : meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω) ≤ D :=
    meanSq_X_le_tripleErrorSq T u v _
  set Q := ENNReal.ofReal (c ^ 2) * ENNReal.ofReal K₁ with hQ
  calc sourceGap P T N (contSources P T N G β₁ β₂ c gen s u)
        (contSources P T N G β₁ β₂ c gen s v)
      ≤ Q * meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)
        + ∑ j : Fin N, 3 * (Q * (S j * τ')) := by
        unfold sourceGap
        refine add_le_add (hη.trans_eq (by rw [hQ, mul_assoc]))
          (Finset.sum_le_sum fun j _ => ?_)
        calc _ ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K₁ * S j) * τ'
              + ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K₁ * S j) * τ'
              + ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K₁ * S j) * τ' := by
              gcongr
              · exact hγ j
              · exact hφ j
              · exact hψ j
          _ = _ := by rw [hQ]; ring
    _ = Q * (meanSq P (fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)
        + 3 * ∑ j : Fin N, S j * τ') := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ Q * (D + 3 * (ENNReal.ofReal T * D + D)) := by gcongr
    _ = ENNReal.ofReal (c ^ 2 * contConstant T G β₁ β₂ L) * D := by
        have h3 : ENNReal.ofReal (3 * T + 4) = 3 * ENNReal.ofReal T + 4 := by
          rw [ENNReal.ofReal_add (by positivity) (by norm_num),
            ENNReal.ofReal_mul (by norm_num)]
          simp
        rw [contConstant, ← hFdef, ← hK₁def, ENNReal.ofReal_mul hc2,
          ENNReal.ofReal_mul hK₁0, h3, hQ]
        ring

end Contraction

section Step

variable {n m d N : ℕ}

lemma meanSq_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {U : Ω → E}
    (hU : AEStronglyMeasurable U P) : meanSq P U = 0 ↔ U =ᵐ[P] 0 := by
  unfold meanSq
  rw [lintegral_eq_zero_iff' (hU.enorm.pow_const 2)]
  refine Filter.eventually_congr (Eventually.of_forall fun ω => ?_)
  simp

lemma eq_zero_of_le_inv_four_mul {x : ℝ≥0∞} (h : x ≤ 4⁻¹ * x) (hx : x ≠ ∞) : x = 0 := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hx) h
  rw [ENNReal.toReal_mul] at h1
  have h4 : (4⁻¹ : ℝ≥0∞).toReal = 4⁻¹ := by simp
  rw [h4] at h1
  have h0 : x.toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := x)]
  rcases (ENNReal.toReal_eq_zero_iff x).1 h0 with h' | h'
  · exact h'
  · exact absurd h' hx

lemma tripleErrorSq_lt_top {𝓕 : Filtration ℝ m0} {T : ℝ} {u v : Tuple Ω n m d N}
    (hu : u.IsAdaptedL2 P 𝓕 T N) (hv : v.IsAdaptedL2 P 𝓕 T N) :
    tripleErrorSq P T N u v < ∞ := by
  refine (tripleErrorSq_le_sum T u v).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.add_lt_top.2
      ⟨meanSq_lt_top_of_memLp ((hu.1 i).2.sub (hv.1 i).2),
        meanSq_lt_top_of_memLp ((hu.2.1 i).2.sub (hv.2.1 i).2)⟩
  · exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top
      (meanSq_lt_top_of_memLp ((hu.2.2 i).2.sub (hv.2.2 i).2)) ENNReal.ofReal_lt_top

lemma ae_eq_of_tripleErrorSq_eq_zero {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 < T) (hN : 1 ≤ N)
    {u v : Tuple Ω n m d N} (hu : u.IsAdaptedL2 P 𝓕 T N) (hv : v.IsAdaptedL2 P 𝓕 T N)
    (h : tripleErrorSq P T N u v = 0) :
    (∀ i, u.X i =ᵐ[P] v.X i) ∧ (∀ i, u.Y i =ᵐ[P] v.Y i) ∧ (∀ i, u.Z i =ᵐ[P] v.Z i) := by
  have hτ : ENNReal.ofReal (stepSize T N) ≠ 0 := by
    simpa using LinearScheme.stepSize_pos hT hN
  have conv : ∀ {E : Type} [NormedAddCommGroup E] {U V : Ω → E}, MemLp U 2 P → MemLp V 2 P →
      meanSq P (fun ω => U ω - V ω) = 0 → U =ᵐ[P] V := by
    intro E _ U V hU hV h0
    filter_upwards [(meanSq_eq_zero_iff (hU.sub hV).1).1 h0] with ω hω
    exact sub_eq_zero.1 hω
  refine ⟨fun i => conv (hu.1 i).2 (hv.1 i).2 (le_antisymm ?_ zero_le),
    fun i => conv (hu.2.1 i).2 (hv.2.1 i).2 (le_antisymm ?_ zero_le),
    fun i => conv (hu.2.2 i).2 (hv.2.2 i).2 ?_⟩
  · exact h ▸ meanSq_X_le_tripleErrorSq T u v i
  · exact h ▸ meanSq_Y_le_tripleErrorSq T u v i
  · have := h ▸ meanSq_Z_le_tripleErrorSq T u v i
    exact (mul_eq_zero.1 (le_antisymm this zero_le)).resolve_right hτ

/-- **The continuation step** (the proof of Proposition 2.4). For an adapted generator
satisfying (H.1)(2) and (H.1)(3), if (2.3) at `λ₀` is uniquely solvable for all sources and
stable under a change of the sources with constant `C`, then (2.3) at `λ₀ + c` is uniquely
solvable for all sources whenever `C c² contConstant ≤ 1/4`. -/
theorem uniquelySolvable_add [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
    (hT : 0 < T) (hN : 1 ≤ N) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ L : ℝ} (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    {W : Fin (N + 1) → Ω → Vec d} {lam₀ C c : ℝ} (hC : 0 ≤ C)
    (hc : C * (c ^ 2 * contConstant T G β₁ β₂ L) ≤ 1 / 4)
    (hstab : SourceStable P 𝓕 T N G β₁ β₂ lam₀ ξ₀ gen W C)
    (hwp : UniquelySolvable P 𝓕 T N G β₁ β₂ lam₀ ξ₀ gen W) :
    UniquelySolvable P 𝓕 T N G β₁ β₂ (lam₀ + c) ξ₀ gen W := by
  classical
  intro s hs
  set cs : Tuple Ω n m d N → Sources Ω n m d N := contSources P T N G β₁ β₂ c gen s with hcs
  have hadm : ∀ u : Tuple Ω n m d N, u.IsAdaptedL2 P 𝓕 T N → (cs u).Admissible P 𝓕 T N :=
    fun u hu => contSources_admissible hT hN had hlip hci hs hu
  have hquarter : ENNReal.ofReal (1 / 4) = 4⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  -- the contraction estimate
  have key : ∀ a b u w : Tuple Ω n m d N, a.IsAdaptedL2 P 𝓕 T N → b.IsAdaptedL2 P 𝓕 T N →
      InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen (cs a) W u →
      InSN P 𝓕 T N W w → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen (cs b) W w →
      tripleErrorSq P T N u w ≤ 4⁻¹ * tripleErrorSq P T N a b := by
    intro a b u w ha hb hu hsu hw hsw
    calc tripleErrorSq P T N u w ≤ errorSq P T N u w := tripleErrorSq_le_errorSq T u w
      _ ≤ ENNReal.ofReal C * sourceGap P T N (cs a) (cs b) :=
          hstab u _ hu (hadm a ha) hsu w _ hw (hadm b hb) hsw
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (c ^ 2 * contConstant T G β₁ β₂ L)
            * tripleErrorSq P T N a b) := by
          gcongr
          exact sourceGap_contSources_le hT hN hlip s ha hb
      _ = ENNReal.ofReal (C * (c ^ 2 * contConstant T G β₁ β₂ L)) * tripleErrorSq P T N a b := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
      _ ≤ ENNReal.ofReal (1 / 4) * tripleErrorSq P T N a b := by gcongr
      _ = 4⁻¹ * tripleErrorSq P T N a b := by rw [hquarter]
  -- solutions at `λ₀ + c` are solutions at `λ₀` with the sources perturbed at themselves
  have hself : ∀ u : Tuple Ω n m d N, SolvesLambda P T N G β₁ β₂ (lam₀ + c) ξ₀ gen s W u →
      SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen (cs u) W u := fun u h =>
    (solvesLambda_contSources_iff (fun _ => ae_eq_refl _) (fun _ => ae_eq_refl _)
      (fun _ => ae_eq_refl _)).2 h
  refine ⟨?_, fun u v hu hsu hv hsv => ?_⟩
  swap
  · -- uniqueness
    have hle := key u v u v hu.isAdaptedL2 hv.isAdaptedL2 hu (hself u hsu) hv (hself v hsv)
    have hD0 := eq_zero_of_le_inv_four_mul hle
      (tripleErrorSq_lt_top hu.isAdaptedL2 hv.isAdaptedL2).ne
    obtain ⟨hX, hY, hZ⟩ := ae_eq_of_tripleErrorSq_eq_zero hT hN hu.isAdaptedL2 hv.isAdaptedL2 hD0
    have hsv' : SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen (cs u) W v :=
      (solvesLambda_contSources_iff hX hY hZ).2 hsv
    exact (hwp (cs u) (hadm u hu.isAdaptedL2)).2 u v hu (hself u hsu) hv hsv'
  -- existence: the continuation map and its iterates
  set sol : Sources Ω n m d N → Tuple Ω n m d N := fun s' =>
    if h : s'.Admissible P 𝓕 T N then Classical.choose (hwp s' h).1 else 0 with hsol
  have sol_spec : ∀ s' : Sources Ω n m d N, s'.Admissible P 𝓕 T N →
      InSN P 𝓕 T N W (sol s') ∧ SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s' W (sol s') := by
    intro s' h
    simp only [hsol, dif_pos h]
    exact Classical.choose_spec (hwp s' h).1
  set I : Tuple Ω n m d N → Tuple Ω n m d N := fun u => sol (cs u) with hI
  have I_spec : ∀ u : Tuple Ω n m d N, u.IsAdaptedL2 P 𝓕 T N →
      InSN P 𝓕 T N W (I u) ∧ SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen (cs u) W (I u) :=
    fun u hu => sol_spec _ (hadm u hu)
  set it : ℕ → Tuple Ω n m d N := fun k => I^[k] 0 with hit
  have it_succ : ∀ k, it (k + 1) = I (it k) := fun k => Function.iterate_succ_apply' I k 0
  have it_ad : ∀ k, (it k).IsAdaptedL2 P 𝓕 T N := by
    intro k
    induction k with
    | zero => exact (zero_inSN P 𝓕 T N W).isAdaptedL2
    | succ k ih => rw [it_succ]; exact (I_spec _ ih).1.isAdaptedL2
  set D₀ := tripleErrorSq P T N (it 1) (it 0) with hD₀
  have hD₀_ne : D₀ ≠ ∞ := (tripleErrorSq_lt_top (it_ad 1) (it_ad 0)).ne
  have hgeo : ∀ k, tripleErrorSq P T N (it (k + 1)) (it k) ≤ D₀ / 4 ^ k := by
    intro k
    induction k with
    | zero => simp [hD₀]
    | succ k ih =>
        rw [it_succ (k + 1)]
        nth_rewrite 2 [it_succ k]
        refine (key _ _ _ _ (it_ad (k + 1)) (it_ad k) (I_spec _ (it_ad (k + 1))).1
          (I_spec _ (it_ad (k + 1))).2 (I_spec _ (it_ad k)).1 (I_spec _ (it_ad k)).2).trans ?_
        calc 4⁻¹ * tripleErrorSq P T N (it (k + 1)) (it k) ≤ 4⁻¹ * (D₀ / 4 ^ k) := by gcongr
          _ = D₀ / 4 ^ (k + 1) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ, ENNReal.mul_inv (by simp) (by simp)]
              ring
  -- the limits of the components
  set τ' := ENNReal.ofReal (stepSize T N) with hτ'
  have hτ0 : τ' ≠ 0 := by simpa [hτ'] using LinearScheme.stepSize_pos hT hN
  have hXlim : ∀ i : Fin (N + 1), ∃ g : Ω → Vec n, MemL2At P (𝓕 (gridTime T N i)) g ∧
      Tendsto (fun k => meanSq P (fun ω => (it k).X i ω - g ω)) atTop (𝓝 0) := fun i =>
    exists_memL2At_tendsto (𝓕.le _) (fun k => (it_ad k).1 i) hD₀_ne
      (fun k => (meanSq_X_le_tripleErrorSq T _ _ i).trans (hgeo k))
  have hYlim : ∀ i : Fin (N + 1), ∃ g : Ω → Vec m, MemL2At P (𝓕 (gridTime T N i)) g ∧
      Tendsto (fun k => meanSq P (fun ω => (it k).Y i ω - g ω)) atTop (𝓝 0) := fun i =>
    exists_memL2At_tendsto (𝓕.le _) (fun k => (it_ad k).2.1 i) hD₀_ne
      (fun k => (meanSq_Y_le_tripleErrorSq T _ _ i).trans (hgeo k))
  have hZlim : ∀ i : Fin N, ∃ g : Ω → Mat m d, MemL2At P (𝓕 (gridTime T N i)) g ∧
      Tendsto (fun k => meanSq P (fun ω => (it k).Z i ω - g ω)) atTop (𝓝 0) := by
    intro i
    refine exists_memL2At_tendsto (𝓕.le _) (fun k => (it_ad k).2.2 i)
      (ENNReal.div_ne_top hD₀_ne hτ0) (fun k => ?_)
    have h1 := (meanSq_Z_le_tripleErrorSq T (it (k + 1)) (it k) i).trans (hgeo k)
    have h2 : meanSq P (fun ω => (it (k + 1)).Z i ω - (it k).Z i ω) ≤ D₀ / 4 ^ k / τ' :=
      (ENNReal.le_div_iff_mul_le (Or.inl hτ0) (Or.inl ENNReal.ofReal_ne_top)).2 h1
    refine h2.trans_eq ?_
    simp only [div_eq_mul_inv]
    ring
  choose gx hgx using hXlim
  choose gy hgy using hYlim
  choose gz hgz using hZlim
  set us : Tuple Ω n m d N := ⟨gx, gy, gz, fun _ _ => 0⟩ with hus_def
  have hus : us.IsAdaptedL2 P 𝓕 T N := ⟨fun i => (hgx i).1, fun i => (hgy i).1, fun i => (hgz i).1⟩
  have hconv : Tendsto (fun k => tripleErrorSq P T N (it k) us) atTop (𝓝 0) := by
    have hB : Tendsto (fun k => (∑ i : Fin (N + 1), (meanSq P (fun ω => (it k).X i ω - gx i ω)
        + meanSq P (fun ω => (it k).Y i ω - gy i ω)))
        + ∑ i : Fin N, meanSq P (fun ω => (it k).Z i ω - gz i ω) * τ') atTop (𝓝 0) := by
      have := (tendsto_finsetSum (Finset.univ : Finset (Fin (N + 1)))
        fun i _ => (hgx i).2.add (hgy i).2).add (tendsto_finsetSum (Finset.univ : Finset (Fin N))
        fun i _ => ENNReal.Tendsto.mul_const (hgz i).2 (Or.inr (ENNReal.ofReal_ne_top : τ' ≠ ∞)))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le)
      (fun k => tripleErrorSq_le_sum T (it k) us)
  -- the image of the limit
  obtain ⟨hvS, hvsol⟩ := I_spec us hus
  have hle : ∀ k, tripleErrorSq P T N (I us) us
      ≤ 2 * (4⁻¹ * tripleErrorSq P T N (it k) us) + 2 * tripleErrorSq P T N (it (k + 1)) us := by
    intro k
    have hk := it_ad (k + 1)
    have hv := hvS.isAdaptedL2
    refine (tripleErrorSq_triangle T (v := it (k + 1))
      (fun i => ((hv.1 i).2.sub (hk.1 i).2).1) (fun i => ((hv.2.1 i).2.sub (hk.2.1 i).2).1)
      (fun i => ((hv.2.2 i).2.sub (hk.2.2 i).2).1)).trans ?_
    gcongr
    rw [it_succ, tripleErrorSq_comm T (it k) us]
    exact key us (it k) _ _ hus (it_ad k) hvS hvsol (I_spec _ (it_ad k)).1
      (I_spec _ (it_ad k)).2
  have hR : Tendsto (fun k => 2 * (4⁻¹ * tripleErrorSq P T N (it k) us)
      + 2 * tripleErrorSq P T N (it (k + 1)) us) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hconv
      (Or.inr (by simp : (4⁻¹ : ℝ≥0∞) ≠ ∞))) (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
    have h2 := ENNReal.Tendsto.const_mul (hconv.comp (tendsto_add_atTop_nat 1))
      (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
    simpa [Function.comp_def] using h1.add h2
  have hD0 : tripleErrorSq P T N (I us) us = 0 :=
    le_antisymm (ge_of_tendsto' hR hle) zero_le
  obtain ⟨hX, hY, hZ⟩ := ae_eq_of_tripleErrorSq_eq_zero hT hN hvS.isAdaptedL2 hus hD0
  exact ⟨I us, hvS, (solvesLambda_contSources_iff (fun i => (hX i).symm) (fun i => (hY i).symm)
    (fun i => (hZ i).symm)).1 hvsol⟩

end Step

section Constants

/-- The continuation length `c₀ = 1 / (2 √(C K + 1))` for a stability constant `C` and the
constant `K = contConstant`. -/
def contLength (C K : ℝ) : ℝ := 1 / (2 * √(C * K + 1))

lemma contLength_mem_Ioo {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    contLength C K ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : 1 ≤ √(C * K + 1) := Real.one_le_sqrt.2 (by nlinarith [mul_nonneg hC hK])
  unfold contLength
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

lemma mul_sq_contLength_le {C K c : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hcc : c ≤ contLength C K) : C * (c ^ 2 * K) ≤ 1 / 4 := by
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  have hs : √(C * K + 1) ^ 2 = C * K + 1 := Real.sq_sqrt (by linarith)
  have hspos : 0 < √(C * K + 1) := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 ≤ 1 / (4 * (C * K + 1)) := by
    have := pow_le_pow_left₀ hc hcc 2
    unfold contLength at this
    rw [div_pow, mul_pow, hs] at this
    norm_num at this ⊢
    linarith
  calc C * (c ^ 2 * K) = c ^ 2 * (C * K) := by ring
    _ ≤ 1 / (4 * (C * K + 1)) * (C * K) := by gcongr
    _ ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

end Constants

/-- The stability estimate of Proposition 2.1 for one generator and one initial value, in the
form the proof of Proposition 2.4 uses it: a constant `C > 0` chosen from `n, m, T, G, α, β₁,
β₂, L` serves, for every adapted generator satisfying (H.1) with these constants, every large
`N`, every driving martingale, every `λ ∈ [0, 1]` and every initial value, as the constant of
`SourceStable`. -/
def UniformSourceStability : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
  ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
  ∃ C : ℝ, 0 < C ∧
  ∀ d : ℕ, 0 < d →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (gen : Generator Ω n m d),
    gen.IsMeasurable (m0 := m0) T → MonotonicityH1 P T gen G α β₁ β₂ →
    LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen → gen.IsAdapted 𝓕 T →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ ξ₀ : Ω → Vec n, MemL2At P (𝓕 0) ξ₀ →
    SourceStable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W C

end MVFBSDE
