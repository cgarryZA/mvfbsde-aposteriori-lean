/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.Basic
import MVFBSDEContinuous.Equation
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Cucker–Smale MV-FBSDE (5.8) of Section 5.2

The MV-FBSDE (5.8) of the paper (arXiv v3, lines 3832–3876) for `n`-dimensional positions `X`,
velocities `V` and adjoint processes `Y¹, Y², Z¹, Z²`, with the interaction kernel (5.9)
`κ(x, v, x', v') = (v' - v)/(1 + |x - x'|²)^β`, and the objects of Section 5.2 built on it.

In the form (1.1) the forward state is `(x, v) ∈ ℝ^{n+n}`, the backward state is
`(y¹, y²) ∈ ℝ^{n+n}`, `z ∈ ℝ^{(n+n)×n}` and `W` is `n`-dimensional.

* `fstHalf`, `sndHalf`, `pairVec` split and join vectors of `ℝ^{n+n}`.
* `csKernel β` is the kernel (5.9).
* `csGenerator n β γ σ` is the generator of (5.8); `csInit x₀ v₀` the initial value.
  The products `𝔼[∂_x κ(x, v, X_t, V_t)] Y²_t` and `𝔼[∂_{x'} κ(X_t, V_t, x, v) Y²_t]` (and those
  in `v`) are read as gradients of `⟨κ, y²⟩` in the differentiated argument.
* `csReduced n γ σ` is the `n`-dimensional linear MV-FBSDE for `(V, Y², Z²)` that (5.8) reduces
  to when `β = 0` (lines 4006–4013), and `IsCsRiccati γ T a` is the Riccati problem of (5.11).
* `csSigma n` and `IsUniformUnitCube` are the parameter choices of lines 3899–3903.
* `csGenerator_not_monotone`: (H.1)(1) fails for `csGenerator n β γ σ` with every choice of
  constants, on every probability space.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {n : ℕ}

/-- The first half `(u_1, …, u_n)` of a vector of `ℝ^{n+n}` (the position, or `y¹`). -/
def fstHalf (u : Vec (n + n)) : Vec n := WithLp.toLp 2 fun i => u (Fin.castAdd n i)

/-- The second half `(u_{n+1}, …, u_{2n})` of a vector of `ℝ^{n+n}` (the velocity, or `y²`). -/
def sndHalf (u : Vec (n + n)) : Vec n := WithLp.toLp 2 fun i => u (Fin.natAdd n i)

/-- The vector `(a, b) ∈ ℝ^{n+n}` of two vectors of `ℝ^n`. -/
def pairVec (a b : Vec n) : Vec (n + n) := WithLp.toLp 2 (Fin.append (fun i => a i) fun i => b i)

@[simp] lemma fstHalf_pairVec (a b : Vec n) : fstHalf (pairVec a b) = a := by
  ext i; simp [fstHalf, pairVec]

@[simp] lemma sndHalf_pairVec (a b : Vec n) : sndHalf (pairVec a b) = b := by
  ext i; simp [sndHalf, pairVec, -Fin.natAdd_eq_addNat]

lemma pairVec_fstHalf_sndHalf (u : Vec (n + n)) : pairVec (fstHalf u) (sndHalf u) = u := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    simp [pairVec, fstHalf, sndHalf, -Fin.natAdd_eq_addNat]

@[simp] lemma pairVec_zero : pairVec (0 : Vec n) 0 = 0 := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [pairVec, -Fin.natAdd_eq_addNat]

@[simp] lemma fstHalf_zero : fstHalf (0 : Vec (n + n)) = 0 := by ext i; simp [fstHalf]

@[simp] lemma sndHalf_zero : sndHalf (0 : Vec (n + n)) = 0 := by ext i; simp [sndHalf]

lemma sndHalf_sub (u v : Vec (n + n)) : sndHalf (u - v) = sndHalf u - sndHalf v := by
  ext i; simp [sndHalf]

lemma pairVec_sub (a b c e : Vec n) : pairVec a b - pairVec c e = pairVec (a - c) (b - e) := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [pairVec, -Fin.natAdd_eq_addNat]

lemma norm_sq_pairVec (a b : Vec n) : ‖pairVec a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, pairVec, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

lemma enorm_sq_pairVec (a b : Vec n) : ‖pairVec a b‖ₑ ^ 2 = ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 := by
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_pairVec,
    ENNReal.ofReal_add (by positivity) (by positivity)]

lemma continuous_sndHalf : Continuous (sndHalf : Vec (n + n) → Vec n) := by
  unfold sndHalf
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

lemma continuous_fstHalf : Continuous (fstHalf : Vec (n + n) → Vec n) := by
  unfold fstHalf
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

/-- The interaction kernel (5.9): `κ(x, v, x', v') = (v' - v)/(1 + |x - x'|²)^β`. -/
def csKernel (β : ℝ) (x v x' v' : Vec n) : Vec n := ((1 + ‖x - x'‖ ^ 2) ^ (-β)) • (v' - v)

/-- The diffusion coefficient `(0, σ) ∈ ℝ^{(n+n)×n}` of (5.8): no noise on the positions and
`σ ∈ ℝ^{n×n}` on the velocities. -/
def csDiffusion (σ : Matrix (Fin n) (Fin n) ℝ) : Mat (n + n) n :=
  Mat.ofMatrix (Matrix.of fun i j => Fin.addCases (motive := fun _ => ℝ) (fun _ => 0)
    (fun k => σ k j) i)

/-- The generator of (5.8) with the kernel exponent `β`, the parameter `γ > 0` and
`σ ∈ ℝ^{n×n}`, for the state `((x, v), (y¹, y²), z)`:
`b = (v, ∫ κ(x, v, x', v') dμ - y²/(2γ))`, `σ = (0, σ)`,
`f = (∫ ∇_x⟨κ(x, v, x', v'), y²⟩ dμ + ∫ ∇_x⟨κ(x', v', x, v), y²'⟩ dμ,
y¹ + ∫ ∇_v⟨κ(x, v, x', v'), y²⟩ dμ + ∫ ∇_v⟨κ(x', v', x, v), y²'⟩ dμ + 2(v - ∫ v' dμ))`,
the integrals over `((x', v'), (y¹', y²'), z') ∼ μ`, and `g((x, v), ν) = (0, 2(v - ∫ v' dν))`.
In (5.8) the drift of `Y` is `-f`. -/
def csGenerator (Ω : Type*) (n : ℕ) (β γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) :
    Generator Ω (n + n) (n + n) n where
  b _ _ θ μ := pairVec (sndHalf θ.x)
    ((∫ θ', csKernel β (fstHalf θ.x) (sndHalf θ.x) (fstHalf θ'.x) (sndHalf θ'.x) ∂μ)
      - (1 / (2 * γ)) • sndHalf θ.y)
  σ _ _ _ _ := csDiffusion σ
  f _ _ θ μ := pairVec
    ((∫ θ', gradient (fun x => ⟪csKernel β x (sndHalf θ.x) (fstHalf θ'.x) (sndHalf θ'.x),
        sndHalf θ.y⟫_ℝ) (fstHalf θ.x) ∂μ)
      + ∫ θ', gradient (fun x => ⟪csKernel β (fstHalf θ'.x) (sndHalf θ'.x) x (sndHalf θ.x),
        sndHalf θ'.y⟫_ℝ) (fstHalf θ.x) ∂μ)
    (fstHalf θ.y
      + (∫ θ', gradient (fun v => ⟪csKernel β (fstHalf θ.x) v (fstHalf θ'.x) (sndHalf θ'.x),
          sndHalf θ.y⟫_ℝ) (sndHalf θ.x) ∂μ)
      + (∫ θ', gradient (fun v => ⟪csKernel β (fstHalf θ'.x) (sndHalf θ'.x) (fstHalf θ.x) v,
          sndHalf θ'.y⟫_ℝ) (sndHalf θ.x) ∂μ)
      + (2 : ℝ) • (sndHalf θ.x - ∫ θ', sndHalf θ'.x ∂μ))
  g _ x ν := pairVec 0 ((2 : ℝ) • (sndHalf x - ∫ x', sndHalf x' ∂ν))

/-- The initial value `(X_0, V_0) = (x_0, v_0)` of (5.8). -/
def csInit {Ω : Type*} (x0 v0 : Ω → Vec n) : Ω → Vec (n + n) := fun ω => pairVec (x0 ω) (v0 ω)

/-- The `n`-dimensional linear MV-FBSDE for `(V, Y², Z²)` that (5.8) reduces to for `β = 0` once
`Y¹ = Z¹ = 0` (lines 4006–4013), written out from (5.8) with `κ(x, v, x', v') = v' - v`:
`b(v, y, z, μ) = ∫ v' dμ - v - y/(2γ)`, `σ`, `f(v, y, z, μ) = -y + ∫ y' dμ + 2(v - ∫ v' dμ)`,
`g(v, ν) = 2(v - ∫ v' dν)`. -/
def csReduced (Ω : Type*) (n : ℕ) (γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) :
    Generator Ω n n n where
  b _ _ θ μ := (∫ θ', θ'.x ∂μ) - θ.x - (1 / (2 * γ)) • θ.y
  σ _ _ _ _ := Mat.ofMatrix σ
  f _ _ θ μ := -θ.y + (∫ θ', θ'.y ∂μ) + (2 : ℝ) • (θ.x - ∫ θ', θ'.x ∂μ)
  g _ x ν := (2 : ℝ) • (x - ∫ x', x' ∂ν)

/-- The Riccati problem of (5.11) (lines 4001–4003): `a` is differentiable on `[0, T]` with
`a'_t - 2a_t - a_t²/(2γ) + 2 = 0` there, and `a_T = 2`. -/
def IsCsRiccati (γ T : ℝ) (a : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt a (2 * a t + a t ^ 2 / (2 * γ) - 2) (Set.Icc 0 T) t) ∧
    a T = 2

/-- The diffusion coefficient `σ = 0.1 I_n` of lines 3899–3901. -/
def csSigma (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (1 / 10 : ℝ) • 1

/-- The initial law of lines 3901–3902: `(x_0, v_0)` is uniformly distributed on `[0, 1]^{2n}`,
i.e. its law is Lebesgue measure restricted to the unit cube. -/
def IsUniformUnitCube {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → Vec (n + n)) :
    Prop :=
  law P ξ = volume.restrict {u : Vec (n + n) | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}

/-! ### (H.1) and (H.2) for (5.8) -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The coefficients of (5.8) do not depend on time, so (H.2) holds with the modulus `0`. -/
theorem csGenerator_timeRegularity (P : Measure Ω) (T β γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) :
    TimeRegularity P T (csGenerator Ω n β γ σ) fun _ => 0 :=
  timeRegularity_of_const T _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)

omit [MeasurableSpace Ω] in
/-- At a deterministic state with `y = 0`, taken with its own Dirac law, the driver of (5.8)
vanishes. -/
lemma csGenerator_f_dirac (β γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) (ω : Ω) (t : ℝ)
    (x : Vec (n + n)) (z : Mat (n + n) n) :
    (csGenerator Ω n β γ σ).f ω t (Triple.mk x 0 z) (Measure.dirac (Triple.mk x 0 z)) = 0 := by
  simp [csGenerator, integral_dirac]

/-- (H.1)(1) fails for the generator of (5.8), for every `β`, `γ`, `σ`, `n ≥ 1`, `T ≥ 0` and
every choice of the constants `G, α, β₁, β₂`, on every probability space: deterministic inputs
that differ only in `z` force `β₁ ≤ 0`, and deterministic inputs with `y = z = 0` that differ in
the state force `β₂ ≤ 0`, against `β₁ + β₂ > 0`. -/
theorem csGenerator_not_monotone (hn : 0 < n) (P : Measure Ω) [IsProbabilityMeasure P] {T : ℝ}
    (hT : 0 ≤ T) (β γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (α β₁ β₂ : ℝ) :
    ¬ MonotonicityH1 P T (csGenerator Ω n β γ σ) G α β₁ β₂ := by
  intro h
  have hG : G ≠ 0 := by
    intro h0
    have := h.constants.rank
    rw [h0, Matrix.rank_zero] at this
    omega
  obtain ⟨i, j, hij⟩ : ∃ i j, G i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hG (Matrix.ext hc)
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hc : ∀ {E : Type} [NormedAddCommGroup E] (c : E), MemLp (fun _ : Ω => c) 2 P :=
    fun c => memLp_const c
  -- inputs differing in the state
  set x : Vec (n + n) := EuclideanSpace.single j 1
  have hGx : Matrix.toEuclideanLin G x ≠ 0 := by
    intro h0
    have := congrArg (fun u : Vec (n + n) => u i) h0
    exact hij (by simpa [x, Matrix.toLpLin_apply] using this)
  have hl0 : Mat.leftMul G.transpose (0 : Mat (n + n) n) = 0 := by
    have : Mat.toMatrix (0 : Mat (n + n) n) = 0 := by ext; rfl
    ext q; simp [Mat.leftMul, Mat.ofMatrix, this]
  have hσ : ∀ ω t θ₁ θ₂ μ₁ μ₂, (csGenerator Ω n β γ σ).σ ω t θ₁ μ₁
      - (csGenerator Ω n β γ σ).σ ω t θ₂ μ₂ = 0 := fun _ _ _ _ _ _ => sub_self _
  have h2 := h.coeff 0 h0T (fun _ => x) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _)
  simp only [law_const, csGenerator_f_dirac, hσ, sub_self, map_zero, inner_zero_right,
    inner_zero_left, integral_zero, add_zero, neg_zero, hl0, norm_zero, sub_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
  have hpos2 : 0 < ‖Matrix.toEuclideanLin G x‖ ^ 2 := by positivity
  have hb2 : β₂ ≤ 0 := by nlinarith
  -- inputs differing in `z`
  set k : Fin n := ⟨0, hn⟩
  set z : Mat (n + n) n := Mat.ofMatrix (Matrix.single i k 1)
  have hGz : Mat.leftMul G.transpose z ≠ 0 := by
    intro h0
    have := congrArg (fun u : Mat (n + n) n => u (j, k)) h0
    exact hij (by
      simpa [z, Mat.leftMul, Mat.ofMatrix, Mat.toMatrix, Matrix.mul_apply, Matrix.single_apply]
        using this)
  have h3 := h.coeff 0 h0T (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => z)
    (fun _ => 0) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _)
  simp only [law_const, csGenerator_f_dirac, hσ, sub_self, map_zero, inner_zero_right,
    inner_zero_left, integral_zero, add_zero, neg_zero, norm_zero, sub_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at h3
  have hpos3 : 0 < ‖Mat.leftMul G.transpose z‖ ^ 2 := by positivity
  have hb1 : β₁ ≤ 0 := by nlinarith
  have := h.constants.beta₁_add_beta₂_pos
  linarith

end MVFBSDE
