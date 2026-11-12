/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.Coin
import MVFBSDE.Examples.LinearGenerator
import MVFBSDE.Scheme
import MVFBSDE.SpectralNorm

/-!
# Solutions of the linear scheme

Explicit 4-tuples for the linear generator (`linearGenerator`, `b = -y`, `σ = -z`, `f = x`,
`g = x`, with `G = I`, `β₁ = β₂ = 1`), for witnesses; no statement of the paper is proved here.
For this generator the family (2.3) does not depend on `λ`, since `(1 - λ) β₁ (-G^* y) = -y`,
`(1 - λ) β₁ (-G^* z) = -z`, `(1 - λ) β₂ G x = x` and `(1 - λ) G x = x` are its own coefficients.

* `linSol k T N ξ₀` is `X_i = Y_i = (1 - τ_N)^i ξ₀`, `Z = 0`, `M = 0`: on every filtered
  probability space and for every `ξ₀ ∈ L²(𝓕_0)` it lies in `𝒮_N`, solves (2.1)
  (`linSol_solvesScheme`) and solves (2.3) with zero sources at every `λ`
  (`linSol_solvesLambda`).
* `coinInit ω = coinSign (-1) ω`, in `ℝ¹`, is an initial value in `L²(𝓕_0)` of the coin space
  that is not almost surely zero.
* `walkTuple T N` is `(W, W, I_1, 0)` for the coin walk `W`, and `walkSources T N` the sources
  `φ_i = W_i`, `ψ_i = 2 I_1`, `γ_i = -W_i`, `η = 0`, with which it solves (2.3) at every `λ`
  with initial value `W_0` (`walkTuple_solvesLambda`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

namespace Sources

@[simp] lemma zero_φ (i : Fin N) (ω : Ω) : (0 : Sources Ω n m d N).φ i ω = 0 := rfl

@[simp] lemma zero_ψ (i : Fin N) (ω : Ω) : (0 : Sources Ω n m d N).ψ i ω = 0 := rfl

@[simp] lemma zero_γ (i : Fin N) (ω : Ω) : (0 : Sources Ω n m d N).γ i ω = 0 := rfl

@[simp] lemma zero_η (ω : Ω) : (0 : Sources Ω n m d N).η ω = 0 := rfl

/-- The zero sources are admissible. -/
lemma zero_admissible (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) :
    (0 : Sources Ω n m d N).Admissible P 𝓕 T N :=
  ⟨fun _ => memL2At_zero, fun _ => memL2At_zero, fun _ => memL2At_zero, memL2At_zero⟩

end Sources

lemma gridTime_nonneg {T : ℝ} (hT : 0 ≤ T) (N k : ℕ) : 0 ≤ gridTime T N k :=
  mul_nonneg (Nat.cast_nonneg k) (div_nonneg hT (Nat.cast_nonneg N))

@[simp] lemma gridTime_zero (T : ℝ) (N : ℕ) : gridTime T N 0 = 0 := by simp [gridTime]

/-- The 4-tuple `X_i = Y_i = (1 - τ_N)^i ξ₀`, `Z = 0`, `M = 0` on `π_N`. -/
def linSol (k : ℕ) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec k) : Tuple Ω k k k N where
  X i ω := (1 - stepSize T N) ^ (i : ℕ) • ξ₀ ω
  Y i ω := (1 - stepSize T N) ^ (i : ℕ) • ξ₀ ω
  Z _ _ := 0
  M _ _ := 0

variable {k : ℕ}

lemma linSol_inSN (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) (W : Fin (N + 1) → Ω → Vec k) {ξ₀ : Ω → Vec k}
    (hξ₀ : MemL2At P (𝓕 0) ξ₀) : InSN P 𝓕 T N W (linSol k T N ξ₀) := by
  have h0 := zero_inSN (n := k) (m := k) (d := k) P 𝓕 T N W
  have hX : GridAdaptedL2 P 𝓕 T N (linSol k T N ξ₀).X := fun i => by
    change MemL2At P _ ((1 - stepSize T N) ^ (i : ℕ) • ξ₀)
    exact ⟨(hξ₀.1.mono (𝓕.mono (gridTime_nonneg hT N i))).const_smul _, hξ₀.2.const_smul _⟩
  exact ⟨hX, hX, h0.Z, h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩

/-- `linSol` solves (2.1) for the linear generator with initial value `ξ₀`. -/
lemma linSol_solvesScheme (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec k)
    (W : Fin (N + 1) → Ω → Vec k) :
    SolvesScheme P T N ξ₀ (linearGenerator Ω k) W (linSol k T N ξ₀) where
  forward i := ae_of_all _ fun ω => by
    ext j
    simp [linSol, Tuple.Θ, linearGenerator, pow_succ]
    ring
  backward i := ae_of_all _ fun ω => by
    ext j
    simp [linSol, Tuple.Θ, linearGenerator, pow_succ]
    ring
  initial := ae_of_all _ fun ω => by simp [linSol]
  terminal := ae_of_all _ fun ω => by simp [linSol, linearGenerator]

/-- `linSol` solves (2.3) for the linear generator with `G = I`, `β₁ = β₂ = 1`, zero sources and
initial value `ξ₀`, at every `λ`. -/
lemma linSol_solvesLambda (P : Measure Ω) (T : ℝ) (N : ℕ) (lam : ℝ) (ξ₀ : Ω → Vec k)
    (W : Fin (N + 1) → Ω → Vec k) :
    SolvesLambda P T N 1 1 1 lam ξ₀ (linearGenerator Ω k) 0 W (linSol k T N ξ₀) where
  forward i := ae_of_all _ fun ω => by
    ext j
    simp [linSol, Tuple.Θ, linearGenerator, pow_succ, Mat.leftMul_one]
    ring
  backward i := ae_of_all _ fun ω => by
    ext j
    simp [linSol, Tuple.Θ, linearGenerator, pow_succ]
    ring
  initial := ae_of_all _ fun ω => by simp [linSol]
  terminal := ae_of_all _ fun ω => by
    ext j
    simp [linSol, linearGenerator]
    ring

/-- An initial value on the coin space: the sign of the coin of index `-1`, in `ℝ¹`. -/
def coinInit : CoinSpace → Vec 1 := fun ω => EuclideanSpace.single 0 (coinSign (-1) ω)

lemma memL2At_coinInit : MemL2At coinMeasure (coinFiltration 0) coinInit := by
  have hs : Measurable[coinFiltration 0] (coinSign (-1)) :=
    (measurable_coinSign (-1)).mono (coinSigma_le_coinFiltration (by norm_num)) le_rfl
  have he : coinInit = fun ω => coinSign (-1) ω • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    funext fun ω => single_zero_eq_smul _
  have hm : StronglyMeasurable[coinFiltration 0] coinInit := by
    rw [he]; exact (hs.smul_const _).stronglyMeasurable
  refine ⟨hm, MemLp.of_bound (hm.mono (coinFiltration.le _)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)⟩
  simp [coinInit, abs_coinSign]

/-- The initial value `coinInit` is not almost surely zero. -/
lemma not_coinInit_ae_zero : ¬ coinInit =ᵐ[coinMeasure] 0 := by
  intro h
  have hset : {ω | coinInit ω ≠ (0 : CoinSpace → Vec 1) ω} = Set.univ := by
    ext ω
    simp only [coinInit, Pi.zero_apply, ne_eq, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro h0
    have := congrArg (fun v : Vec 1 => v 0) h0
    simp only [PiLp.single_apply, if_true, PiLp.zero_apply] at this
    unfold coinSign at this
    split_ifs at this <;> norm_num at this
  have := ae_iff.1 h
  rw [hset, measure_univ] at this
  exact one_ne_zero this

/-- The 4-tuple `(W, W, I_1, 0)` of the coin walk `W` on `π_N`. -/
def walkTuple (T : ℝ) (N : ℕ) : Tuple CoinSpace 1 1 1 N :=
  Tuple.ofTriple (coinWalk T N) (coinWalk T N) fun _ _ => Mat.identity 1

/-- The sources `φ_i = W_i`, `ψ_i = 2 I_1`, `γ_i = -W_i`, `η = 0` of the coin walk `W`. -/
def walkSources (T : ℝ) (N : ℕ) : Sources CoinSpace 1 1 1 N :=
  ⟨fun i => coinWalk T N i.castSucc, fun _ _ => (2 : ℝ) • Mat.identity 1,
    fun i ω => -coinWalk T N i.castSucc ω, fun _ => 0⟩

lemma memL2At_coinWalk_zero {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    MemL2At coinMeasure (coinFiltration 0) (coinWalk T N 0) := by
  have h := (isDrivingMartingale_coinWalk hT hN).adaptedL2 0
  simpa using h

lemma memL2At_const {E : Type*} [NormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (c : E) : MemL2At P m fun _ : Ω => c :=
  ⟨stronglyMeasurable_const, memLp_const c⟩

lemma walkTuple_inSN {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    InSN coinMeasure coinFiltration T N (coinWalk T N) (walkTuple T N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) coinMeasure coinFiltration T N (coinWalk T N)
  have hW := (isDrivingMartingale_coinWalk hT hN).adaptedL2
  exact ⟨hW, hW, fun _ => memL2At_const _, h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩

lemma walkTuple_inSN0 {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    InSN0 coinMeasure coinFiltration T N (coinWalk T N) (walkTuple T N) :=
  ⟨walkTuple_inSN hT hN, fun _ => ae_of_all _ fun _ => rfl⟩

lemma walkSources_admissible {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    (walkSources T N).Admissible coinMeasure coinFiltration T N := by
  have hW := (isDrivingMartingale_coinWalk hT hN).adaptedL2
  refine ⟨fun i => hW i.castSucc, fun _ => memL2At_const _, fun i => ?_, memL2At_zero⟩
  exact ⟨(hW i.castSucc).1.neg, (hW i.castSucc).2.neg⟩

/-- `walkTuple` solves (2.3) for the linear generator with `G = I`, `β₁ = β₂ = 1`, the sources
`walkSources` and initial value `W_0`, at every `λ`. -/
lemma walkTuple_solvesLambda (T : ℝ) (N : ℕ) (lam : ℝ) :
    SolvesLambda coinMeasure T N 1 1 1 lam (coinWalk T N 0) (linearGenerator CoinSpace 1)
      (walkSources T N) (coinWalk T N) (walkTuple T N) where
  forward i := ae_of_all _ fun ω => by
    ext j
    fin_cases j
    simp [walkTuple, walkSources, Tuple.ofTriple, Tuple.Θ, linearGenerator, Mat.leftMul_one,
      Mat.identity]
    ring
  backward i := ae_of_all _ fun ω => by
    ext j
    fin_cases j
    simp [walkTuple, walkSources, Tuple.ofTriple, Tuple.Θ, linearGenerator, Mat.identity]
    ring
  initial := ae_of_all _ fun ω => rfl
  terminal := ae_of_all _ fun ω => by
    ext j
    simp [walkTuple, walkSources, Tuple.ofTriple, linearGenerator]
    ring

/-- The spectral norm of the identity matrix of size `k ≥ 1` is `1`. -/
lemma specNorm_one_eq (hk : 0 < k) : specNorm (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ))
      = ContinuousLinearMap.id ℝ (Vec k) := by
    ext v
    exact congrArg (fun w : Vec k => w _) (toEuclideanLin_one_apply v)
  rw [specNorm, h, ContinuousLinearMap.norm_id]

/-- On the coin space with `T = 1`, `linSol` with initial value `coinInit` lies in `𝒮_N` and
solves (2.3) for the linear generator with zero sources, at every `λ`. -/
lemma coin_linSol_lambda (N : ℕ) (lam : ℝ) :
    InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (linSol 1 1 N coinInit) ∧
      SolvesLambda coinMeasure 1 N 1 1 1 lam coinInit (linearGenerator CoinSpace 1) 0
        (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  ⟨linSol_inSN _ _ zero_le_one _ _ memL2At_coinInit, linSol_solvesLambda _ _ _ _ _ _⟩

/-- On the coin space with `T = 1`, `linSol` with initial value `coinInit` is a solution of
(2.1) for the linear generator. -/
lemma coin_linSol_isSolution (N : ℕ) :
    IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
      (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  ⟨linSol_inSN _ _ zero_le_one _ _ memL2At_coinInit, linSol_solvesScheme _ _ _ _ _⟩

/-- On the coin space with `T = 1`, `walkTuple` lies in `𝒮_N` and solves (2.3) for the linear
generator with the sources `walkSources` and initial value `W_0`, at every `λ`. -/
lemma coin_walkTuple_lambda {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
      SolvesLambda coinMeasure 1 N 1 1 1 lam (coinWalk 1 N 0) (linearGenerator CoinSpace 1)
        (walkSources 1 N) (coinWalk 1 N) (walkTuple 1 N) :=
  ⟨walkTuple_inSN one_pos hN, walkTuple_solvesLambda _ _ _⟩

/-- The linear generator satisfies (H.1) on the coin space with `T = 1` and the initial value
`coinInit`, with `G = I_1` and `α = β₁ = β₂ = L = 1`. -/
lemma coin_assumptionH1 :
    AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1) 1 1 1 1 1 :=
  linearGenerator_assumptionH1 _ _ _ memL2At_coinInit

end MVFBSDE
