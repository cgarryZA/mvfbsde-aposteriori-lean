/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.AprioriTheorem
import MVFBSDE.StabilityForward
import MVFBSDEContinuous.LemmaA3.AuxBounds

/-!
# Lemma A.2 for a tuple and a solution of the scheme

For a tuple `û ∈ 𝒮_N`, its auxiliary processes `ū` of Section 3 and a solution `u` of (2.1),
Lemma A.2 (with adapted coefficients, `stabAprioriEstimate_of_adapted`) compares `u` with `ū`,
which solve (2.3) at `λ₀ = 1` with the generator and zero sources, and with the zero generator
and the sources `auxSources`. `apriori_aux` writes its right side in terms of
`δ = û - u`, of `û - ū` and of the data terms of `auxGap`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.LemmaA3

open Reliability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

section Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma enorm_sub_sq_le (a b : E) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h := enorm_add_sq_le a (-b)
  rwa [← sub_eq_add_neg, enorm_neg] at h

/-- `|f v|² ≤ c' |v|²` in `[0, ∞]` from `|f v| ≤ c |v|` and `c² ≤ c'`. -/
lemma enorm_sq_le_of_le {f : E → F} {c c' : ℝ} (hcc : c ^ 2 ≤ c')
    (hf : ∀ v, ‖f v‖ ≤ c * ‖v‖) (v : E) :
    ‖f v‖ₑ ^ 2 ≤ ENNReal.ofReal c' * ‖v‖ₑ ^ 2 := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul ((sq_nonneg c).trans hcc)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖f v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf v) 2
    _ = c ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ c' * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hcc (by positivity)

end Pointwise

/-- The spectral norm of `G`, the operator norm of `x ↦ G x`. -/
def gN (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖

/-- The spectral norm of `G^*`. -/
def gtN (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖

/-- `‖G‖² + ‖G^*‖² + 1`, a bound for the squares of the three maps `x ↦ Gx`, `y ↦ G^*y`,
`z ↦ G^*z`. -/
def gg (G : Matrix (Fin m) (Fin n) ℝ) : ℝ := gN G ^ 2 + gtN G ^ 2 + 1

lemma gN_nonneg (G : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ gN G := norm_nonneg _
lemma gtN_nonneg (G : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ gtN G := norm_nonneg _
lemma one_le_gg (G : Matrix (Fin m) (Fin n) ℝ) : 1 ≤ gg G := by
  unfold gg; nlinarith [sq_nonneg (gN G), sq_nonneg (gtN G)]
lemma gg_pos (G : Matrix (Fin m) (Fin n) ℝ) : 0 < gg G := lt_of_lt_of_le one_pos (one_le_gg G)

lemma enorm_Gx_sq_le (G : Matrix (Fin m) (Fin n) ℝ) (v : Vec n) :
    ‖Matrix.toEuclideanLin G v‖ₑ ^ 2 ≤ ENNReal.ofReal (gg G) * ‖v‖ₑ ^ 2 :=
  enorm_sq_le_of_le (by unfold gg gN gtN; nlinarith [sq_nonneg (gtN G)])
    (fun v => (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)).le_opNorm v) v

lemma enorm_Gty_sq_le (G : Matrix (Fin m) (Fin n) ℝ) (v : Vec m) :
    ‖Matrix.toEuclideanLin G.transpose v‖ₑ ^ 2 ≤ ENNReal.ofReal (gg G) * ‖v‖ₑ ^ 2 :=
  enorm_sq_le_of_le (by unfold gg gN gtN; nlinarith [sq_nonneg (gN G)])
    (fun v => (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)).le_opNorm v) v

lemma enorm_Gtz_sq_le (G : Matrix (Fin m) (Fin n) ℝ) (z : Mat m d) :
    ‖Mat.leftMul G.transpose z‖ₑ ^ 2 ≤ ENNReal.ofReal (gg G) * ‖z‖ₑ ^ 2 :=
  enorm_sq_le_of_le (by unfold gg gN gtN; nlinarith [sq_nonneg (gN G)])
    (fun z => Mat.norm_leftMul_le G.transpose z) z


section Aux

variable (P : Measure Ω) (T : ℝ) (N : ℕ) (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d)

/-- The drift data term of `auxGap`: `b(t_i, Θ̄_i, ℙ_{Θ̄_i}) - b(t_i, Θ̂_i, ℙ_{Θ̂_i})`. -/
def dbA (û : Tuple Ω n m d N) (i : Fin N) (ω : Ω) : Vec n :=
  gen.b ω (gridTime T N i) ((û.auxiliary P T N gen W).Θ i ω)
      (law P ((û.auxiliary P T N gen W).Θ i))
    - gen.b ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))

/-- The diffusion data term of `auxGap`. -/
def dσA (û : Tuple Ω n m d N) (i : Fin N) (ω : Ω) : Mat n d :=
  gen.σ ω (gridTime T N i) ((û.auxiliary P T N gen W).Θ i ω)
      (law P ((û.auxiliary P T N gen W).Θ i))
    - gen.σ ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))

/-- The driver data term of `auxGap`. -/
def dfA (û : Tuple Ω n m d N) (i : Fin N) (ω : Ω) : Vec m :=
  gen.f ω (gridTime T N i) ((û.auxiliary P T N gen W).Θ i ω)
      (law P ((û.auxiliary P T N gen W).Θ i))
    - gen.f ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))

/-- The terminal data term of `auxGap`: `g(X̄_N, ℙ_{X̄_N}) - Ȳ_N`. -/
def dgA (û : Tuple Ω n m d N) (ω : Ω) : Vec m :=
  gen.g ω ((û.auxiliary P T N gen W).X (Fin.last N) ω)
      (law P ((û.auxiliary P T N gen W).X (Fin.last N)))
    - (û.auxiliary P T N gen W).Y (Fin.last N) ω

/-- `𝔼|X̂_i - X̄_i|² + 𝔼|Ŷ_i - Ȳ_i|²`. -/
def esq (û : Tuple Ω n m d N) (i : Fin N) : ℝ≥0∞ :=
  meanSq P (fun ω => û.X i.castSucc ω - (û.auxiliary P T N gen W).X i.castSucc ω)
    + meanSq P (fun ω => û.Y i.castSucc ω - (û.auxiliary P T N gen W).Y i.castSucc ω)

end Aux

/-- `𝔼[|X̂_i - X_i|² + |Ŷ_i - Y_i|² + |Ẑ_i - Z_i|²]` for two tuples. -/
def dsq (P : Measure Ω) (û u : Tuple Ω n m d N) (i : Fin N) : ℝ≥0∞ :=
  ∫⁻ ω, ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2 + ‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
    + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2 ∂P

lemma meanSq_le_of_enorm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {P : Measure Ω} {f : E → F} {c : ℝ} (hf : ∀ v, ‖f v‖ₑ ^ 2 ≤ ENNReal.ofReal c * ‖v‖ₑ ^ 2)
    (U : Ω → E) : meanSq P (fun ω => f (U ω)) ≤ ENNReal.ofReal c * meanSq P U := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω => hf _

lemma aem_sq {E : Type*} [NormedAddCommGroup E] {P : Measure Ω} {U : Ω → E}
    (hU : AEStronglyMeasurable U P) : AEMeasurable (fun ω => ‖U ω‖ₑ ^ 2) P :=
  hU.enorm.pow_const 2

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d} {gen : Generator Ω n m d} {ξ₀ : Ω → Vec n}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}

/-- **Lemma A.2 between a solution of (2.1) and the auxiliary processes of a tuple.** For
`û ∈ 𝒮_N` with `X̂_0 = ξ₀`, a solution `u` of (2.1), `0 < ε ≤ η`, the estimate of Lemma A.2
for `u` and `ū` (with `ε₁ = η τ_N`, `ε₂ = ε`, `ε₃ = η`) has its right side bounded by the
`ε`-term in `δX_N`, multiples of `𝔼|Ŷ_0 - Y_0|²`, of `dsq û u`, of `esq`, and of the data terms
of `auxGap`. -/
theorem apriori_aux (hT : 0 < T) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (hN : 1 ≤ N) (hW : IsDrivingMartingale P 𝓕 T N W)
    {û u : Tuple Ω n m d N} (hû : InSN P 𝓕 T N W û) (hu : IsSolution P 𝓕 T N ξ₀ gen W u)
    (hξ : meanSq P (fun ω => ξ₀ ω - û.X 0 ω) = 0) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hεη : ε ≤ η) :
    ENNReal.ofReal (min 1 α) * meanSq P (fun ω => Matrix.toEuclideanLin G
        (u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω))
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (u.X i.castSucc ω - (û.auxiliary P T N gen W).X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (u.Y i.castSucc ω - (û.auxiliary P T N gen W).Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (u.Z i ω - (û.auxiliary P T N gen W).Z i ω)‖ₑ ^ 2) ∂P)
          * ENNReal.ofReal (stepSize T N)
    ≤ ENNReal.ofReal ε * meanSq P (fun ω => Matrix.toEuclideanLin G
        (u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω))
      + ENNReal.ofReal (η * gg G) * (ENNReal.ofReal (stepSize T N)
          * meanSq P (fun ω => û.Y 0 ω - u.Y 0 ω))
      + ENNReal.ofReal (1 / (4 * ε) + T * (1 + gN G ^ 2)) * meanSq P (dgA P T N gen W û)
      + ∑ i : Fin N, (2 * ENNReal.ofReal (η * gg G) * dsq P û u i
          + 2 * ENNReal.ofReal (η * gg G) * esq P T N gen W û i
          + ENNReal.ofReal (1 / (4 * ε) + T * (1 + gN G ^ 2))
            * (meanSq P (dfA P T N gen W û i) + meanSq P (dbA P T N gen W û i)
              + meanSq P (dσA P T N gen W û i))) * ENNReal.ofReal (stepSize T N)
      + ENNReal.ofReal (aprioriConstant G β₁ β₂ L)
        * ∑ i : Fin N, (2 * dsq P û u i + 2 * esq P T N gen W û i)
          * ENNReal.ofReal (stepSize T N ^ 2) := by
  set v := û.auxiliary P T N gen W with hvdef
  have hτ : 0 < stepSize T N := div_pos hT (by exact_mod_cast hN)
  have hv : InSN P 𝓕 T N W v := auxiliary_inSN hT hN had hH.lipschitz hH.integrable.coeff hW hû
  have hX0 : MemL2At P (𝓕 0) (û.X 0) := by simpa [gridTime] using hû.X 0
  have hA2 := stabAprioriEstimate_of_adapted hT hH had (zeroGen_isAdapted 𝓕 T) hN
    ⟨zero_le_one, le_rfl⟩ (zero_sources_admissible P 𝓕 T N)
    (auxSources_admissible hT hN had hH.lipschitz hH.integrable.coeff hW hû)
    hH.integrable.init hX0 hW hu.1 (solvesLambda_one G β₁ β₂ hu.2) hv
    (auxiliary_solvesLambda G β₁ β₂ û) (mul_pos hη hτ) hε hη
  simp only [StabAprioriEstimate] at hA2
  rw [hξ, mul_zero, add_zero] at hA2
  refine hA2.trans ?_
  -- constants
  have hτT : stepSize T N ≤ T := div_le_self hT.le (by exact_mod_cast hN)
  have hg0 : 0 ≤ gN G := gN_nonneg G
  have hgg := gg_pos G
  set c := ENNReal.ofReal (η * gg G) with hc
  set cD := ENNReal.ofReal (1 / (4 * ε) + T * (1 + gN G ^ 2)) with hcD
  have hcε : ENNReal.ofReal ε * ENNReal.ofReal (gg G) ≤ c := by
    rw [hc, ENNReal.ofReal_mul hη.le]; gcongr
  have hcη : ENNReal.ofReal η * ENNReal.ofReal (gg G) = c := by
    rw [hc, ENNReal.ofReal_mul hη.le]
  have h4ε : 0 ≤ 1 / (4 * ε) := by positivity
  have hηε : 1 / (4 * η) ≤ 1 / (4 * ε) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hTg : 0 ≤ T * gN G ^ 2 := by positivity
  have hc1 : ENNReal.ofReal (1 / (4 * ε) + stepSize T N) ≤ cD :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have hc2 : ENNReal.ofReal (1 / (4 * η) + stepSize T N
      * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2) ≤ cD := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : stepSize T N * gN G ^ 2 ≤ T * gN G ^ 2 := by gcongr
    change 1 / (4 * η) + stepSize T N * gN G ^ 2 ≤ _
    nlinarith
  have hc3 : ENNReal.ofReal (1 / (4 * η)) ≤ cD := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hc0 : ENNReal.ofReal (1 / (4 * ε)) ≤ cD := ENNReal.ofReal_le_ofReal (by nlinarith)
  -- measurability
  have mX : ∀ (w : Tuple Ω n m d N), InSN P 𝓕 T N W w → ∀ k, AEStronglyMeasurable (w.X k) P :=
    fun w hw k => (hw.X k).2.1
  have mY : ∀ (w : Tuple Ω n m d N), InSN P 𝓕 T N W w → ∀ k, AEStronglyMeasurable (w.Y k) P :=
    fun w hw k => (hw.Y k).2.1
  have mZ : ∀ (w : Tuple Ω n m d N), InSN P 𝓕 T N W w → ∀ k, AEStronglyMeasurable (w.Z k) P :=
    fun w hw k => (hw.Z k).2.1
  have mf : ∀ i, AEStronglyMeasurable (dfA P T N gen W û i) P := fun i =>
    (((Stab.coef_sm hT.le hN gen.f had.f hv i).sub (Stab.coef_sm hT.le hN gen.f had.f hû i)).mono
      (𝓕.le _)).aestronglyMeasurable
  have mb : ∀ i, AEStronglyMeasurable (dbA P T N gen W û i) P := fun i =>
    (((Stab.coef_sm hT.le hN gen.b had.b hv i).sub (Stab.coef_sm hT.le hN gen.b had.b hû i)).mono
      (𝓕.le _)).aestronglyMeasurable
  -- the data terms
  have ef : ∀ (i : Fin N) ω, (1 : ℝ) • (gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - (zeroGen : Generator Ω n m d).f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i)))
      + ((0 : Sources Ω n m d N).γ i ω - (auxSources P T N gen W û).γ i ω)
      = dfA P T N gen W û i ω := fun i ω => by
    simp [dfA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  have eb : ∀ (i : Fin N) ω, (1 : ℝ) • (gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - (zeroGen : Generator Ω n m d).b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i)))
      + ((0 : Sources Ω n m d N).φ i ω - (auxSources P T N gen W û).φ i ω)
      = dbA P T N gen W û i ω := fun i ω => by
    simp [dbA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  have eσ : ∀ (i : Fin N) ω, (1 : ℝ) • (gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - zeroGen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i)))
      + ((0 : Sources Ω n m d N).ψ i ω - (auxSources P T N gen W û).ψ i ω)
      = dσA P T N gen W û i ω := fun i ω => by
    simp [dσA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  have eg : (fun ω => (1 : ℝ) • (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
      - (zeroGen : Generator Ω n m d).g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N))))
      + ((0 : Sources Ω n m d N).η ω - (auxSources P T N gen W û).η ω))
      = dgA P T N gen W û := by
    funext ω
    simp [dgA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  -- the differences
  have dXe : ∀ k ω, u.X k ω - v.X k ω = (û.X k ω - v.X k ω) - (û.X k ω - u.X k ω) :=
    fun k ω => by abel
  have dYe : ∀ k ω, u.Y k ω - v.Y k ω = (û.Y k ω - v.Y k ω) - (û.Y k ω - u.Y k ω) :=
    fun k ω => by abel
  have dZe : ∀ k ω, ‖u.Z k ω - v.Z k ω‖ₑ = ‖û.Z k ω - u.Z k ω‖ₑ := fun k ω => by
    rw [enorm_sub_rev]; rfl
  have h2c : 2 * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  have aemD : ∀ i : Fin N, AEMeasurable (fun ω => ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
      + ‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2 + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2) P := fun i =>
    ((aem_sq ((mX û hû _).sub (mX u hu.1 _))).add (aem_sq ((mY û hû _).sub (mY u hu.1 _)))).add
      (aem_sq ((mZ û hû _).sub (mZ u hu.1 _)))
  have aemeX : ∀ i : Fin N, AEMeasurable
      (fun ω => ‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2) P := fun i =>
    aem_sq ((mX û hû _).sub (mX v hv _))
  have aemE : ∀ i : Fin N, AEMeasurable (fun ω => ‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
      + ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2) P := fun i =>
    (aemeX i).add (aem_sq ((mY û hû _).sub (mY v hv _)))
  have aemf : ∀ i, AEMeasurable (fun ω => ‖dfA P T N gen W û i ω‖ₑ ^ 2) P := fun i =>
    aem_sq (mf i)
  have aemb : ∀ i, AEMeasurable (fun ω => ‖dbA P T N gen W û i ω‖ₑ ^ 2) P := fun i =>
    aem_sq (mb i)
  have aemfb : ∀ i, AEMeasurable (fun ω => ‖dfA P T N gen W û i ω‖ₑ ^ 2
      + ‖dbA P T N gen W û i ω‖ₑ ^ 2) P := fun i => (aemf i).add (aemb i)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · -- the terms in `δY_0` and `δX_N`
    rw [add_comm]
    refine add_le_add le_rfl ?_
    have hv0 : v.Y 0 = û.Y 0 := auxiliary_Y_zero û
    calc _ ≤ ENNReal.ofReal (η * stepSize T N)
          * (ENNReal.ofReal (gg G) * meanSq P (fun ω => u.Y 0 ω - v.Y 0 ω)) := by
          gcongr; exact meanSq_le_of_enorm (enorm_Gty_sq_le G) _
      _ = _ := by
          rw [hv0, meanSq_sub_comm (u.Y 0), hc, ENNReal.ofReal_mul hη.le,
            ENNReal.ofReal_mul hη.le]
          ring
  · -- the terminal data term
    rw [eg]
    gcongr
  · -- the sum
    gcongr with i
    calc _ ≤ ∫⁻ ω, 2 * c * (‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
            + ‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2 + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2)
          + (2 * c * (‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
            + ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2)
          + cD * (‖dfA P T N gen W û i ω‖ₑ ^ 2 + ‖dbA P T N gen W û i ω‖ₑ ^ 2
            + ‖dσA P T N gen W û i ω‖ₑ ^ 2)) ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [ef, eb, eσ]
          have ex := enorm_sub_sq_le (û.X i.castSucc ω - v.X i.castSucc ω)
            (û.X i.castSucc ω - u.X i.castSucc ω)
          rw [← dXe] at ex
          have ey := enorm_sub_sq_le (û.Y i.castSucc ω - v.Y i.castSucc ω)
            (û.Y i.castSucc ω - u.Y i.castSucc ω)
          rw [← dYe] at ey
          have hx := (enorm_Gx_sq_le G (u.X i.castSucc ω - v.X i.castSucc ω)).trans
            (mul_le_mul_right ex _)
          have hy := (enorm_Gty_sq_le G (u.Y i.castSucc ω - v.Y i.castSucc ω)).trans
            (mul_le_mul_right ey _)
          have hz := enorm_Gtz_sq_le G (u.Z i ω - v.Z i ω)
          rw [dZe] at hz
          set S1 := 2 * ‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
            + 2 * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
          set S2 := 2 * ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2
            + 2 * ‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
          set S3 := ‖û.Z i ω - u.Z i ω‖ₑ ^ 2
          calc _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal (gg G) * S1)
                + ENNReal.ofReal η * (ENNReal.ofReal (gg G) * S2 + ENNReal.ofReal (gg G) * S3)
                + cD * ‖dfA P T N gen W û i ω‖ₑ ^ 2 + cD * ‖dbA P T N gen W û i ω‖ₑ ^ 2
                + cD * ‖dσA P T N gen W û i ω‖ₑ ^ 2 := by
                refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
                · exact mul_le_mul_right hx _
                · exact mul_le_mul_right (add_le_add hy hz) _
                · exact mul_le_mul_left hc1 _
                · exact mul_le_mul_left hc2 _
                · exact mul_le_mul_left hc3 _
            _ ≤ (c * S1 + (c * S2 + c * (2 * S3)))
                + cD * ‖dfA P T N gen W û i ω‖ₑ ^ 2 + cD * ‖dbA P T N gen W û i ω‖ₑ ^ 2
                + cD * ‖dσA P T N gen W û i ω‖ₑ ^ 2 := by
                refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl) le_rfl
                · rw [← mul_assoc]; exact mul_le_mul_left hcε _
                · rw [mul_add, ← mul_assoc, ← mul_assoc, hcη]
                  exact add_le_add le_rfl (mul_le_mul_right
                    (le_mul_of_one_le_left' (by norm_num)) _)
            _ = _ := by ring
      _ = _ := by
          rw [lintegral_add_left' ((aemD i).const_mul _),
            lintegral_add_left' ((aemE i).const_mul _), lintegral_const_mul' _ _ h2c,
            lintegral_const_mul' _ _ h2c, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (aemeX i), lintegral_add_left' (aemfb i),
            lintegral_add_left' (aemf i)]
          unfold dsq esq meanSq
          ring
  · gcongr with i
    calc _ ≤ ∫⁻ ω, 2 * (‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
            + ‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2 + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2)
          + 2 * (‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
            + ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          have ex := enorm_sub_sq_le (û.X i.castSucc ω - v.X i.castSucc ω)
            (û.X i.castSucc ω - u.X i.castSucc ω)
          rw [← dXe] at ex
          have ey := enorm_sub_sq_le (û.Y i.castSucc ω - v.Y i.castSucc ω)
            (û.Y i.castSucc ω - u.Y i.castSucc ω)
          rw [← dYe] at ey
          rw [dZe]
          calc _ ≤ (2 * ‖û.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
                + 2 * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2)
              + (2 * ‖û.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2
                + 2 * ‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2)
              + 2 * ‖û.Z i ω - u.Z i ω‖ₑ ^ 2 :=
                add_le_add (add_le_add ex ey) (le_mul_of_one_le_left' (by norm_num))
            _ = _ := by ring
      _ = _ := by
          rw [lintegral_add_left' ((aemD i).const_mul _), lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' (aemeX i)]
          unfold dsq esq meanSq
          rfl

end MVFBSDE.LemmaA3
