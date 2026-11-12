/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4Estimates

/-!
# Corollary 4.3 and Remark 4.3 with adapted coefficients

The output `(X̂^{y,z}, Ŷ^{y,z}, Ẑ^{y,z})` of the Deep BSDE scheme driven by measurable trial
functions of linear growth, for an adapted generator with (H.1)(2) and (H.1)(3), lies in `𝒮_N^0`,
and its estimator `ℰ_π` is its terminal loss. With (4.efficient_T) of Theorem 4.2 this gives
Corollary 4.3. The forward Euler recursion, the orthogonal decomposition of one step and the
discrete Grönwall inequality give the stability bound of Remark 4.3 against a solution of (2.1),
and Theorem 3.1 and Proposition 4.1 then give its bound of the terminal loss.

* `deepTuple_inSN0`: the output lies in `𝒮_N^0`.
* `estimator_deepTuple`: `ℰ_π(X̂^{y,z}, Ŷ^{y,z}, Ẑ^{y,z})` is the terminal loss.
* `deep_euler_bound`: the stability of the Euler scheme of Remark 4.3, for every `N ≥ 1`.
-/

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

section Membership

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}

/-- A measurable function of linear growth of a random variable in `L²(m')` lies in
`L²(m')`. -/
lemma MemL2At.comp_linearGrowth {m' : MeasurableSpace Ω} (hm' : m' ≤ m0) {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {φ : E → F} (hφ : Measurable φ)
    (hg : LinearGrowth φ) {X : Ω → E} (hXm : Measurable[m'] X) (hX : MemLp X 2 P) :
    MemL2At P m' fun ω => φ (X ω) := by
  obtain ⟨K, hK⟩ := hg
  have hsm : StronglyMeasurable[m'] fun ω => φ (X ω) := (hφ.comp hXm).stronglyMeasurable
  refine ⟨hsm, ?_⟩
  have hb : MemLp (fun ω => K * (1 + ‖X ω‖)) 2 P :=
    ((memLp_const (1 : ℝ)).add hX.norm).const_mul K
  refine hb.of_le (hsm.mono hm').aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  exact (hK (X ω)).trans (le_abs_self _) |>.trans_eq (Real.norm_eq_abs _).symm

/-- A coefficient adapted, Lipschitz in the state and the law, and square integrable at
`(0, δ₀)`, taken at a time `t ∈ [0, T]` along a random triple of `L²(𝓕_t)`, lies in
`L²(𝓕_t)`. -/
lemma coef_memL2_of {F : Type} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {L : ℝ}
    (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hφ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ)
    (hL : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω t))
    (h0 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => φ ω t 0 (Measure.dirac 0))
    {Θ : Ω → Triple n m d} (hΘ : MemL2At P (𝓕 t) Θ) :
    MemL2At P (𝓕 t) fun ω => φ ω t (Θ ω) (law P Θ) := by
  have hsm : StronglyMeasurable[𝓕 t] fun ω => φ ω t (Θ ω) (law P Θ) :=
    (measurable_comp_prodMk (φ := fun ω θ => φ ω t θ (law P Θ))
      (hφ _ ht _ (law_mem_P2 hΘ.2)) hΘ.1.measurable).stronglyMeasurable
  exact ⟨hsm, memLp_of_isLipschitzW2 (hL _ ht) (h0 _ ht).2 hΘ.2
    (hsm.mono (𝓕.le _)).aestronglyMeasurable⟩

variable {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d}
  {c : Trial n m d N} {L : ℝ}

/-- The forward and backward components of the Deep BSDE scheme lie in `L²(𝓕_{t_i})`. -/
lemma deepXY_memL2 (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hξ : MemL2At P (𝓕 0) ξ₀) (hW : IsDrivingMartingale P 𝓕 T N W) (hc : c.Admissible)
    (hy : LinearGrowth c.y₀) (hz : ∀ i, LinearGrowth (c.z i)) (i : Fin (N + 1)) :
    MemL2At P (𝓕 (gridTime T N i)) (deepX P T N ξ₀ gen W c i) ∧
      MemL2At P (𝓕 (gridTime T N i)) (deepY P T N ξ₀ gen W c i) := by
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  have hLf : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.2
  induction i using Fin.induction with
  | zero =>
    have h0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
    rw [h0]
    refine ⟨hξ, ?_⟩
    have e : deepY P T N ξ₀ gen W c 0 = fun ω => c.y₀ (ξ₀ ω) := funext (deepY_zero P T ξ₀ gen W c)
    rw [e]
    exact MemL2At.comp_linearGrowth (𝓕.le 0) hc.measurable_y₀ hy hξ.1.measurable hξ.2
  | succ i ih =>
    obtain ⟨hX, hY⟩ := ih
    have ht : gridTime T N i ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hN i.2.le
    have hmono : 𝓕 (gridTime T N i) ≤ 𝓕 (gridTime T N i.succ) :=
      filtration_gridTime_mono hT.le (by simp)
    have hZ : MemL2At P (𝓕 (gridTime T N i)) (deepZ P T N ξ₀ gen W c i) :=
      MemL2At.comp_linearGrowth (𝓕.le _) (hc.measurable_z i) (hz i) hX.1.measurable hX.2
    have hΘ : MemL2At P (𝓕 (gridTime T N i)) ((deepTuple P T N ξ₀ gen W c).Θ i) :=
      ⟨stronglyMeasurable_tripleMk hX.1 hY.1 hZ.1, memLp_tripleMk hX.2 hY.2 hZ.2⟩
    have hτ : ∀ {k : ℕ} {V : Ω → Vec k}, MemL2At P (𝓕 (gridTime T N i)) V →
        MemL2At P (𝓕 (gridTime T N i.succ)) fun ω => stepSize T N • V ω := fun hV =>
      (hV.mono' hmono).const_smul _
    have eX : deepX P T N ξ₀ gen W c i.succ = fun ω => deepX P T N ξ₀ gen W c i.castSucc ω
        + (stepSize T N • gen.b ω (gridTime T N i) ((deepTuple P T N ξ₀ gen W c).Θ i ω)
            (law P ((deepTuple P T N ξ₀ gen W c).Θ i))
          + Mat.mulVec (gen.σ ω (gridTime T N i) ((deepTuple P T N ξ₀ gen W c).Θ i ω)
            (law P ((deepTuple P T N ξ₀ gen W c).Θ i))) (increment W i ω)) := by
      funext ω
      rw [← increment_deepX P T ξ₀ gen W c i ω, increment_apply]
      abel
    have eY : deepY P T N ξ₀ gen W c i.succ = fun ω => deepY P T N ξ₀ gen W c i.castSucc ω
        + (-(stepSize T N • gen.f ω (gridTime T N i) ((deepTuple P T N ξ₀ gen W c).Θ i ω)
            (law P ((deepTuple P T N ξ₀ gen W c).Θ i)))
          + Mat.mulVec (deepZ P T N ξ₀ gen W c i ω) (increment W i ω)) := by
      funext ω
      rw [← increment_deepY P T ξ₀ gen W c i ω, increment_apply]
      abel
    refine ⟨?_, ?_⟩
    · rw [eX]
      exact (hX.mono' hmono).add ((hτ (coef_memL2_of gen.b ht had.b hLb hci.b hΘ)).add
        (Reliability.mulVec_increment_memL2 hT hW i
          (coef_memL2_of gen.σ ht had.σ hLσ hci.σ hΘ)))
    · rw [eY]
      exact (hY.mono' hmono).add ((hτ (coef_memL2_of gen.f ht had.f hLf hci.f hΘ)).neg.add
        (Reliability.mulVec_increment_memL2 hT hW i hZ))

/-- The output `(X̂^{y,z}, Ŷ^{y,z}, Ẑ^{y,z}, 0)` of the Deep BSDE scheme, for measurable trial
functions of linear growth and an adapted generator with (H.1)(2) and (H.1)(3), lies in
`𝒮_N^0`. -/
theorem deepTuple_inSN0 (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hξ : MemL2At P (𝓕 0) ξ₀) (hW : IsDrivingMartingale P 𝓕 T N W) (hc : c.Admissible)
    (hy : LinearGrowth c.y₀) (hz : ∀ i, LinearGrowth (c.z i)) :
    InSN0 P 𝓕 T N W (deepTuple P T N ξ₀ gen W c) := by
  have h := deepXY_memL2 hT hN had hlip hci hξ hW hc hy hz
  have h0 := zero_inSN (n := n) (m := m) P 𝓕 T N W
  refine ⟨⟨fun i => (h i).1, fun i => (h i).2, fun i => ?_, h0.M, h0.M_zero, h0.martingale,
    h0.orthogonal⟩, fun _ => ae_of_all _ fun _ => rfl⟩
  exact MemL2At.comp_linearGrowth (𝓕.le _) (hc.measurable_z i) (hz i) (h i.castSucc).1.1.measurable
    (h i.castSucc).1.2

end Membership

section Estimator

variable (P : Measure Ω) (T : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
  (W : Fin (N + 1) → Ω → Vec d) (c : Trial n m d N)

/-- The estimator `ℰ_π` of the output of the Deep BSDE scheme is its terminal loss: the scheme
starts at `ξ₀` and its residuals vanish identically. -/
theorem estimator_deepTuple :
    estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c) = terminalLoss P T N ξ₀ gen W c := by
  set D := deepTuple P T N ξ₀ gen W c
  have hz : ∀ {E : Type} [NormedAddCommGroup E] {U : Ω → E}, (∀ ω, U ω = 0) → meanSq P U = 0 :=
    fun h => by simp [meanSq, h]
  have h1 : meanSq P (fun ω => D.X 0 ω - ξ₀ ω) = 0 := hz fun ω => sub_self _
  have hX : ∀ i : Fin N, meanSq P (fun ω => D.X i.succ ω - D.X 0 ω
      - ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.b ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))
            + Mat.mulVec (gen.σ ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))
              (increment W j ω))) = 0 := by
    intro i
    refine hz fun ω => ?_
    rw [sub_eq_zero, ← Fin.sum_Iic_sub i (fun k => D.X k ω)]
    exact Finset.sum_congr rfl fun j _ => increment_deepX P T ξ₀ gen W c j ω
  have hY : ∀ i : Fin N, meanSq P (fun ω => D.Y i.succ ω - D.Y 0 ω
      + ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.f ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))
            - Mat.mulVec (D.Z j ω) (increment W j ω))
      - D.M i.succ ω) = 0 := by
    intro i
    refine hz fun ω => ?_
    have hY' : D.Y i.succ ω - D.Y 0 ω = ∑ j ∈ Finset.Iic i, increment D.Y j ω :=
      (Fin.sum_Iic_sub i (fun k => D.Y k ω)).symm
    have hM : D.M i.succ ω = 0 := rfl
    rw [hY', hM, sub_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show increment D.Y j ω = _ from increment_deepY P T ξ₀ gen W c j ω]
    simp only [D, deepTuple, Tuple.ofTriple]
    abel
  have h0 : (⨆ _ : Fin N, (0 : ℝ≥0∞)) = 0 := ENNReal.iSup_eq_zero.2 fun _ => rfl
  simp only [estimator, h1, hX, hY, zero_add, h0, add_zero]
  rfl

end Estimator

section Euler

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d}
  {c : Trial n m d N} {L : ℝ}

/-- The constant `κ = 1 + 12 L² (1 + T)` of one step of the Euler recursion. -/
def eulerKappa (T L : ℝ) : ℝ := 1 + 12 * L ^ 2 * (1 + T)

/-- The constant `exp(κ T) κ` of the stability bound of Remark 4.3. -/
def eulerConst (T L : ℝ) : ℝ := Real.exp (eulerKappa T L * T) * eulerKappa T L

lemma one_le_eulerKappa {T : ℝ} (hT : 0 ≤ T) (L : ℝ) : 1 ≤ eulerKappa T L := by
  unfold eulerKappa; nlinarith [sq_nonneg L]

lemma eulerConst_pos {T : ℝ} (hT : 0 ≤ T) (L : ℝ) : 0 < eulerConst T L := by
  have := one_le_eulerKappa hT L
  unfold eulerConst; positivity

/-- The discrete Grönwall argument of Remark 4.3: if `x_{j+1} + y_{j+1} ≤ (1 + κτ)(x_j + y_j)
+ κτ z_j + (m_{j+1} - m_j)` with `m` increasing, `x_0 = m_0 = 0` and `N τ = T`, then
`x_i + y_i ≤ exp(κ T) κ (y_0 + ∑_j z_j τ + m_N)`. -/
lemma euler_gronwall {x y m : Fin (N + 1) → ℝ} {z : Fin N → ℝ} {κ τ T : ℝ} (hκ : 1 ≤ κ)
    (hτ : 0 ≤ τ) (hNτ : (N : ℝ) * τ = T) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ j, 0 ≤ z j) (hx0 : x 0 = 0) (hm0 : m 0 = 0)
    (hstep : ∀ j : Fin N, x j.succ + y j.succ ≤ (1 + κ * τ) * (x j.castSucc + y j.castSucc)
      + κ * τ * z j + (m j.succ - m j.castSucc) ∧ 0 ≤ m j.succ - m j.castSucc)
    (i : Fin (N + 1)) :
    x i + y i ≤ Real.exp (κ * T) * κ * (y 0 + ∑ j : Fin N, z j * τ + m (Fin.last N)) := by
  let idx : ℕ → Fin (N + 1) := fun k => ⟨min k N, by omega⟩
  let a : ℕ → ℝ := fun k => x (idx k) + y (idx k)
  let μ : ℕ → ℝ := fun k => m (idx k)
  let zz : ℕ → ℝ := fun k => if h : k < N then z ⟨k, h⟩ else 0
  let b : ℕ → ℝ := fun k => if k < N then κ * τ * zz k + (μ (k + 1) - μ k) else 0
  have hidx_succ : ∀ (k : ℕ) (h : k < N), idx (k + 1) = (⟨k, h⟩ : Fin N).succ := fun k h =>
    Fin.ext (by simp [idx]; omega)
  have hidx_cs : ∀ (k : ℕ) (h : k < N), idx k = (⟨k, h⟩ : Fin N).castSucc := fun k h =>
    Fin.ext (by simp [idx]; omega)
  have hzz : ∀ (k : ℕ) (h : k < N), zz k = z ⟨k, h⟩ := fun k h => dif_pos h
  have hκτ : 0 ≤ κ * τ := mul_nonneg (zero_le_one.trans hκ) hτ
  have hb : ∀ k, 0 ≤ b k := by
    intro k
    by_cases h : k < N
    · have h2 := (hstep ⟨k, h⟩).2
      rw [← hidx_succ k h, ← hidx_cs k h] at h2
      have h3 : 0 ≤ κ * τ * zz k := by rw [hzz k h]; exact mul_nonneg hκτ (hz _)
      change 0 ≤ if k < N then κ * τ * zz k + (μ (k + 1) - μ k) else 0
      rw [if_pos h]
      exact add_nonneg h3 h2
    · change 0 ≤ if k < N then κ * τ * zz k + (μ (k + 1) - μ k) else 0
      rw [if_neg h]
  have ha0 : 0 ≤ a 0 := add_nonneg (hx _) (hy _)
  have hrec : ∀ k < N, a (k + 1) ≤ (1 + κ * τ) * a k + b k := by
    intro k h
    have h1 := (hstep ⟨k, h⟩).1
    rw [← hidx_succ k h, ← hidx_cs k h, ← hzz k h] at h1
    change x (idx (k + 1)) + y (idx (k + 1)) ≤ (1 + κ * τ) * (x (idx k) + y (idx k))
      + (if k < N then κ * τ * zz k + (μ (k + 1) - μ k) else 0)
    rw [if_pos h]
    linarith
  have hR : 1 ≤ 1 + κ * τ := by linarith
  have hfr := forward_recursion hR hb ha0 hrec i (by omega)
  have hpow : (1 + κ * τ) ^ N ≤ Real.exp (κ * T) := one_add_pow_le_exp hκτ hNτ
  have hsumb : ∑ k ∈ range N, b k = κ * τ * ∑ j : Fin N, z j + (m (Fin.last N) - m 0) := by
    have e1 : ∑ k ∈ range N, b k = ∑ k ∈ range N, (κ * τ * zz k + (μ (k + 1) - μ k)) :=
      Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)
    rw [e1, Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.mul_sum]
    have e2 : ∑ k ∈ range N, zz k = ∑ j : Fin N, z j := by
      rw [← Fin.sum_univ_eq_sum_range zz N]
      exact Finset.sum_congr rfl fun j _ => hzz j j.2
    have e3 : μ N = m (Fin.last N) := congrArg m (Fin.ext (by simp [idx]))
    have e4 : μ 0 = m 0 := rfl
    rw [e2, e3, e4]
  have hai : a i = x i + y i := by
    have : idx i = i := Fin.ext (by simp [idx]; omega)
    change x (idx i) + y (idx i) = _
    rw [this]
  have ha00 : a 0 = y 0 := by
    have : idx 0 = 0 := rfl
    change x (idx 0) + y (idx 0) = _
    rw [this, hx0, zero_add]
  rw [hai, ha00, hsumb, hm0, sub_zero] at hfr
  have hZ : 0 ≤ ∑ j : Fin N, z j := Finset.sum_nonneg fun j _ => hz j
  have hm : 0 ≤ m (Fin.last N) := by
    have h1 := Finset.sum_range_sub μ N
    have e3 : μ N = m (Fin.last N) := congrArg m (Fin.ext (by simp [idx]))
    have h2 : 0 ≤ ∑ k ∈ range N, (μ (k + 1) - μ k) := Finset.sum_nonneg fun k hk => by
      have h := Finset.mem_range.1 hk
      have h2 := (hstep ⟨k, h⟩).2
      rw [← hidx_succ k h, ← hidx_cs k h] at h2
      exact h2
    have e4 : μ 0 = 0 := hm0
    linarith
  have hS : 0 ≤ y 0 + κ * τ * ∑ j : Fin N, z j + m (Fin.last N) :=
    add_nonneg (add_nonneg (hy 0) (mul_nonneg hκτ hZ)) hm
  have hsum' : ∑ j : Fin N, z j * τ = τ * ∑ j : Fin N, z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc x i + y i ≤ (1 + κ * τ) ^ N * (y 0 + κ * τ * ∑ j : Fin N, z j + m (Fin.last N)) := by
        linarith
    _ ≤ Real.exp (κ * T) * (y 0 + κ * τ * ∑ j : Fin N, z j + m (Fin.last N)) := by gcongr
    _ ≤ Real.exp (κ * T) * (κ * (y 0 + ∑ j : Fin N, z j * τ + m (Fin.last N))) := by
        gcongr
        rw [hsum']
        have h1 : 0 ≤ τ * ∑ j : Fin N, z j := mul_nonneg hτ hZ
        have h2 : 0 ≤ (κ - 1) * (y 0 + m (Fin.last N)) :=
          mul_nonneg (by linarith) (add_nonneg (hy 0) hm)
        nlinarith
    _ = Real.exp (κ * T) * κ * (y 0 + ∑ j : Fin N, z j * τ + m (Fin.last N)) := by ring

/-- The stability of the Euler scheme (Remark 4.3, Remark 4.6 of the journal version): for an
adapted generator with (H.1)(2) and (H.1)(3), measurable trial functions of linear growth and a
solution `(X^π, Y^π, Z^π, M^π)` of (2.1) on `π_N`,
`max_{i ≤ N} (𝔼|X̂_i - X^π_i|² + 𝔼|Ŷ_i - Y^π_i|²)
≤ C (𝔼|Ŷ_0 - Y^π_0|² + ∑_{i<N} 𝔼|Ẑ_i - Z^π_i|² τ_N + 𝔼|M^π_N|²)` with `C = eulerConst T L`. -/
theorem deep_euler_bound (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hξ : MemL2At P (𝓕 0) ξ₀) (hW : IsDrivingMartingale P 𝓕 T N W) (hc : c.Admissible)
    (hy : LinearGrowth c.y₀) (hz : ∀ i, LinearGrowth (c.z i)) {u : Tuple Ω n m d N}
    (hu : IsSolution P 𝓕 T N ξ₀ gen W u) :
    (⨆ i : Fin (N + 1),
        meanSq P (fun ω => deepX P T N ξ₀ gen W c i ω - u.X i ω)
          + meanSq P (fun ω => deepY P T N ξ₀ gen W c i ω - u.Y i ω))
      ≤ ENNReal.ofReal (eulerConst T L) * (meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω
            - u.Y 0 ω)
        + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - u.Z i ω)
            * ENNReal.ofReal (stepSize T N)
        + meanSq P (u.M (Fin.last N))) := by
  have hDS : InSN P 𝓕 T N W (deepTuple P T N ξ₀ gen W c) :=
    (deepTuple_inSN0 hT hN had hlip hci hξ hW hc hy hz).1
  have huS := hu.1
  set D := deepTuple P T N ξ₀ gen W c with hD
  set τ := stepSize T N with hτ
  have hτ0 : 0 ≤ τ := stepSize_nonneg hT.le N
  have hτT : τ ≤ T := by
    rw [hτ, stepSize]
    exact div_le_self hT.le (by exact_mod_cast hN)
  have hL0 : 0 ≤ L := hlip.nonneg
  set κ := eulerKappa T L with hκ
  have hκ1 : 1 ≤ κ := one_le_eulerKappa hT.le L
  have hincX : ∀ (j : Fin N) (ω : Ω), increment D.X j ω =
      τ • gen.b ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))
        + Mat.mulVec (gen.σ ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))) (increment W j ω) :=
    fun j ω => increment_deepX P T ξ₀ gen W c j ω
  have hincY : ∀ (j : Fin N) (ω : Ω), increment D.Y j ω =
      -(τ • gen.f ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))
        + Mat.mulVec (D.Z j ω) (increment W j ω) :=
    fun j ω => increment_deepY P T ξ₀ gen W c j ω
  have hLip : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) ∧
      IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => h.1 t ht
  have hgt : ∀ j : Fin N, gridTime T N j ∈ Set.Icc 0 T := fun j =>
    gridTime_mem_Icc hT.le hN j.2.le
  -- the real sequences
  set xs : Fin (N + 1) → ℝ := fun i => ∫ ω, ‖u.X i ω - D.X i ω‖ ^ 2 ∂P with hxs
  set ys : Fin (N + 1) → ℝ := fun i => ∫ ω, ‖u.Y i ω - D.Y i ω‖ ^ 2 ∂P with hys
  set zs : Fin N → ℝ := fun j => ∫ ω, ‖u.Z j ω - D.Z j ω‖ ^ 2 ∂P with hzs
  set ms : Fin (N + 1) → ℝ := fun i => ∫ ω, ‖u.M i ω‖ ^ 2 ∂P with hms
  have hxs0 : ∀ i, 0 ≤ xs i := fun i => integral_nonneg fun _ => by positivity
  have hys0 : ∀ i, 0 ≤ ys i := fun i => integral_nonneg fun _ => by positivity
  have hzs0 : ∀ j, 0 ≤ zs j := fun j => integral_nonneg fun _ => by positivity
  -- one step
  have hstep : ∀ j : Fin N,
      xs j.succ + ys j.succ ≤ (1 + κ * τ) * (xs j.castSucc + ys j.castSucc) + κ * τ * zs j
        + (ms j.succ - ms j.castSucc) ∧ 0 ≤ ms j.succ - ms j.castSucc := by
    intro j
    obtain ⟨hdb, hBb⟩ := Stab.coef_diff hT.le hN gen.b had.b
      (fun j => (hLip _ (hgt j)).mono fun _ h => h.1) huS hDS j
    obtain ⟨hdσ, hBσ⟩ := Stab.coef_diff hT.le hN gen.σ had.σ
      (fun j => (hLip _ (hgt j)).mono fun _ h => h.2.1) huS hDS j
    obtain ⟨hdf, hBf⟩ := Stab.coef_diff hT.le hN gen.f had.f
      (fun j => (hLip _ (hgt j)).mono fun _ h => h.2.2) huS hDS j
    have hdX : MemL2At P (𝓕 (gridTime T N j))
        (fun ω => u.X j.castSucc ω - D.X j.castSucc ω) :=
      (huS.X j.castSucc).sub (hDS.X j.castSucc)
    have hdY : MemL2At P (𝓕 (gridTime T N j))
        (fun ω => u.Y j.castSucc ω - D.Y j.castSucc ω) :=
      (huS.Y j.castSucc).sub (hDS.Y j.castSucc)
    have hdZ : MemL2At P (𝓕 (gridTime T N j)) (fun ω => u.Z j ω - D.Z j ω) :=
      (huS.Z j).sub (hDS.Z j)
    have hμ : MemLp (increment u.M j) 2 P := (huS.M j.succ).2.sub (huS.M j.castSucc).2
    have hμ0 := huS.martingale.condExp_increment j
    have hμW := condExp_outer_increment_eq_zero hW huS.M huS.martingale huS.orthogonal j
    -- the forward step
    have hfwd : ∀ᵐ ω ∂P, u.X j.succ ω - D.X j.succ ω =
        ((u.X j.castSucc ω - D.X j.castSucc ω)
          + τ • (gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.b ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))))
        + Mat.mulVec (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.σ ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))) (increment W j ω) := by
      filter_upwards [hu.2.forward j] with ω hω
      have e1 : u.X j.succ ω = u.X j.castSucc ω + increment u.X j ω := by
        rw [increment_apply]; abel
      have e2 : D.X j.succ ω = D.X j.castSucc ω + increment D.X j ω := by
        rw [increment_apply]; abel
      rw [e1, e2, hω, hincX, smul_sub, Mat.mulVec_sub_left]
      abel
    have hbwd : ∀ᵐ ω ∂P, u.Y j.succ ω - D.Y j.succ ω =
        ((u.Y j.castSucc ω - D.Y j.castSucc ω)
          + τ • -(gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.f ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))))
        + Mat.mulVec (u.Z j ω - D.Z j ω) (increment W j ω) + increment u.M j ω := by
      filter_upwards [hu.2.backward j] with ω hω
      have e1 : u.Y j.succ ω = u.Y j.castSucc ω + increment u.Y j ω := by
        rw [increment_apply]; abel
      have e2 : D.Y j.succ ω = D.Y j.castSucc ω + increment D.Y j ω := by
        rw [increment_apply]; abel
      rw [e1, e2, hω, hincY, smul_neg, smul_sub, Mat.mulVec_sub_left]
      abel
    have hAx : MemL2At P (𝓕 (gridTime T N j)) (fun ω => (u.X j.castSucc ω - D.X j.castSucc ω)
        + τ • (gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
          - gen.b ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))) :=
      hdX.add (hdb.const_smul τ)
    have hAy : MemL2At P (𝓕 (gridTime T N j)) (fun ω => (u.Y j.castSucc ω - D.Y j.castSucc ω)
        + τ • -(gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
          - gen.f ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))) :=
      hdY.add (hdf.neg.const_smul τ)
    have hx : xs j.succ = ∫ ω, ‖(u.X j.castSucc ω - D.X j.castSucc ω)
          + τ • (gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.b ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))‖ ^ 2 ∂P
        + τ * ∫ ω, ‖gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.σ ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))‖ ^ 2 ∂P := by
      rw [← integral_norm_add_mulVec_sq hT.le hW j hAx hdσ]
      exact integral_congr_ae (hfwd.mono fun ω hω => congrArg (fun w => ‖w‖ ^ 2) hω)
    have hy' : ys j.succ = ∫ ω, ‖(u.Y j.castSucc ω - D.Y j.castSucc ω)
          + τ • -(gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.f ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))‖ ^ 2 ∂P
        + τ * zs j + ∫ ω, ‖increment u.M j ω‖ ^ 2 ∂P := by
      rw [← integral_norm_add_mulVec_add_sq hT.le hW j hAy hdZ hμ hμ0 hμW]
      exact integral_congr_ae (hbwd.mono fun ω hω => congrArg (fun w => ‖w‖ ^ 2) hω)
    have hm : ms j.succ = ms j.castSucc + ∫ ω, ‖increment u.M j ω‖ ^ 2 ∂P := by
      have h0 : MemL2At P (𝓕 (gridTime T N j)) (fun _ => (0 : Mat m d)) :=
        ⟨stronglyMeasurable_const, MemLp.zero'⟩
      have h := integral_norm_add_mulVec_add_sq hT.le hW j (huS.M j.castSucc) h0 hμ hμ0 hμW
      simp only [Mat.mulVec_zero_left, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, mul_zero] at h
      have e : ∀ ω, u.M j.castSucc ω + increment u.M j ω = u.M j.succ ω := by
        intro ω; simp only [increment_apply]; abel
      simp only [e] at h
      exact h
    have hμ2 : 0 ≤ ∫ ω, ‖increment u.M j ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
    have hYx := integral_norm_add_smul_sq_le hdX.2 hdb.2 one_pos hτ0
    have hYy := integral_norm_add_smul_sq_le hdY.2 hdf.2.neg one_pos hτ0
    simp only [Pi.neg_apply, norm_neg, div_one] at hYy hYx
    set s := xs j.castSucc + ys j.castSucc + zs j with hs
    set Bb := ∫ ω, ‖gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
      - gen.b ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))‖ ^ 2 ∂P
    set Bσ := ∫ ω, ‖gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
      - gen.σ ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))‖ ^ 2 ∂P
    set Bf := ∫ ω, ‖gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
      - gen.f ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j))‖ ^ 2 ∂P
    have hBb' : Bb ≤ 4 * L ^ 2 * s := hBb
    have hBσ' : Bσ ≤ 4 * L ^ 2 * s := hBσ
    have hBf' : Bf ≤ 4 * L ^ 2 * s := hBf
    have hBb0 : 0 ≤ Bb := integral_nonneg fun _ => by positivity
    have hBf0 : 0 ≤ Bf := integral_nonneg fun _ => by positivity
    have hs0 : 0 ≤ s := add_nonneg (add_nonneg (hxs0 _) (hys0 _)) (hzs0 _)
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    have k1 : τ * (1 + τ) * (Bb + Bf) ≤ τ * (1 + T) * (8 * L ^ 2 * s) := by
      have : Bb + Bf ≤ 8 * L ^ 2 * s := by linarith
      have h1 : τ * (1 + τ) ≤ τ * (1 + T) := by nlinarith
      calc τ * (1 + τ) * (Bb + Bf) ≤ τ * (1 + T) * (Bb + Bf) := by gcongr
        _ ≤ τ * (1 + T) * (8 * L ^ 2 * s) := by gcongr
    have k2 : τ * Bσ ≤ τ * (1 + T) * (4 * L ^ 2 * s) := by
      calc τ * Bσ ≤ τ * (4 * L ^ 2 * s) := by gcongr
        _ ≤ τ * (1 + T) * (4 * L ^ 2 * s) := by
          have : 0 ≤ τ * (4 * L ^ 2 * s) := by positivity
          nlinarith
    refine ⟨?_, by rw [hm]; linarith⟩
    rw [hx, hy', hm]
    have hκe : κ = 1 + 12 * L ^ 2 * (1 + T) := rfl
    have key : τ * (1 + T) * (8 * L ^ 2 * s) + τ * (1 + T) * (4 * L ^ 2 * s)
        = (κ - 1) * τ * (xs j.castSucc + ys j.castSucc) + (κ - 1) * τ * zs j := by
      rw [hκe, hs]; ring
    have hYx' : ∫ ω, ‖(u.X j.castSucc ω - D.X j.castSucc ω)
          + τ • (gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.b ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))‖ ^ 2 ∂P
        ≤ (1 + τ) * xs j.castSucc + τ * (1 + τ) * Bb := hYx
    have hYy' : ∫ ω, ‖(u.Y j.castSucc ω - D.Y j.castSucc ω)
          + τ • -(gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - gen.f ω (gridTime T N j) (D.Θ j ω) (law P (D.Θ j)))‖ ^ 2 ∂P
        ≤ (1 + τ) * ys j.castSucc + τ * (1 + τ) * Bf := hYy
    linarith [hYx', hYy', k1, k2, key]
  have hNτ : (N : ℝ) * τ = T := by
    rw [hτ, stepSize]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have hms0 : ms 0 = 0 := by
    simp only [hms]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (huS.M_zero.mono fun ω hω => by
      simp [hω])]
    simp
  have hxs0' : xs 0 = 0 := by
    simp only [hxs]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hu.2.initial.mono fun ω hω => by
      simp [hω, D, deepTuple, Tuple.ofTriple])]
    simp
  have hms_last : 0 ≤ ms (Fin.last N) := integral_nonneg fun _ => by positivity
  have hreal := euler_gronwall hκ1 hτ0 hNτ hxs0 hys0 hzs0 hxs0' hms0 hstep
  -- back to `ℝ≥0∞`
  have hmX : ∀ i, meanSq P (fun ω => deepX P T N ξ₀ gen W c i ω - u.X i ω)
      = ENNReal.ofReal (xs i) := fun i => by
    rw [meanSq_sub_comm]; exact meanSq_eq_ofReal_integral ((huS.X i).2.sub (hDS.X i).2)
  have hmY : ∀ i, meanSq P (fun ω => deepY P T N ξ₀ gen W c i ω - u.Y i ω)
      = ENNReal.ofReal (ys i) := fun i => by
    rw [meanSq_sub_comm]; exact meanSq_eq_ofReal_integral ((huS.Y i).2.sub (hDS.Y i).2)
  have hmZ : ∀ j, meanSq P (fun ω => deepZ P T N ξ₀ gen W c j ω - u.Z j ω)
      = ENNReal.ofReal (zs j) := fun j => by
    rw [meanSq_sub_comm]; exact meanSq_eq_ofReal_integral ((huS.Z j).2.sub (hDS.Z j).2)
  have hmM : meanSq P (u.M (Fin.last N)) = ENNReal.ofReal (ms (Fin.last N)) :=
    meanSq_eq_ofReal_integral (huS.M _).2
  have hRHS : ENNReal.ofReal (eulerConst T L) * (meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω
        - u.Y 0 ω)
      + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - u.Z i ω)
          * ENNReal.ofReal (stepSize T N)
      + meanSq P (u.M (Fin.last N)))
      = ENNReal.ofReal (eulerConst T L * (ys 0 + ∑ j : Fin N, zs j * τ + ms (Fin.last N))) := by
    have hzτ : 0 ≤ ∑ j : Fin N, zs j * τ := Finset.sum_nonneg fun j _ => mul_nonneg (hzs0 j) hτ0
    simp only [hmY, hmZ, hmM, ← hτ]
    rw [ENNReal.ofReal_mul (eulerConst_pos hT.le L).le,
      ENNReal.ofReal_add (add_nonneg (hys0 0) hzτ) hms_last,
      ENNReal.ofReal_add (hys0 0) hzτ,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hzs0 j) hτ0)]
    congr 3
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hzs0 j)).symm
  rw [hRHS]
  refine iSup_le fun i => ?_
  rw [hmX, hmY, ← ENNReal.ofReal_add (hxs0 i) (hys0 i)]
  exact ENNReal.ofReal_le_ofReal (hreal i)

end Euler

/-- Corollary 4.3 (Corollary 4.5 of the journal version) with adapted coefficients: for trial
families of measurable functions of linear growth, `ERR(X̂^{y,z}, Ŷ^{y,z}, Ẑ^{y,z})
≤ C (ω̄(τ_N)² + R_π + 𝔼|Ŷ^{y,z}_N - g(X̂^{y,z}_N, ℙ_{X̂^{y,z}_N})|²)` for all large `N`. -/
theorem deep_bsde_adapted : PaperSpec.deep_bsde_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ 𝒴 𝒵 hadm hlin X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := efficient_T_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  refine ⟨C, hC, N₀, fun N hN hNN c hc => ?_⟩
  have hin := deepTuple_inSN0 hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init
    (S.isDrivingMartingale_gridW hT N) (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2
  have key := h N hN hNN _ _ _ hin
  rwa [show Tuple.ofTriple (deepX P T N ξ₀ gen (S.gridW T N) c)
      (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
      = deepTuple P T N ξ₀ gen (S.gridW T N) c from rfl, estimator_deepTuple] at key

/-- Remark 4.3 (Remark 4.6 of the journal version), the stability of the Euler scheme, with
adapted coefficients. -/
theorem rmk43_euler_adapted : PaperSpec.rmk43_euler_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ 𝒴 𝒵 hadm hlin
  refine ⟨eulerConst T L, eulerConst_pos hT.le L, 0, fun N hN _ c hc u hu => ?_⟩
  exact deep_euler_bound hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init
    (S.isDrivingMartingale_gridW hT N) (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2 hu

/-- The bound of the estimator of the output of the Deep BSDE scheme in Remark 4.3, for one
trial: `ℰ_π ≤ C₃ (C_E + 2)(2 q + 2 C₁ (ω̄(τ_N)² + R_π))` with
`q = 𝔼|Ŷ_0 - Y_0|² + ∑_{i<N} 𝔼|Ẑ_i - Z̄_i|² τ_N`, from Theorem 3.1 against a solution `u` of
(2.1), the stability of the Euler scheme and Proposition 4.1. -/
lemma estimator_deep_le {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
    (hT : 0 < T) (hN : 1 ≤ N) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {W : Fin (N + 1) → Ω → Vec d} {c : Trial n m d N} {L : ℝ} (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hξ : MemL2At P (𝓕 0) ξ₀) (hW : IsDrivingMartingale P 𝓕 T N W) (hc : c.Admissible)
    (hy : LinearGrowth c.y₀) (hz : ∀ i, LinearGrowth (c.z i)) {u : Tuple Ω n m d N}
    (hu : IsSolution P 𝓕 T N ξ₀ gen W u) {Y₀ : Ω → Vec m} (hY₀ : StronglyMeasurable Y₀)
    {Zb : Fin N → Ω → Mat m d} (hZb : ∀ i, StronglyMeasurable (Zb i)) {C₃ : ℝ}
    (h31 : estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c)
      ≤ ENNReal.ofReal C₃ * errorSq P T N (deepTuple P T N ξ₀ gen W c) u) :
    estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c)
      ≤ ENNReal.ofReal C₃ * ((ENNReal.ofReal (eulerConst T L) + 2)
        * (2 * (meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω - Y₀ ω)
            + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - Zb i ω)
              * ENNReal.ofReal (stepSize T N))
          + 2 * (meanSq P (fun ω => Y₀ ω - u.Y 0 ω)
            + ∑ i : Fin N, meanSq P (fun ω => Zb i ω - u.Z i ω) * ENNReal.ofReal (stepSize T N)
            + meanSq P (u.M (Fin.last N))))) := by
  have hDS : InSN P 𝓕 T N W (deepTuple P T N ξ₀ gen W c) :=
    (deepTuple_inSN0 hT hN had hlip hci hξ hW hc hy hz).1
  have hE := deep_euler_bound hT hN had hlip hci hξ hW hc hy hz hu
  set τ := ENNReal.ofReal (stepSize T N)
  set Q := meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω - u.Y 0 ω)
    + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - u.Z i ω) * τ
    + meanSq P (u.M (Fin.last N)) with hQ
  have hM : meanSq P (fun ω => (deepTuple P T N ξ₀ gen W c).M (Fin.last N) ω - u.M (Fin.last N) ω)
      = meanSq P (u.M (Fin.last N)) := by
    simp [meanSq, deepTuple, Tuple.ofTriple]
  have herr : errorSq P T N (deepTuple P T N ξ₀ gen W c) u
      ≤ (ENNReal.ofReal (eulerConst T L) + 2) * Q := by
    unfold errorSq
    rw [hM]
    have h1 : ∑ i : Fin N, meanSq P (fun ω => (deepTuple P T N ξ₀ gen W c).Z i ω - u.Z i ω) * τ
        ≤ Q := le_trans le_add_self le_self_add
    have h2 : meanSq P (u.M (Fin.last N)) ≤ Q := le_add_self
    calc _ ≤ ENNReal.ofReal (eulerConst T L) * Q + Q + Q := by gcongr; exact hE
      _ = (ENNReal.ofReal (eulerConst T L) + 2) * Q := by ring
  have hQ' : Q ≤ 2 * (meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω - Y₀ ω)
        + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - Zb i ω) * τ)
      + 2 * (meanSq P (fun ω => Y₀ ω - u.Y 0 ω)
        + ∑ i : Fin N, meanSq P (fun ω => Zb i ω - u.Z i ω) * τ
        + meanSq P (u.M (Fin.last N))) := by
    have hy0 := meanSq_sub_le_two (P := P) (U := deepY P T N ξ₀ gen W c 0) (V := Y₀)
      (R := u.Y 0) (((hDS.Y 0).1.mono (𝓕.le _)).aestronglyMeasurable.sub
        hY₀.aestronglyMeasurable)
    have hzi : ∀ i, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - u.Z i ω) * τ
        ≤ 2 * (meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - Zb i ω) * τ)
          + 2 * (meanSq P (fun ω => Zb i ω - u.Z i ω) * τ) := fun i => by
      have := meanSq_sub_le_two (P := P) (U := deepZ P T N ξ₀ gen W c i) (V := Zb i)
        (R := u.Z i) (((hDS.Z i).1.mono (𝓕.le _)).aestronglyMeasurable.sub
          (hZb i).aestronglyMeasurable)
      calc _ ≤ (2 * meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - Zb i ω)
            + 2 * meanSq P (fun ω => Zb i ω - u.Z i ω)) * τ := by gcongr
        _ = _ := by ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hzi i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    rw [hQ]
    calc _ ≤ (2 * meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω - Y₀ ω)
            + 2 * meanSq P (fun ω => Y₀ ω - u.Y 0 ω))
          + (2 * ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω - Zb i ω) * τ
            + 2 * ∑ i : Fin N, meanSq P (fun ω => Zb i ω - u.Z i ω) * τ)
          + 2 * meanSq P (u.M (Fin.last N)) := by
          gcongr
          exact le_mul_of_one_le_left zero_le (by norm_num)
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal C₃ * errorSq P T N (deepTuple P T N ξ₀ gen W c) u := h31
    _ ≤ ENNReal.ofReal C₃ * ((ENNReal.ofReal (eulerConst T L) + 2) * Q) := by gcongr
    _ ≤ _ := by gcongr

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, with adapted
coefficients. -/
theorem rmk43_loss_adapted : PaperSpec.rmk43_loss_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ 𝒴 𝒵 hadm hlin X Y Z hsol
  obtain ⟨C₁, hC₁, N₁, h41⟩ := time_error_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  obtain ⟨C₃, hC₃, h31⟩ := error_efficient_discrete_exp_adapted T hT L
  obtain ⟨N₃, -, hwp⟩ := wp_bwd_imp_adapted n m d hn hm hd T hT Ω mΩ P hP S.filtration ξ₀ gen
    G α β₁ β₂ L hH had
  set CE := eulerConst T L
  have hCE : 0 < CE := eulerConst_pos hT.le L
  set K : ℝ := C₃ * (CE + 2) * (2 * (1 + C₁)) with hK_def
  have hK : 0 < K := by positivity
  refine ⟨K, hK, max N₁ N₃, fun N hN hNN => ⟨?_, ?_⟩⟩
  · exact iInf_congr fun c => iInf_congr fun _ =>
      (estimator_deepTuple P T ξ₀ gen (S.gridW T N) c).symm
  have hN1 : N₁ ≤ N := le_of_max_le_left hNN
  have hN3 : N₃ ≤ N := le_of_max_le_right hNN
  set W := S.gridW T N
  have hW : IsDrivingMartingale P S.filtration T N W := S.isDrivingMartingale_gridW hT N
  obtain ⟨u, hu⟩ := (hwp N hN hN3 W hW).1
  set A := ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z
  set q : Trial n m d N → ℝ≥0∞ := fun c =>
    meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω - Y 0 ω)
      + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω
          - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N) with hq
  have hY0 : StronglyMeasurable (Y 0) :=
    (hsol.Y_mem.adapted 0 ⟨le_rfl, hT.le⟩).mono (S.filtration.le 0)
  have hZb : ∀ i, StronglyMeasurable (zBar P S.filtration T N Z i) := fun i => by
    have h := (stronglyMeasurable_condExp (μ := P) (m := S.filtration (gridTime T N i))
      (f := fun ω' => ∫ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), Z s ω')).mono
      (S.filtration.le _)
    exact h.const_smul (stepSize T N)⁻¹
  -- Proposition 4.1 for `u`
  have hP41 : meanSq P (fun ω => Y 0 ω - u.Y 0 ω)
      + ∑ i : Fin N, meanSq P (fun ω => zBar P S.filtration T N Z i ω - u.Z i ω)
        * ENNReal.ofReal (stepSize T N)
      + meanSq P (u.M (Fin.last N)) ≤ ENNReal.ofReal C₁ * A := by
    refine le_trans ?_ (h41 N hN hN1 u hu)
    unfold errGrid
    gcongr
    have h0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
    refine le_trans ?_ (le_iSup _ (0 : Fin (N + 1)))
    rw [h0]
    exact le_add_self
  have hone : ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
      estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c) ≤ ENNReal.ofReal K * (A + q c) := by
    intro c hc
    have hDS : InSN P S.filtration T N W (deepTuple P T N ξ₀ gen W c) :=
      (deepTuple_inSN0 hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init hW
        (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2).1
    have h31' : estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c)
        ≤ ENNReal.ofReal C₃ * errorSq P T N (deepTuple P T N ξ₀ gen W c) u := by
      have := h31 n m d hn hm hd Ω P S.filtration ξ₀ gen hH.measurable had hH.lipschitz N hN W
        hW _ hDS u hu
      rwa [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hC₃).ne' ENNReal.ofReal_ne_top,
        mul_comm] at this
    have hb := estimator_deep_le hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init hW
      (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2 hu hY0 hZb h31'
    refine hb.trans ?_
    have hK' : ENNReal.ofReal K
        = ENNReal.ofReal C₃ * (ENNReal.ofReal CE + 2) * (2 * (1 + ENNReal.ofReal C₁)) := by
      rw [hK_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add hCE.le (by norm_num), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (by norm_num) hC₁.le]
      simp
    rw [hK', mul_assoc, mul_assoc]
    gcongr
    calc 2 * q c + 2 * (meanSq P (fun ω => Y 0 ω - u.Y 0 ω)
          + ∑ i : Fin N, meanSq P (fun ω => zBar P S.filtration T N Z i ω - u.Z i ω)
            * ENNReal.ofReal (stepSize T N) + meanSq P (u.M (Fin.last N)))
        ≤ 2 * q c + 2 * (ENNReal.ofReal C₁ * A) := by gcongr
      _ ≤ 2 * q c + 2 * (ENNReal.ofReal C₁ * A) + (2 * A + 2 * ENNReal.ofReal C₁ * q c) :=
          le_self_add
      _ = 2 * (1 + ENNReal.ofReal C₁) * (A + q c) := by ring
  calc (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
        estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c))
      ≤ ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), ENNReal.ofReal K * (A + q c) :=
        iInf₂_mono hone
    _ = ENNReal.ofReal K * (A + ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), q c) := by
        have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
        rw [ENNReal.add_iInf, ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
        refine iInf_congr fun c => ?_
        rw [ENNReal.add_iInf, ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]

end MVFBSDE.Acceptance
