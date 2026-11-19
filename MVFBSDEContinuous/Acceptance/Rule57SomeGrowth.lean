/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57Lever

/-!
# Large weights at `t_1` put the maxima of (5.5) at `t_1`

For the hybrid scheme (5.3) of Section 5.1 (arXiv v3) with indicator functions on
`[x_min, x_max]`, fix weights `a` and square-integrable targets `U_k`, `R_k` (the solution
`(X, Y)` for the left side of (5.5), `(X^MS, η X^MS + ξ)` for the right side), and let `T_k(a')`
be the term `𝔼|U_k - X̂_k|² + 𝔼|R_k - Ŷ_k|²` for weights `a'` that differ from `a` only at the
time index `1`. With `V = ŷ'_1(X̂_1) - ŷ_1(X̂_1)`:

* `meanSq_V_le`: `𝔼V² ≤ 2 T_1(a') + 2 𝔼|R_1 - Ŷ_1(a)|²`;
* `termK_le_of_two_le`: for `k ≥ 2`, `T_k(a') ≤ 2 (1 + c_g²) (τ/c_α)² 𝔼V² + C_k` with `C_k`
  finite and independent of `a'`, since `X̂'_k - X̂_k = -(τ/c_α) V` up to a bounded error;
* `termK_le_one`: if `2 (1 + c_g²) (τ/c_α)² ≤ 1/8`, there is a finite `Θ` such that every such
  `a'` with `𝔼V² ≥ Θ` has all its terms at most `T_1(a')`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

/-! ### The indicator basis -/

lemma measurable_indicatorBasis_ind (xmin xmax : ℝ) (K : ℕ) (j : Fin K) :
    Measurable (indicatorBasis xmin xmax K j) := by
  unfold indicatorBasis
  split_ifs
  · exact measurable_const.indicator measurableSet_Iio
  · exact measurable_const.indicator measurableSet_Ici
  · exact measurable_const.indicator measurableSet_Ico

lemma indicatorBasis_mem_Icc (xmin xmax : ℝ) (K : ℕ) (j : Fin K) (x : ℝ) :
    0 ≤ indicatorBasis xmin xmax K j x ∧ indicatorBasis xmin xmax K j x ≤ 1 := by
  unfold indicatorBasis
  split_ifs <;> exact ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _,
    Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩

lemma measurable_weightField_ind (xmin xmax : ℝ) {K : ℕ} (a : Fin K → ℝ) :
    Measurable (weightField (indicatorBasis xmin xmax K) a) := by
  unfold weightField
  exact Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (measurable_indicatorBasis_ind xmin xmax K k)

lemma abs_weightField_ind_le (xmin xmax : ℝ) {K : ℕ} (a : Fin K → ℝ) (x : ℝ) :
    |weightField (indicatorBasis xmin xmax K) a x| ≤ ∑ k, |a k| := by
  unfold weightField
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  have h := indicatorBasis_mem_Icc xmin xmax K k x
  rw [abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (abs_nonneg _) h.2

/-- A bound of all the fields of the weights `a`. -/
def fieldBound {N K : ℕ} (a : Fin N → Fin K → ℝ) : ℝ := ∑ i, ∑ k, |a i k|

lemma fieldBound_nonneg {N K : ℕ} (a : Fin N → Fin K → ℝ) : 0 ≤ fieldBound a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_yh_le (xmin xmax : ℝ) {N K : ℕ} (a : Fin N → Fin K → ℝ) (i : Fin N) (x : ℝ) :
    |weightField (indicatorBasis xmin xmax K) (a i) x| ≤ fieldBound a :=
  (abs_weightField_ind_le xmin xmax (a i) x).trans (Finset.single_le_sum
    (f := fun i => ∑ k, |a i k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ i))

/-! ### Elementary bounds of second moments -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma meanSq_add_le_two (u v : Ω → ℝ) (hv : AEMeasurable v P) :
    meanSq P (fun ω => u ω + v ω) ≤ 2 * meanSq P u + 2 * meanSq P v := by
  have h := meanSq_add_weighted_le P u v hv one_pos
  norm_num at h
  exact h

lemma meanSq_le_of_abs_le {f : Ω → ℝ} {B : ℝ} (hf : ∀ ω, |f ω| ≤ B) :
    meanSq P f ≤ ENNReal.ofReal (B ^ 2) := by
  calc meanSq P f ≤ ∫⁻ _, ENNReal.ofReal (B ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [enorm_sq_eq_ofReal']
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf ω) 2
    _ = _ := by simp

omit [IsProbabilityMeasure P] in
lemma meanSq_const_mul (c : ℝ) (f : Ω → ℝ) :
    meanSq P (fun ω => c * f ω) = ENNReal.ofReal (c ^ 2) * meanSq P f := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [enorm_sq_eq_ofReal', enorm_sq_eq_ofReal', ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

omit [IsProbabilityMeasure P] in
lemma meanSq_neg (f : Ω → ℝ) : meanSq P (fun ω => -f ω) = meanSq P f := by
  simp [meanSq]

/-- The arithmetic behind `termK_le_one`. -/
lemma ennreal_le_of_growth {V T1 Tk C1 Ck c : ℝ≥0∞} (hc : c ≤ 1 / 8)
    (h1 : V ≤ 2 * T1 + 2 * C1) (hk : Tk ≤ c * V + Ck) (hV : 8 * (C1 + Ck) ≤ V)
    (hC1 : C1 ≠ ⊤) (hCk : Ck ≠ ⊤) : Tk ≤ T1 := by
  by_cases hT1 : T1 = ⊤
  · rw [hT1]; exact le_top
  have hVt : V ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h1
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hc
  have hTk : Tk ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hk
  lift V to NNReal using hVt
  lift T1 to NNReal using hT1
  lift Tk to NNReal using hTk
  lift C1 to NNReal using hC1
  lift Ck to NNReal using hCk
  lift c to NNReal using hct
  have hc' : (c : ℝ) ≤ 1 / 8 := by
    have : c ≤ 1 / 8 := by
      have h := hc
      rw [show (1 / 8 : ℝ≥0∞) = ((1 / 8 : NNReal) : ℝ≥0∞) by norm_num] at h
      exact_mod_cast h
    exact_mod_cast this
  have h1' : (V : ℝ) ≤ 2 * T1 + 2 * C1 := by exact_mod_cast h1
  have hk' : (Tk : ℝ) ≤ c * V + Ck := by exact_mod_cast hk
  have hV' : 8 * ((C1 : ℝ) + Ck) ≤ V := by exact_mod_cast hV
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hV0 : (0 : ℝ) ≤ V := V.2
  have : (Tk : ℝ) ≤ T1 := by nlinarith
  exact_mod_cast this

/-! ### The terms of (5.5) under a change of the weights at `t_1` -/

section Terms

variable (cα s x0 cg T xmin xmax : ℝ) {N K : ℕ} (w : Fin (N + 1) → Ω → ℝ)

/-- The decoupling fields `ŷ_i = a_i^* γ` of the indicator basis on `[x_min, x_max]`. -/
def yhOf (a : Fin N → Fin K → ℝ) : Fin N → ℝ → ℝ :=
  fun i => weightField (indicatorBasis xmin xmax K) (a i)

variable (P) in
/-- The term `𝔼|U_k - X̂_k|² + 𝔼|R_k - Ŷ_k|²` of the hybrid scheme with weights `a`. -/
def termK (U R : Fin (N + 1) → Ω → ℝ) (a : Fin N → Fin K → ℝ) (k : Fin (N + 1)) : ℝ≥0∞ :=
  meanSq P (fun ω => U k ω - hybridX cα s x0 T N (yhOf xmin xmax a) w k ω)
    + meanSq P (fun ω => R k ω - hybridY cα s x0 cg T N (yhOf xmin xmax a) w k ω)

/-- The change `V = ŷ'_1(X̂_1) - ŷ_1(X̂_1)` of the field at `t_1`. -/
def changeV (a a' : Fin N → Fin K → ℝ) (i₁ : Fin N) (ω : Ω) : ℝ :=
  yhOf xmin xmax a' i₁ (hybridX cα s x0 T N (yhOf xmin xmax a) w i₁.castSucc ω)
    - yhOf xmin xmax a i₁ (hybridX cα s x0 T N (yhOf xmin xmax a) w i₁.castSucc ω)

variable {cα s x0 cg T xmin xmax w}

lemma measurable_yhOf (a : Fin N → Fin K → ℝ) (i : Fin N) : Measurable (yhOf xmin xmax a i) :=
  measurable_weightField_ind xmin xmax (a i)

omit [MeasurableSpace Ω] in
lemma hybridX_agree {a a' : Fin N → Fin K → ℝ} {i₁ : Fin N} (hagree : ∀ j, j ≠ i₁ → a' j = a j)
    (k : Fin (N + 1)) (hk : (k : ℕ) ≤ i₁) :
    hybridX cα s x0 T N (yhOf xmin xmax a') w k = hybridX cα s x0 T N (yhOf xmin xmax a) w k :=
  hybridX_congr w k fun j hj => by
    have : j ≠ i₁ := fun h => by subst h; omega
    simp only [yhOf, hagree j this]

omit [MeasurableSpace Ω] in
/-- `X̂'_{m+2} - X̂_{m+2} = -(τ/c_α) V` up to `m · 2F |τ/c_α|`. -/
lemma hybridX_diff {a a' : Fin N → Fin K → ℝ} {i₁ : Fin N} (hi₁ : (i₁ : ℕ) = 1)
    (hagree : ∀ j, j ≠ i₁ → a' j = a j) (ω : Ω) :
    ∀ m : ℕ, ∀ hm : m + 2 ≤ N,
      |hybridX cα s x0 T N (yhOf xmin xmax a') w ⟨m + 2, by omega⟩ ω
        - hybridX cα s x0 T N (yhOf xmin xmax a) w ⟨m + 2, by omega⟩ ω
        + stepSize T N / cα * changeV cα s x0 T xmin xmax w a a' i₁ ω|
        ≤ m * (2 * fieldBound a * |stepSize T N / cα|) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have e : (⟨0 + 2, by omega⟩ : Fin (N + 1)) = i₁.succ := Fin.ext (by simp [hi₁])
    rw [e, hybridX_succ', hybridX_succ',
      hybridX_agree hagree i₁.castSucc (by simp)]
    simp only [changeV]
    refine le_of_eq ?_
    simp only [Nat.cast_zero, zero_mul]
    rw [abs_eq_zero]
    ring
  | succ m ih =>
    intro hm
    have e : (⟨m + 1 + 2, by omega⟩ : Fin (N + 1)) = (⟨m + 2, by omega⟩ : Fin N).succ :=
      Fin.ext (by simp)
    have ec : (⟨m + 2, by omega⟩ : Fin N).castSucc = (⟨m + 2, by omega⟩ : Fin (N + 1)) :=
      Fin.ext (by simp)
    have hj : (⟨m + 2, by omega⟩ : Fin N) ≠ i₁ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hy : yhOf xmin xmax a' ⟨m + 2, by omega⟩ = yhOf xmin xmax a ⟨m + 2, by omega⟩ := by
      simp only [yhOf, hagree _ hj]
    rw [e, hybridX_succ', hybridX_succ', ec, hy]
    have ih' := ih (by omega)
    set A := hybridX cα s x0 T N (yhOf xmin xmax a') w ⟨m + 2, by omega⟩ ω
    set B := hybridX cα s x0 T N (yhOf xmin xmax a) w ⟨m + 2, by omega⟩ ω
    set F := fieldBound a
    have hyb : |yhOf xmin xmax a ⟨m + 2, by omega⟩ A - yhOf xmin xmax a ⟨m + 2, by omega⟩ B|
        ≤ 2 * F := by
      have h1 := abs_yh_le xmin xmax a ⟨m + 2, by omega⟩ A
      have h2 := abs_yh_le xmin xmax a ⟨m + 2, by omega⟩ B
      simp only [yhOf] at h1 h2 ⊢
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * F := by linarith
    have e2 : A - 1 / cα * yhOf xmin xmax a ⟨m + 2, by omega⟩ A * stepSize T N
          + s * (w (⟨m + 2, by omega⟩ : Fin N).succ ω - w (⟨m + 2, by omega⟩ : Fin (N + 1)) ω)
        - (B - 1 / cα * yhOf xmin xmax a ⟨m + 2, by omega⟩ B * stepSize T N
          + s * (w (⟨m + 2, by omega⟩ : Fin N).succ ω - w (⟨m + 2, by omega⟩ : Fin (N + 1)) ω))
        + stepSize T N / cα * changeV cα s x0 T xmin xmax w a a' i₁ ω
        = (A - B + stepSize T N / cα * changeV cα s x0 T xmin xmax w a a' i₁ ω)
          - stepSize T N / cα * (yhOf xmin xmax a ⟨m + 2, by omega⟩ A
            - yhOf xmin xmax a ⟨m + 2, by omega⟩ B) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h3 : |stepSize T N / cα| * |yhOf xmin xmax a ⟨m + 2, by omega⟩ A
        - yhOf xmin xmax a ⟨m + 2, by omega⟩ B| ≤ |stepSize T N / cα| * (2 * F) :=
      mul_le_mul_of_nonneg_left hyb (abs_nonneg _)
    push_cast
    nlinarith

omit [MeasurableSpace Ω] in
lemma hybridY_castSucc (yh : Fin N → ℝ → ℝ) (i : Fin N) (ω : Ω) :
    hybridY cα s x0 cg T N yh w i.castSucc ω = yh i (hybridX cα s x0 T N yh w i.castSucc ω) := by
  simp [hybridY]

omit [MeasurableSpace Ω] in
lemma hybridY_last (yh : Fin N → ℝ → ℝ) (ω : Ω) :
    hybridY cα s x0 cg T N yh w (Fin.last N) ω = cg * hybridX cα s x0 T N yh w (Fin.last N) ω := by
  simp [hybridY]

omit [IsProbabilityMeasure P] in
lemma measurable_changeV (hw : ∀ i, Measurable (w i)) (a a' : Fin N → Fin K → ℝ) (i₁ : Fin N) :
    Measurable (changeV cα s x0 T xmin xmax w a a' i₁) := by
  have hX := measurable_hybridX (cα := cα) (s := s) (x0 := x0) (T := T)
    (measurable_yhOf (xmin := xmin) (xmax := xmax) a) hw i₁.castSucc
  exact ((measurable_yhOf a' i₁).comp hX).sub ((measurable_yhOf a i₁).comp hX)

omit [IsProbabilityMeasure P] in
/-- `𝔼V² ≤ 2 𝔼|R_1 - Ŷ_1(a)|² + 2 T_1(a')`. -/
lemma meanSq_V_le (U R : Fin (N + 1) → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    {a a' : Fin N → Fin K → ℝ} {i₁ : Fin N} (hagree : ∀ j, j ≠ i₁ → a' j = a j)
    (hR : Measurable (R i₁.castSucc)) :
    meanSq P (changeV cα s x0 T xmin xmax w a a' i₁)
      ≤ 2 * meanSq P (fun ω => R i₁.castSucc ω
          - hybridY cα s x0 cg T N (yhOf xmin xmax a) w i₁.castSucc ω)
        + 2 * termK P cα s x0 cg T xmin xmax w U R a' i₁.castSucc := by
  have hXa := hybridX_agree (cα := cα) (s := s) (x0 := x0) (T := T) (w := w)
    (xmin := xmin) (xmax := xmax) hagree
    i₁.castSucc (by simp)
  have hX := measurable_hybridX (cα := cα) (s := s) (x0 := x0) (T := T)
    (measurable_yhOf (xmin := xmin) (xmax := xmax) a) hw i₁.castSucc
  have e : changeV cα s x0 T xmin xmax w a a' i₁ = fun ω =>
      (R i₁.castSucc ω - hybridY cα s x0 cg T N (yhOf xmin xmax a) w i₁.castSucc ω)
        + -(R i₁.castSucc ω - hybridY cα s x0 cg T N (yhOf xmin xmax a') w i₁.castSucc ω) := by
    funext ω
    simp only [changeV, hybridY_castSucc, hXa]
    ring
  rw [e]
  refine (meanSq_add_le_two _ (fun ω => -(R i₁.castSucc ω
      - hybridY cα s x0 cg T N (yhOf xmin xmax a') w i₁.castSucc ω)) ?_).trans ?_
  · refine (hR.sub ?_).neg.aemeasurable
    rw [show hybridY cα s x0 cg T N (yhOf xmin xmax a') w i₁.castSucc
        = fun ω => yhOf xmin xmax a' i₁ (hybridX cα s x0 T N (yhOf xmin xmax a) w
          i₁.castSucc ω) from funext fun ω => by rw [hybridY_castSucc, hXa]]
    exact (measurable_yhOf a' i₁).comp hX
  · rw [meanSq_neg]
    gcongr
    exact le_add_self

/-- For `k ≥ 2`, `T_k(a') ≤ 2 (1 + c_g²) (τ/c_α)² 𝔼V² + C_k` with `C_k` finite and independent
of `a'`. -/
lemma termK_le_of_two_le (U R : Fin (N + 1) → Ω → ℝ) (hU2 : ∀ k, MemLp (U k) 2 P)
    (hR2 : ∀ k, MemLp (R k) 2 P)
    (hw : ∀ i, Measurable (w i)) (hw2 : ∀ i, MemLp (w i) 2 P) (a : Fin N → Fin K → ℝ)
    {i₁ : Fin N} (hi₁ : (i₁ : ℕ) = 1) (k : Fin (N + 1)) (hk : 2 ≤ (k : ℕ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a' : Fin N → Fin K → ℝ, (∀ j, j ≠ i₁ → a' j = a j) →
      termK P cα s x0 cg T xmin xmax w U R a' k
        ≤ 2 * (1 + ENNReal.ofReal (cg ^ 2)) * ENNReal.ofReal ((stepSize T N / cα) ^ 2)
            * meanSq P (changeV cα s x0 T xmin xmax w a a' i₁) + C := by
  obtain ⟨kv, hkv⟩ := k
  obtain ⟨m, rfl⟩ : ∃ m, kv = m + 2 := ⟨kv - 2, by simp at hk; omega⟩
  have hmN : m + 2 ≤ N := by omega
  set τc := stepSize T N / cα
  set F := fieldBound a
  set Rb := m * (2 * F * |τc|)
  set Xa := hybridX cα s x0 T N (yhOf xmin xmax a) w
  have hXam : ∀ i, Measurable (Xa i) := measurable_hybridX (measurable_yhOf a) hw
  have hXa2 : ∀ i, MemLp (Xa i) 2 P :=
    memLp_hybridX (abs_yh_le xmin xmax a) (measurable_yhOf a) hw hw2
  set kk : Fin (N + 1) := ⟨m + 2, by omega⟩
  let mU := meanSq P (fun ω => U kk ω - Xa kk ω)
  let mR := meanSq P (R kk)
  let mRc := meanSq P (fun ω => R kk ω - cg * Xa kk ω)
  have hfin : ∀ {f : Ω → ℝ}, MemLp f 2 P → meanSq P f ≠ ⊤ := fun hf => meanSq_ne_top_of_memLp hf
  refine ⟨2 * (2 * mU + 2 * ENNReal.ofReal (Rb ^ 2))
    + (2 * mR + 2 * ENNReal.ofReal (F ^ 2)
      + 2 * (2 * mRc + 2 * ENNReal.ofReal ((|cg| * Rb) ^ 2))), ?_, fun a' hagree => ?_⟩
  · have h1 : mU ≠ ⊤ := hfin ((hU2 kk).sub (hXa2 kk))
    have h2 : mR ≠ ⊤ := hfin (hR2 kk)
    have h3 : mRc ≠ ⊤ := hfin ((hR2 kk).sub ((hXa2 kk).const_mul cg))
    finiteness
  set V := changeV cα s x0 T xmin xmax w a a' i₁
  have hVm : Measurable V := measurable_changeV hw a a' i₁
  set Xb := hybridX cα s x0 T N (yhOf xmin xmax a') w
  have hXbm : ∀ i, Measurable (Xb i) := measurable_hybridX (measurable_yhOf a') hw
  let ρ : Ω → ℝ := fun ω => Xb kk ω - Xa kk ω + τc * V ω
  have hρm : Measurable ρ := (((hXbm kk).sub (hXam kk)).add (measurable_const.mul hVm))
  have hρ : ∀ ω, |ρ ω| ≤ Rb := fun ω => by
    have := hybridX_diff (cα := cα) (s := s) (x0 := x0) (T := T) (xmin := xmin) (xmax := xmax)
      (w := w) hi₁ hagree ω m hmN
    simpa [ρ, Rb, F, τc, Xa, Xb, kk] using this
  -- the forward part
  have hX : meanSq P (fun ω => U kk ω - Xb kk ω)
      ≤ 2 * ENNReal.ofReal (τc ^ 2) * meanSq P V
        + 2 * (2 * mU + 2 * ENNReal.ofReal (Rb ^ 2)) := by
    have e : (fun ω => U kk ω - Xb kk ω)
        = fun ω => (U kk ω - Xa kk ω + -ρ ω) + τc * V ω := by funext ω; simp only [ρ]; ring
    rw [e]
    refine (meanSq_add_le_two _ (fun ω => τc * V ω)
      (measurable_const.mul hVm).aemeasurable).trans ?_
    rw [meanSq_const_mul]
    have h1 : meanSq P (fun ω => U kk ω - Xa kk ω + -ρ ω)
        ≤ 2 * mU + 2 * ENNReal.ofReal (Rb ^ 2) := by
      refine (meanSq_add_le_two _ (fun ω => -ρ ω) hρm.neg.aemeasurable).trans ?_
      rw [meanSq_neg]
      gcongr
      exact meanSq_le_of_abs_le hρ
    calc 2 * meanSq P (fun ω => U kk ω - Xa kk ω + -ρ ω) + 2 * (ENNReal.ofReal (τc ^ 2)
          * meanSq P V) ≤ 2 * (2 * mU + 2 * ENNReal.ofReal (Rb ^ 2))
            + 2 * (ENNReal.ofReal (τc ^ 2) * meanSq P V) := by gcongr
      _ = _ := by ring
  -- the backward part
  have hY : meanSq P (fun ω => R kk ω - hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω)
      ≤ 2 * ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (τc ^ 2) * meanSq P V
        + (2 * mR + 2 * ENNReal.ofReal (F ^ 2)
          + 2 * (2 * mRc + 2 * ENNReal.ofReal ((|cg| * Rb) ^ 2))) := by
    rcases lt_or_eq_of_le hmN with hlt | heq
    · -- `k < N`: the field is bounded
      have ekk : kk = (⟨m + 2, hlt⟩ : Fin N).castSucc := Fin.ext rfl
      have hj : (⟨m + 2, hlt⟩ : Fin N) ≠ i₁ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hb : ∀ ω, |-(hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω)| ≤ F := fun ω => by
        rw [abs_neg, ekk, hybridY_castSucc]
        simp only [yhOf, hagree _ hj]
        exact abs_yh_le xmin xmax a _ _
      have hYm : Measurable fun ω => hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω := by
        have : (fun ω => hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω)
            = fun ω => yhOf xmin xmax a' ⟨m + 2, hlt⟩ (Xb kk ω) := by
          funext ω; rw [ekk, hybridY_castSucc]
        rw [this]; exact (measurable_yhOf a' _).comp (hXbm kk)
      have e : (fun ω => R kk ω - hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω)
          = fun ω => R kk ω + -(hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω) := by
        funext ω; ring
      rw [e]
      refine (meanSq_add_le_two _ (fun ω => -(hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω))
        hYm.neg.aemeasurable).trans ?_
      calc 2 * mR + 2 * meanSq P (fun ω => -(hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω))
          ≤ 2 * mR + 2 * ENNReal.ofReal (F ^ 2) := by
            gcongr; exact meanSq_le_of_abs_le hb
        _ ≤ _ := le_add_left (le_self_add)
    · -- `k = N`: `Ŷ_N = c_g X̂_N`
      have ekk : kk = Fin.last N := Fin.ext heq
      have e : (fun ω => R kk ω - hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω)
          = fun ω => (R kk ω - cg * Xa kk ω + -(cg * ρ ω)) + cg * τc * V ω := by
        funext ω; rw [ekk, hybridY_last]; simp only [ρ, ← ekk]; ring
      rw [e]
      refine (meanSq_add_le_two _ (fun ω => cg * τc * V ω)
        (measurable_const.mul hVm).aemeasurable).trans ?_
      rw [meanSq_const_mul]
      have h1 : meanSq P (fun ω => R kk ω - cg * Xa kk ω + -(cg * ρ ω))
          ≤ 2 * mRc + 2 * ENNReal.ofReal ((|cg| * Rb) ^ 2) := by
        refine (meanSq_add_le_two _ (fun ω => -(cg * ρ ω))
          (measurable_const.mul hρm).neg.aemeasurable).trans ?_
        rw [meanSq_neg]
        gcongr
        refine meanSq_le_of_abs_le fun ω => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hρ ω) (abs_nonneg _)
      have hc2 : ENNReal.ofReal ((cg * τc) ^ 2)
          = ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (τc ^ 2) := by
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [hc2]
      calc 2 * meanSq P (fun ω => R kk ω - cg * Xa kk ω + -(cg * ρ ω))
            + 2 * (ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (τc ^ 2) * meanSq P V)
          ≤ 2 * (2 * mRc + 2 * ENNReal.ofReal ((|cg| * Rb) ^ 2))
            + 2 * (ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (τc ^ 2) * meanSq P V) := by gcongr
        _ = 2 * ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (τc ^ 2) * meanSq P V
            + 2 * (2 * mRc + 2 * ENNReal.ofReal ((|cg| * Rb) ^ 2)) := by ring
        _ ≤ _ := by gcongr; exact le_add_self
  calc termK P cα s x0 cg T xmin xmax w U R a' kk
      = meanSq P (fun ω => U kk ω - Xb kk ω)
        + meanSq P (fun ω => R kk ω - hybridY cα s x0 cg T N (yhOf xmin xmax a') w kk ω) := rfl
    _ ≤ (2 * ENNReal.ofReal (τc ^ 2) * meanSq P V + 2 * (2 * mU + 2 * ENNReal.ofReal (Rb ^ 2)))
        + (2 * ENNReal.ofReal (cg ^ 2) * ENNReal.ofReal (τc ^ 2) * meanSq P V
          + (2 * mR + 2 * ENNReal.ofReal (F ^ 2)
            + 2 * (2 * mRc + 2 * ENNReal.ofReal ((|cg| * Rb) ^ 2)))) := add_le_add hX hY
    _ = _ := by ring

lemma memLp_hybridY (hw : ∀ i, Measurable (w i)) (hw2 : ∀ i, MemLp (w i) 2 P)
    (a : Fin N → Fin K → ℝ) (k : Fin (N + 1)) :
    MemLp (hybridY cα s x0 cg T N (yhOf xmin xmax a) w k) 2 P := by
  have hXa2 : ∀ i, MemLp (hybridX cα s x0 T N (yhOf xmin xmax a) w i) 2 P :=
    memLp_hybridX (abs_yh_le xmin xmax a) (measurable_yhOf a) hw hw2
  have hXam : ∀ i, Measurable (hybridX cα s x0 T N (yhOf xmin xmax a) w i) :=
    measurable_hybridX (measurable_yhOf a) hw
  cases k using Fin.lastCases with
  | last =>
    rw [show hybridY cα s x0 cg T N (yhOf xmin xmax a) w (Fin.last N)
      = fun ω => cg * hybridX cα s x0 T N (yhOf xmin xmax a) w (Fin.last N) ω from
        funext (hybridY_last _)]
    exact (hXa2 _).const_mul cg
  | cast j =>
    rw [show hybridY cα s x0 cg T N (yhOf xmin xmax a) w j.castSucc
      = fun ω => yhOf xmin xmax a j (hybridX cα s x0 T N (yhOf xmin xmax a) w j.castSucc ω) from
        funext (hybridY_castSucc _ j)]
    exact MemLp.of_bound ((measurable_yhOf a j).comp (hXam _)).aestronglyMeasurable
      (fieldBound a) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_yh_le xmin xmax a j _)

lemma termK_ne_top (U R : Fin (N + 1) → Ω → ℝ) (hU2 : ∀ k, MemLp (U k) 2 P)
    (hR2 : ∀ k, MemLp (R k) 2 P) (hw : ∀ i, Measurable (w i)) (hw2 : ∀ i, MemLp (w i) 2 P)
    (a : Fin N → Fin K → ℝ) (k : Fin (N + 1)) :
    termK P cα s x0 cg T xmin xmax w U R a k ≠ ⊤ := by
  have hXa2 : ∀ i, MemLp (hybridX cα s x0 T N (yhOf xmin xmax a) w i) 2 P :=
    memLp_hybridX (abs_yh_le xmin xmax a) (measurable_yhOf a) hw hw2
  unfold termK
  exact ENNReal.add_ne_top.2 ⟨meanSq_ne_top_of_memLp ((hU2 k).sub (hXa2 k)),
    meanSq_ne_top_of_memLp ((hR2 k).sub (memLp_hybridY hw hw2 a k))⟩

/-- If `2 (1 + c_g²) (τ/c_α)² ≤ 1/8`, there is a finite `Θ` such that all the terms of weights
`a'` differing from `a` only at the time index `1` with `𝔼V² ≥ Θ` are at most the term at
`t_1`. -/
theorem termK_le_one (U R : Fin (N + 1) → Ω → ℝ) (hR : ∀ k, Measurable (R k))
    (hU2 : ∀ k, MemLp (U k) 2 P) (hR2 : ∀ k, MemLp (R k) 2 P)
    (hw : ∀ i, Measurable (w i)) (hw2 : ∀ i, MemLp (w i) 2 P) (a : Fin N → Fin K → ℝ)
    {i₁ : Fin N} (hi₁ : (i₁ : ℕ) = 1)
    (hc : 2 * (1 + ENNReal.ofReal (cg ^ 2)) * ENNReal.ofReal ((stepSize T N / cα) ^ 2) ≤ 1 / 8) :
    ∃ Θ : ℝ≥0∞, Θ ≠ ⊤ ∧ ∀ a' : Fin N → Fin K → ℝ, (∀ j, j ≠ i₁ → a' j = a j) →
      Θ ≤ meanSq P (changeV cα s x0 T xmin xmax w a a' i₁) →
      ∀ k, termK P cα s x0 cg T xmin xmax w U R a' k
        ≤ termK P cα s x0 cg T xmin xmax w U R a' i₁.castSucc := by
  have hN : 0 < N := by have := i₁.2; omega
  have hXam : Measurable (hybridX cα s x0 T N (yhOf xmin xmax a) w i₁.castSucc) :=
    measurable_hybridX (measurable_yhOf a) hw _
  set C1 := meanSq P (fun ω => R i₁.castSucc ω
    - hybridY cα s x0 cg T N (yhOf xmin xmax a) w i₁.castSucc ω)
  have hC1 : C1 ≠ ⊤ := meanSq_ne_top_of_memLp ((hR2 _).sub (memLp_hybridY hw hw2 a _))
  set T0 := termK P cα s x0 cg T xmin xmax w U R a 0
  have hT0 : T0 ≠ ⊤ := termK_ne_top U R hU2 hR2 hw hw2 a 0
  have hex : ∀ k : Fin (N + 1), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (2 ≤ (k : ℕ) → ∀ a' : Fin N → Fin K → ℝ,
      (∀ j, j ≠ i₁ → a' j = a j) → termK P cα s x0 cg T xmin xmax w U R a' k
        ≤ 2 * (1 + ENNReal.ofReal (cg ^ 2)) * ENNReal.ofReal ((stepSize T N / cα) ^ 2)
          * meanSq P (changeV cα s x0 T xmin xmax w a a' i₁) + C) := by
    intro k
    by_cases hk : 2 ≤ (k : ℕ)
    · obtain ⟨C, hC, h⟩ := termK_le_of_two_le U R hU2 hR2 hw hw2 a hi₁ k hk
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, ENNReal.zero_ne_top, fun h => absurd h hk⟩
  choose Ck hCk hCkb using hex
  have hsum : (∑ k, Ck k) ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => hCk k
  refine ⟨8 * (C1 + (T0 + ∑ k, Ck k)), by finiteness, fun a' hagree hΘ k => ?_⟩
  have h1 : meanSq P (changeV cα s x0 T xmin xmax w a a' i₁)
      ≤ 2 * termK P cα s x0 cg T xmin xmax w U R a' i₁.castSucc + 2 * C1 := by
    rw [add_comm]; exact meanSq_V_le U R hw hagree (hR _)
  rcases Nat.lt_or_ge (k : ℕ) 2 with hk | hk
  · rcases Nat.lt_or_ge (k : ℕ) 1 with hk1 | hk1
    · -- `k = 0`
      have hk0 : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hk0
      have h0 : termK P cα s x0 cg T xmin xmax w U R a' 0 = T0 := by
        have hj : (⟨0, hN⟩ : Fin N) ≠ i₁ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have e0 : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := Fin.ext rfl
        have hX0 := hybridX_agree (cα := cα) (s := s) (x0 := x0) (T := T) (w := w)
          (xmin := xmin) (xmax := xmax) hagree 0 (by simp)
        simp only [T0, termK]
        rw [hX0, e0, funext (hybridY_castSucc (cg := cg) (yhOf xmin xmax a') _),
          funext (hybridY_castSucc (cg := cg) (yhOf xmin xmax a) _), ← e0, hX0]
        simp only [yhOf, hagree _ hj]
      refine ennreal_le_of_growth (c := 0) (Ck := T0) (by simp) h1 (by rw [h0]; simp) ?_ hC1 hT0
      refine le_trans ?_ hΘ
      gcongr
      exact le_self_add
    · -- `k = 1`
      have : k = i₁.castSucc := Fin.ext (by simp [hi₁]; omega)
      rw [this]
  · refine ennreal_le_of_growth hc h1 (hCkb k hk a' hagree) (le_trans ?_ hΘ) hC1 (hCk k)
    gcongr
    exact le_add_left (Finset.single_le_sum (f := Ck) (fun _ _ => bot_le)
      (Finset.mem_univ k))

end Terms

end MVFBSDE.Acceptance
