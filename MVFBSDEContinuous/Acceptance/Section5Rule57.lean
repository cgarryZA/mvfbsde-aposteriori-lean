/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5Rule57
import MVFBSDEContinuous.Acceptance.Section5Strong

/-!
# The rate of (5.5) under the rule (5.7) from a rate of the output's own error

A reduction of the three readings `PaperSpec.lq_true_error_output_57`,
`PaperSpec.lq_true_error_output_57_prob` and `PaperSpec.lq_true_error_output_57_unif` of (5.5)
(arXiv v3, lines 3478–3492) under the rule (5.7), for `c_g ≥ 0`, to a rate `O(N^{-2})` of the
true squared error of the outputs themselves, in the same probabilistic sense.

* `lqRefErr_le_two_mul`: the right side of (5.5) is at most twice the left side plus twice the
  squared strong error `(κ/N)²` of the Euler reference.
* `lqRateBound_of_trueErr_le`: for a solution of (5.1) with `c_g ≥ 0` there is a function `D`
  such that every numerical solution of the class (5.3) on `π_N` whose true squared error is at
  most `C/N²` has the two sides of (5.5) within `D(C)/N²`; it combines the corrected remainder
  `lq_true_error_relative` with `lqRefErr_le_two_mul`.
* `OutputErrorRate57`, `OutputErrorRate57Prob`, `OutputErrorRate57Unif`: the rate
  `O(N^{-2})` of the true squared error of the outputs under (5.7), in the three senses.
* `output_57_of_errorRate`, `output_57_prob_of_errorRate`, `output_57_unif_of_errorRate`: the
  three readings of (5.5), for `c_g ≥ 0`, from the corresponding rate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The deterministic reduction -/

/-- The right side of (5.5) is at most twice its left side plus `2 (κ/N)²`, where `(κ/N)²`
bounds the squared distance of the exact pair from the Euler reference on the grid. -/
lemma lqRefErr_le_two_mul {x0 T cα s cx h cg : ℝ} (hT : 0 < T) (S : BrownianSetting P 1)
    {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) {κ : ℝ}
    (hbound : ∀ N : ℕ, 1 ≤ N → ∀ i : Fin (N + 1),
      meanSq P (fun ω => X (gridTime T N i) ω 0
          - lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N
            (fun i ω => S.gridW T N i ω 0) i ω)
        + meanSq P (fun ω => Y (gridTime T N i) ω 0
          - (lqEta cα cx cg T (gridTime T N i) * lqXMS cα s x0 cx h cg T
              (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0) i ω
            + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N i)))
        ≤ ENNReal.ofReal ((κ / N) ^ 2))
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ) :
    lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b
      ≤ 2 * lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b
        + ENNReal.ofReal (2 * (κ / N) ^ 2) := by
  set w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0 with hwdef
  set yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
  set zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (b i)
  set Xh := hybridX cα s x0 T N yh w
  set Yh := hybridY cα s x0 cg T N yh w
  set Zh := hybridZ cα s x0 T N yh zh w
  set m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
  set XMS := lqXMS cα s x0 cx h cg T m N w
  have hw : ∀ i, Measurable (w i) := fun i => (S.motion.W 0).measurable_eval _
  have hXMS : ∀ i, Measurable (XMS i) := measurable_lqXMS cα s x0 cx h cg T m N hw
  have hti : ∀ i : Fin (N + 1), gridTime T N i ∈ Set.Icc 0 T := fun i =>
    MVFBSDE.gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 i.2)
  have hX0 : ∀ i : Fin (N + 1), Measurable fun ω => X (gridTime T N i) ω 0 := fun i => by
    have hm := ((hsol.X_mem.adapted _ (hti i)).mono (S.filtration.le _)).measurable
    exact ((WithLp.measurable_ofLp 2 _).comp hm).eval
  have hY0 : ∀ i : Fin (N + 1), Measurable fun ω => Y (gridTime T N i) ω 0 := fun i => by
    have hm := ((hsol.Y_mem.adapted _ (hti i)).mono (S.filtration.le _)).measurable
    exact ((WithLp.measurable_ofLp 2 _).comp hm).eval
  set η : Fin (N + 1) → ℝ := fun i => lqEta cα cx cg T (gridTime T N i) with hη
  set ξ : Fin (N + 1) → ℝ := fun i => lqXi cα cx h cg T m (gridTime T N i) with hξ
  set A : Fin (N + 1) → ℝ≥0∞ := fun i =>
    meanSq P (fun ω => X (gridTime T N i) ω - oneVec (Xh i ω))
      + meanSq P (fun ω => Y (gridTime T N i) ω - oneVec (Yh i ω)) with hA
  set B : Fin (N + 1) → ℝ≥0∞ := fun i => meanSq P (fun ω => XMS i ω - Xh i ω)
      + meanSq P (fun ω => η i * XMS i ω + ξ i - Yh i ω) with hB
  set E : Fin (N + 1) → ℝ≥0∞ := fun i =>
    meanSq P (fun ω => X (gridTime T N i) ω 0 - XMS i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω 0 - (η i * XMS i ω + ξ i)) with hE
  set Sz : ℝ≥0∞ := ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i) - Zh i ω)
      * ENNReal.ofReal (stepSize T N) with hSz
  have hE_le : ∀ i, E i ≤ ENNReal.ofReal ((κ / N) ^ 2) := fun i => hbound N hN i
  have hB_eq : ∀ i, B i = meanSq P (fun ω => (X (gridTime T N i) ω 0 - Xh i ω)
        + -(X (gridTime T N i) ω 0 - XMS i ω))
      + meanSq P (fun ω => (Y (gridTime T N i) ω 0 - Yh i ω)
        + -(Y (gridTime T N i) ω 0 - (η i * XMS i ω + ξ i))) := fun i => by
    simp only [hB]
    congr 1 <;> congr 1 <;> funext ω <;> ring
  have hA_real : ∀ i, A i = meanSq P (fun ω => X (gridTime T N i) ω 0 - Xh i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω 0 - Yh i ω) := fun i => by
    simp only [hA, meanSq, enorm_vec_sub_oneVec]
  have hba : ∀ i, B i ≤ 2 * A i + 2 * E i := fun i => by
    rw [hB_eq i, hA_real i]
    have h := meanSq_add_two_weighted_le P (fun ω => X (gridTime T N i) ω 0 - Xh i ω)
      (fun ω => -(X (gridTime T N i) ω 0 - XMS i ω))
      (fun ω => Y (gridTime T N i) ω 0 - Yh i ω)
      (fun ω => -(Y (gridTime T N i) ω 0 - (η i * XMS i ω + ξ i)))
      ((hX0 i).sub (hXMS i)).neg.aemeasurable
      ((hY0 i).sub (((hXMS i).const_mul _).add_const _)).neg.aemeasurable one_pos
    rw [meanSq_neg', meanSq_neg'] at h
    have h2 : ENNReal.ofReal (1 + 1) = 2 := by norm_num
    have h3 : ENNReal.ofReal (1 + 1 / 1) = 2 := by norm_num
    rw [h2, h3] at h
    exact h
  have hZ : ∑ i : Fin N, meanSq P (fun ω => oneMat (s * lqEta cα cx cg T (gridTime T N i))
      - oneMat (Zh i ω)) * ENNReal.ofReal (stepSize T N) = Sz := by
    rw [hSz]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [meanSq]
    congr 1
    funext ω
    rw [show oneMat (s * lqEta cα cx cg T (gridTime T N i)) - oneMat (Zh i ω)
      = oneMat (s * lqEta cα cx cg T (gridTime T N i) - Zh i ω) by simp [oneMat, sub_smul],
      enorm_oneMat]
  have hlhs : lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b = (⨆ i, A i) + Sz := by
    change errGridAt P T N X Y _ _ _ _ = _
    unfold errGridAt
    rw [hZ]
  have hrhs : lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b = (⨆ i, B i) + Sz := rfl
  have hsup : (⨆ i, B i) ≤ 2 * (⨆ i, A i) + ENNReal.ofReal (2 * (κ / N) ^ 2) := by
    refine iSup_le fun i => (hba i).trans ?_
    have h2 : ENNReal.ofReal (2 * (κ / N) ^ 2) = 2 * ENNReal.ofReal ((κ / N) ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [h2]
    gcongr
    · exact le_iSup A i
    · exact hE_le i
  rw [hlhs, hrhs]
  calc (⨆ i, B i) + Sz ≤ 2 * (⨆ i, A i) + ENNReal.ofReal (2 * (κ / N) ^ 2) + 2 * Sz := by
        gcongr
        calc Sz = 1 * Sz := (one_mul _).symm
          _ ≤ 2 * Sz := by gcongr; norm_num
    _ = 2 * ((⨆ i, A i) + Sz) + ENNReal.ofReal (2 * (κ / N) ^ 2) := by ring

/-- For a solution of (5.1) with `c_g ≥ 0` there is a function `D` such that every numerical
solution of the class (5.3) on `π_N`, `N ≥ 1`, with `K ≥ 3` indicator functions, whose true
squared error is at most `C/N²`, `C ≥ 0`, has the two sides of (5.5) within `D(C)/N²`. -/
theorem lqRateBound_of_trueErr_le {x0 T cα s cx h cg : ℝ} (hx0 : 0 < x0) (hT : 0 < T)
    (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx) (hh : 0 < h) (hcg : 0 ≤ cg)
    (S : BrownianSetting P 1) {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) :
    ∃ D : ℝ → ℝ, ∀ N : ℕ, 1 ≤ N → ∀ K : ℕ, 3 ≤ K → ∀ (xmin xmax : ℝ)
      (a b : Fin N → Fin K → ℝ) (C : ℝ), 0 ≤ C →
      lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b ≤ ENNReal.ofReal (C / (N : ℝ) ^ 2) →
      LqRateBound x0 T cα s cx h cg S X Y N K xmin xmax a b (D C) := by
  obtain ⟨C1, hC1⟩ := lq_true_error_relative x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S
    X Y Z hsol
  obtain ⟨κ, -, hbound⟩ := lqStrongBound_of_decouple hT hcα hcx hh hcg hsol
    (lq_decouple_nonneg_cg x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S X Y Z hsol)
  refine ⟨fun C => max C1 0 * (√(2 * C + 2 * κ ^ 2) + 1), ?_⟩
  intro N hN K hK xmin xmax a b C hC hlhs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- the family equal to `a`, `b` at `N`
  set a' : ∀ N' : ℕ, Fin N' → Fin K → ℝ := fun N' i k =>
    if hNN : N' = N then a (Fin.cast hNN i) k else 0 with ha'def
  set b' : ∀ N' : ℕ, Fin N' → Fin K → ℝ := fun N' i k =>
    if hNN : N' = N then b (Fin.cast hNN i) k else 0 with hb'def
  have ha' : a' N = a := by funext i k; simp [ha'def]
  have hb' : b' N = b := by funext i k; simp [hb'def]
  have hrel : lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax (a' N) (b' N)
        ≤ lqRefErr x0 T cα s cx h cg S Y N K xmin xmax (a' N) (b' N)
          + ENNReal.ofReal C1 * (lqRefErr x0 T cα s cx h cg S Y N K xmin xmax (a' N) (b' N)
            ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (N : ℝ)) + ENNReal.ofReal (1 / (N : ℝ) ^ 2)) ∧
      lqRefErr x0 T cα s cx h cg S Y N K xmin xmax (a' N) (b' N)
        ≤ lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax (a' N) (b' N)
          + ENNReal.ofReal C1 * (lqRefErr x0 T cα s cx h cg S Y N K xmin xmax (a' N) (b' N)
            ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (N : ℝ)) + ENNReal.ofReal (1 / (N : ℝ) ^ 2)) :=
    hC1 (fun _ => K) (fun _ => hK) xmin xmax a' b' N hN
  rw [ha', hb'] at hrel
  set L := lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b
  set R := lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b
  -- the right side is `O(N^{-2})`
  set ρ : ℝ := 2 * C + 2 * κ ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hR : R ≤ ENNReal.ofReal (ρ / (N : ℝ) ^ 2) := by
    refine (lqRefErr_le_two_mul hT S hsol hbound hN K xmin xmax a b).trans ?_
    calc 2 * L + ENNReal.ofReal (2 * (κ / N) ^ 2)
        ≤ 2 * ENNReal.ofReal (C / (N : ℝ) ^ 2) + ENNReal.ofReal (2 * (κ / N) ^ 2) := by gcongr
      _ = ENNReal.ofReal (ρ / (N : ℝ) ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hρ]; field_simp
  have hRh : R ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√ρ / N) := by
    calc R ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (ρ / (N : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (√ρ / N) := by
        rw [ofReal_rpow_half (by positivity), Real.sqrt_div' _ (by positivity),
          Real.sqrt_sq hN0.le]
  have hrem : ENNReal.ofReal C1 * (R ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (N : ℝ))
      + ENNReal.ofReal (1 / (N : ℝ) ^ 2))
      ≤ ENNReal.ofReal (max C1 0 * (√ρ + 1) / (N : ℝ) ^ 2) := by
    have hc : ENNReal.ofReal C1 ≤ ENNReal.ofReal (max C1 0) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    calc _ ≤ ENNReal.ofReal (max C1 0) * (ENNReal.ofReal (√ρ / N) * ENNReal.ofReal (1 / (N : ℝ))
          + ENNReal.ofReal (1 / (N : ℝ) ^ 2)) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (le_max_right _ _)]
        congr 1
        field_simp
  exact ⟨hrel.1.trans (add_le_add le_rfl hrem), hrel.2.trans (add_le_add le_rfl hrem)⟩

/-! ### The rule (5.7) -/

lemma one_le_rule57N (j : ℕ) : 1 ≤ rule57N j := by
  have h1 : (1 : ℝ) ≤ √2 ^ (j - 1) := one_le_pow₀ (by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
  have h2 : (1 : ℤ) ≤ nkN j := by
    unfold nkN
    rw [round_eq]
    exact Int.le_floor.2 (by push_cast; linarith)
  unfold rule57N
  omega

lemma three_le_rule57K (j : ℕ) : 3 ≤ rule57K j := by
  have : (3 : ℤ) ≤ nkK j := le_max_right _ _
  unfold rule57K
  omega

/-! ### The sufficient rates of the output's error -/

/-- The rate `O(N^{-2})` of the true squared error of the outputs of the hybrid algorithm under
the rule (5.7), almost surely with a constant depending on the realisation, for `c_g ≥ 0`. -/
def OutputErrorRate57 : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc →
    ∀ᵐ dW ∂(samples57 T l Pc), ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j (dW j) a b ∧
        lqTrueErr x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b
          ≤ ENNReal.ofReal (C / (rule57N j : ℝ) ^ 2)

/-- The rate `O(N^{-2})` of the true squared error of the outputs under the rule (5.7), in
probability, for `c_g ≥ 0`. -/
def OutputErrorRate57Prob : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      sampleLaw T (rule57N j) (rule57Λ l j) Pc {dW | ¬ ∃ a b,
        IsOutput57 x0 T cα s cx h cg l Pc j dW a b ∧
          lqTrueErr x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b
            ≤ ENNReal.ofReal (C / (rule57N j : ℝ) ^ 2)}
        ≤ ENNReal.ofReal ε

/-- The rate `O(N^{-2})` of the true squared error of the outputs under the rule (5.7), almost
surely with one constant, for `c_g ≥ 0`. -/
def OutputErrorRate57Unif : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc →
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j → ∀ᵐ dW ∂(sampleLaw T (rule57N j) (rule57Λ l j) Pc),
      ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j dW a b ∧
        lqTrueErr x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b
          ≤ ENNReal.ofReal (C / (rule57N j : ℝ) ^ 2)

/-! ### The reductions -/

/-- `lq_true_error_output_57` for `c_g ≥ 0`, from the almost sure rate of the output's error. -/
theorem output_57_of_errorRate (H : OutputErrorRate57) :
    ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc →
    ∀ᵐ dW ∂(samples57 T l Pc), ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j (dW j) a b ∧
        LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C := by
  intro x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω _ P _ S X Y Z hsol l hl Pc hPc
  obtain ⟨D, hD⟩ := lqRateBound_of_trueErr_le hx0 hT hcα hs hcx hh hcg S hsol
  filter_upwards [H x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S X Y Z hsol l hl Pc hPc]
    with dW ⟨C, hC⟩
  refine ⟨D (max C 0), fun j hj => ?_⟩
  obtain ⟨a, b, hout, hle⟩ := hC j hj
  refine ⟨a, b, hout, hD _ (one_le_rule57N j) _ (three_le_rule57K j) _ _ a b _ (le_max_right _ _)
    (hle.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  gcongr
  exact le_max_left _ _

/-- `lq_true_error_output_57_prob` for `c_g ≥ 0`, from the rate of the output's error in
probability. -/
theorem output_57_prob_of_errorRate (H : OutputErrorRate57Prob) :
    ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      sampleLaw T (rule57N j) (rule57Λ l j) Pc {dW | ¬ ∃ a b,
        IsOutput57 x0 T cα s cx h cg l Pc j dW a b ∧
          LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C}
        ≤ ENNReal.ofReal ε := by
  intro x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω _ P _ S X Y Z hsol l hl Pc hPc ε hε
  obtain ⟨D, hD⟩ := lqRateBound_of_trueErr_le hx0 hT hcα hs hcx hh hcg S hsol
  obtain ⟨C, hC⟩ := H x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S X Y Z hsol l hl Pc hPc ε hε
  refine ⟨D (max C 0), fun j hj => (measure_mono ?_).trans (hC j hj)⟩
  intro dW hbad hgood
  apply hbad
  obtain ⟨a, b, hout, hle⟩ := hgood
  refine ⟨a, b, hout, hD _ (one_le_rule57N j) _ (three_le_rule57K j) _ _ a b _ (le_max_right _ _)
    (hle.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  gcongr
  exact le_max_left _ _

/-- `lq_true_error_output_57_unif` for `c_g ≥ 0`, from the almost sure rate of the output's
error with one constant. -/
theorem output_57_unif_of_errorRate (H : OutputErrorRate57Unif) :
    ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ l ∈ ({3, 4, 5} : Finset ℕ), ∀ Pc : ℕ, 1 ≤ Pc →
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j → ∀ᵐ dW ∂(sampleLaw T (rule57N j) (rule57Λ l j) Pc),
      ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j dW a b ∧
        LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C := by
  intro x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω _ P _ S X Y Z hsol l hl Pc hPc
  obtain ⟨D, hD⟩ := lqRateBound_of_trueErr_le hx0 hT hcα hs hcx hh hcg S hsol
  obtain ⟨C, hC⟩ := H x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S X Y Z hsol l hl Pc hPc
  refine ⟨D (max C 0), fun j hj => ?_⟩
  filter_upwards [hC j hj] with dW ⟨a, b, hout, hle⟩
  refine ⟨a, b, hout, hD _ (one_le_rule57N j) _ (three_le_rule57K j) _ _ a b _ (le_max_right _ _)
    (hle.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  gcongr
  exact le_max_left _ _

end MVFBSDE.Acceptance
