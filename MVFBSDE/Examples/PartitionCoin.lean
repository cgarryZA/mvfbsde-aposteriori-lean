/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Partition
import MVFBSDE.Examples.Solutions

/-!
# The coin space on a non-uniform partition

On the coin space, for a partition `π` of `[0, T]`:

* `coinWalkOn π` is the walk `W_k = ∑_{j<k} √Δ_j coinSign t_j`, a driving martingale on `π`
  (`isDrivingMartingaleOn_coinWalkOn`);
* `walkTupleOn π = (W, W, I_1, 0)` lies in the solution space of `π`;
* `linSolOn π ξ₀` with `X_i = Y_i = ∏_{j<i} (1 - Δ_j) ξ₀`, `Z = 0`, `M = 0` solves (2.1) on `π`
  for the linear generator;
* `sqPartition N` is the partition `t_k = (k/N)²` of `[0, 1]`, whose steps are
  `(2k + 1)/N² ≤ 2/N` and are not all equal when `N ≥ 2`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {T : ℝ} {N : ℕ}

namespace Partition

/-- The step `Δ_j` for `j < N` and `0` beyond. -/
def stepNat (π : Partition T N) (j : ℕ) : ℝ := if h : j < N then π.step ⟨j, h⟩ else 0

/-- The point `t_j` for `j ≤ N` and `T` beyond. -/
def tNat (π : Partition T N) (j : ℕ) : ℝ := if h : j < N + 1 then π.t ⟨j, h⟩ else T

lemma stepNat_nonneg (π : Partition T N) (j : ℕ) : 0 ≤ π.stepNat j := by
  unfold stepNat; split_ifs
  · exact (π.step_pos _).le
  · exact le_rfl

lemma stepNat_coe (π : Partition T N) (i : Fin N) : π.stepNat i = π.step i := by
  simp [stepNat, i.2]

lemma tNat_coe (π : Partition T N) (i : Fin (N + 1)) : π.tNat i = π.t i := by
  simp [tNat, i.2]

lemma tNat_lt (π : Partition T N) {j k : ℕ} (h : j < k) (hk : k ≤ N) : π.tNat j < π.tNat k := by
  simp only [tNat, dif_pos (show j < N + 1 by omega), dif_pos (show k < N + 1 by omega)]
  exact π.strictMono (Fin.mk_lt_mk.2 h)

end Partition

section Walk

variable (π : Partition T N)

/-- The walk `W_k = ∑_{j<k} √Δ_j coinSign t_j`, `k = 0, …, N`, in dimension one. -/
def coinWalkOn (k : Fin (N + 1)) (ω : CoinSpace) : Vec 1 :=
  EuclideanSpace.single 0
    (∑ j ∈ Finset.range k, Real.sqrt (π.stepNat j) * coinSign (π.tNat j) ω)

lemma coinWalkOn_eq_smul (k : Fin (N + 1)) (ω : CoinSpace) :
    coinWalkOn π k ω = (∑ j ∈ Finset.range k, Real.sqrt (π.stepNat j) *
      coinSign (π.tNat j) ω) • EuclideanSpace.single 0 1 :=
  single_zero_eq_smul _

lemma stronglyMeasurable_coinWalkOn (k : Fin (N + 1)) :
    StronglyMeasurable[coinFiltration (π.t k)] (coinWalkOn π k) := by
  have h : coinWalkOn π k = fun ω => (∑ j ∈ Finset.range k, Real.sqrt (π.stepNat j) *
      coinSign (π.tNat j) ω) • EuclideanSpace.single 0 1 :=
    funext (coinWalkOn_eq_smul π k)
  rw [h]
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.smul_const ?_ _
  refine Finset.measurable_sum _ fun j hj => ?_
  refine Measurable.const_mul ?_ _
  have hlt := π.tNat_lt (Finset.mem_range.1 hj) (Nat.lt_succ_iff.1 k.2)
  rw [π.tNat_coe k] at hlt
  exact (measurable_coinSign _).mono (coinSigma_le_coinFiltration hlt) le_rfl

lemma norm_coinWalkOn_le (k : Fin (N + 1)) (ω : CoinSpace) :
    ‖coinWalkOn π k ω‖ ≤ ∑ j ∈ Finset.range k, Real.sqrt (π.stepNat j) := by
  rw [coinWalkOn, PiLp.norm_single, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_mul, abs_coinSign, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma memLp_coinWalkOn (k : Fin (N + 1)) (p : ℝ≥0∞) : MemLp (coinWalkOn π k) p coinMeasure :=
  MemLp.of_bound ((stronglyMeasurable_coinWalkOn π k).mono
      (coinFiltration.le _)).aestronglyMeasurable
    _ (Filter.Eventually.of_forall (norm_coinWalkOn_le π k))

/-- The increment `ΔW_i` is `√Δ_i` times the sign of the coin of index `t_i`. -/
lemma increment_coinWalkOn (i : Fin N) :
    increment (coinWalkOn π) i = fun ω =>
      (Real.sqrt (π.step i) * coinSign (π.t i.castSucc) ω) • EuclideanSpace.single 0 1 := by
  funext ω
  simp only [increment_apply, coinWalkOn_eq_smul, Fin.val_succ, Fin.val_castSucc,
    Finset.sum_range_succ, ← sub_smul]
  congr 1
  rw [π.stepNat_coe i, show (i : ℕ) = ((i.castSucc : Fin (N + 1)) : ℕ) from rfl, π.tNat_coe]
  ring

/-- The walk of the coins at the points of `π` is a driving martingale on `π`. -/
theorem isDrivingMartingaleOn_coinWalkOn :
    IsDrivingMartingaleOn coinMeasure coinFiltration π (coinWalkOn π) := by
  have hmart : IsGridMartingaleOn coinMeasure coinFiltration π (coinWalkOn π) := by
    refine ⟨stronglyMeasurable_coinWalkOn π, fun k => (memLp_coinWalkOn π k 1).integrable
      le_rfl, fun i => ?_⟩
    set D : CoinSpace → Vec 1 := fun ω =>
      (Real.sqrt (π.step i) * coinSign (π.t i.castSucc) ω) • EuclideanSpace.single 0 1
    have hsplit : coinWalkOn π i.succ = coinWalkOn π i.castSucc + D := by
      funext ω
      have := congrFun (increment_coinWalkOn π i) ω
      simp only [increment_apply] at this
      simp only [Pi.add_apply, D, ← this, add_sub_cancel]
    have hDm : StronglyMeasurable[coinSigma (π.t i.castSucc)] D :=
      ((measurable_coinSign _).const_mul _ |>.smul_const _).stronglyMeasurable
    have hDi : Integrable D coinMeasure :=
      ((integrable_coinSign _).const_mul _).smul_const _
    have hD0 : ∫ ω, D ω ∂coinMeasure = 0 := by
      simp only [D]
      rw [integral_smul_const, integral_const_mul, integral_coinSign]
      simp
    have hcD := condExp_indep_eq (coinSigma_le _) (coinFiltration.le _) hDm
      (indep_coinSigma_coinFiltration (π.t i.castSucc))
    rw [hD0] at hcD
    rw [hsplit]
    have hW : coinMeasure[coinWalkOn π i.castSucc | coinFiltration (π.t i.castSucc)] =
        coinWalkOn π i.castSucc :=
      condExp_of_stronglyMeasurable (coinFiltration.le _)
        (stronglyMeasurable_coinWalkOn π i.castSucc)
        ((memLp_coinWalkOn π _ 1).integrable le_rfl)
    filter_upwards [condExp_add ((memLp_coinWalkOn π _ 1).integrable le_rfl) hDi
      (coinFiltration (π.t i.castSucc)), hcD] with ω h1 h2
    rw [h1, Pi.add_apply, hW, h2, add_zero]
  refine ⟨fun k => ⟨stronglyMeasurable_coinWalkOn π k, memLp_coinWalkOn π k 2⟩, hmart,
    fun i => ?_⟩
  have hconst : (fun ω => Mat.outer (increment (coinWalkOn π) i ω)
      (increment (coinWalkOn π) i ω)) = fun _ => π.step i • Mat.identity 1 := by
    funext ω
    rw [increment_coinWalkOn]
    ext ⟨a, b⟩
    fin_cases a; fin_cases b
    simp [Mat.outer_apply, Mat.identity]
    have h1 := coinSign_sq (π.t i.castSucc) ω
    have h2 := Real.sq_sqrt (π.step_pos i).le
    linear_combination (Real.sqrt (π.step i)) ^ 2 * h1 + h2
  rw [hconst, condExp_const (coinFiltration.le _)]

/-- The 4-tuple `(W, W, I_1, 0)` of the coin walk `W` on `π`. -/
def walkTupleOn : Tuple CoinSpace 1 1 1 N :=
  Tuple.ofTriple (coinWalkOn π) (coinWalkOn π) fun _ _ => Mat.identity 1

lemma zeroM_inSNOn {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ m0) {n m d : ℕ} (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N)
    (hX : GridAdaptedL2On P 𝓕 π u.X) (hY : GridAdaptedL2On P 𝓕 π u.Y)
    (hZ : GridAdaptedL2On' P 𝓕 π u.Z) (hM : u.M = fun _ _ => 0) : InSNOn P 𝓕 π W u := by
  have hmart : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      IsGridMartingaleOn P 𝓕 π fun (_ : Fin (N + 1)) (_ : Ω) => (0 : E) :=
    ⟨fun _ => stronglyMeasurable_const, fun _ => integrable_zero _ _ _, fun _ => by simp⟩
  have h0 : (fun (i : Fin (N + 1)) ω => Mat.outer (u.M i ω) (W i ω)) =
      fun _ _ => (0 : Mat m d) := by
    funext i ω; rw [hM]; exact Mat.outer_zero_left _
  refine ⟨hX, hY, hZ, ?_, ?_, ?_, ?_⟩
  · rw [hM]; exact fun _ => memL2At_zero
  · rw [hM]; exact ae_of_all _ fun _ => rfl
  · rw [hM]; exact hmart
  · unfold StronglyOrthogonalOn; rw [h0]; exact hmart

lemma walkTupleOn_inSNOn :
    InSNOn coinMeasure coinFiltration π (coinWalkOn π) (walkTupleOn π) :=
  zeroM_inSNOn π _ _ _ _ (isDrivingMartingaleOn_coinWalkOn π).adaptedL2
    (isDrivingMartingaleOn_coinWalkOn π).adaptedL2 (fun _ => memL2At_const _) rfl

end Walk

section LinSol

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {k : ℕ} (π : Partition T N)

/-- The 4-tuple `X_i = Y_i = ∏_{j<i} (1 - Δ_j) ξ₀`, `Z = 0`, `M = 0` on `π`. -/
def linSolOn (ξ₀ : Ω → Vec k) : Tuple Ω k k k N where
  X i ω := (∏ j ∈ Finset.range i, (1 - π.stepNat j)) • ξ₀ ω
  Y i ω := (∏ j ∈ Finset.range i, (1 - π.stepNat j)) • ξ₀ ω
  Z _ _ := 0
  M _ _ := 0

lemma linSolOn_inSNOn (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0)
    (W : Fin (N + 1) → Ω → Vec k) {ξ₀ : Ω → Vec k} (hξ₀ : MemL2At P (𝓕 0) ξ₀) :
    InSNOn P 𝓕 π W (linSolOn π ξ₀) := by
  have hX : GridAdaptedL2On P 𝓕 π (linSolOn π ξ₀).X := fun i => by
    have h0 : 𝓕 0 ≤ 𝓕 (π.t i) := 𝓕.mono (π.t_mem_Icc i).1
    change MemL2At P _ ((∏ j ∈ Finset.range i, (1 - π.stepNat j)) • ξ₀)
    exact ⟨(hξ₀.1.mono h0).const_smul _, hξ₀.2.const_smul _⟩
  exact zeroM_inSNOn π P 𝓕 W _ hX hX (fun _ => memL2At_zero) rfl

/-- `linSolOn` solves (2.1) on `π` for the linear generator with initial value `ξ₀`. -/
lemma linSolOn_solvesSchemeOn (P : Measure Ω) (ξ₀ : Ω → Vec k)
    (W : Fin (N + 1) → Ω → Vec k) :
    SolvesSchemeOn P π ξ₀ (linearGenerator Ω k) W (linSolOn π ξ₀) where
  forward i := ae_of_all _ fun ω => by
    ext j
    simp [linSolOn, Tuple.Θ, linearGenerator, Finset.prod_range_succ, π.stepNat_coe]
    ring
  backward i := ae_of_all _ fun ω => by
    ext j
    simp [linSolOn, Tuple.Θ, linearGenerator, Finset.prod_range_succ, π.stepNat_coe]
    ring
  initial := ae_of_all _ fun ω => by simp [linSolOn]
  terminal := ae_of_all _ fun ω => by simp [linSolOn, linearGenerator]

end LinSol

section Square

/-- The partition `t_k = (k/N)²` of `[0, 1]`. -/
def sqPartition (N : ℕ) (hN : 1 ≤ N) : Partition 1 N where
  t k := ((k : ℝ) / N) ^ 2
  t_zero := by simp
  t_last := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [this]
  strictMono := by
    intro j k h
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hjk : ((j : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast h
    have := div_lt_div_of_pos_right hjk hN'
    exact pow_lt_pow_left₀ this (by positivity) two_ne_zero

lemma sqPartition_step (hN : 1 ≤ N) (i : Fin N) :
    (sqPartition N hN).step i = (2 * i + 1) / (N : ℝ) ^ 2 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [Partition.step, sqPartition, Fin.val_succ, Fin.val_castSucc]
  push_cast
  field_simp
  ring

/-- The steps of `sqPartition N` are at most `2 / N`. -/
lemma sqPartition_step_le (hN : 1 ≤ N) (i : Fin N) : (sqPartition N hN).step i ≤ 2 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sqPartition_step, div_le_div_iff₀ (by positivity) hN']
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  nlinarith

/-- The partition `sqPartition N` is not uniform for `N ≥ 2`: its first two steps differ. -/
lemma sqPartition_step_ne (hN : 2 ≤ N) :
    (sqPartition N (by omega)).step ⟨0, by omega⟩
      ≠ (sqPartition N (by omega)).step ⟨1, by omega⟩ := by
  rw [sqPartition_step, sqPartition_step]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  intro h
  field_simp at h
  norm_num at h

end Square

end MVFBSDE
