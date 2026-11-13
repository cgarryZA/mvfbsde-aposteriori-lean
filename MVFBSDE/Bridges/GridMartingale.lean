/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.LiteralSpace
import MVFBSDE.CondExp
import MVFBSDE.Examples.Coin

/-!
# Grid martingales and martingales of step processes

Definition 2.1 of the paper (arXiv v3, lines 1091–1136) asks of `M` that it be a martingale
strongly orthogonal to `W`, the processes being constant between grid times. Read literally,
`M` is a process on `[0, T]`, constant on every cell `[t_i, t_{i+1})`, and a martingale for the
whole filtration `(𝓕_t)_{t ∈ [0,T]}`. The Lean space `𝒮_N` (`InSN`) asks only that the grid
values be a martingale for the grid σ-algebras (`IsGridMartingale`). This file relates the two;
the literal objects (`IsMartingaleOn`, `IsStepProcess`, `gridValues`, `LiteralInSN`) are defined
in `MVFBSDE.LiteralSpace`.

* `stepExtension T N U` is the step process with grid values `U`.
* `IsMartingaleOn.isGridMartingale`: the grid values of a martingale on `[0, T]` form a grid
  martingale.
* `isMartingaleOn_iff`: a step process is a martingale on `[0, T]` exactly when its grid
  values form a grid martingale and, within each cell, `𝔼[M_{t_{i+1}} | 𝓕_t] = M_{t_i}` for every
  `t ∈ [t_i, t_{i+1})`. `isMartingaleOn_of_isGridMartingale`: the second condition holds when
  the filtration is constant on the cells.
* `LiteralInSN.inSN`: the grid values of a literal member lie in the Lean `𝒮_N`;
  `literal_unique_of_unique`: uniqueness over the Lean `𝒮_N` implies uniqueness over the literal
  one; `LiteralInSN.of_inSN`: on a filtration constant on the cells, the step extension of a
  member of the Lean `𝒮_N` is a literal member; `LiteralInSN.of_inSN_of_M_eq_zero`: the same on
  every filtration and for every driver when `M = 0`.
* `not_isMartingaleOn_stepExtension`: on a complete space with a right-continuous filtration,
  a grid martingale whose step extension is not a martingale on `[0, T]`, so that the inclusion
  of the literal space in the Lean one is strict.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

namespace Bridges

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

section Cells

variable {T : ℝ} {N : ℕ}

/-- The index `j ∈ {0, …, N}` of the cell `[t_j, t_{j+1})` containing `t`, with `j = N` from
`t_N` on: `min N ⌊t / τ_N⌋`. -/
def cellIndex (T : ℝ) (N : ℕ) (t : ℝ) : Fin (N + 1) :=
  ⟨min N ⌊t / stepSize T N⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma stepSize_pos (hT : 0 < T) (hN : 1 ≤ N) : 0 < stepSize T N :=
  div_pos hT (by exact_mod_cast hN)

lemma gridTime_self (hN : 1 ≤ N) : gridTime T N N = T := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
  unfold gridTime stepSize
  field_simp

lemma gridTime_cellIndex_le (hT : 0 < T) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    gridTime T N (cellIndex T N t) ≤ t := by
  have hτ := stepSize_pos hT hN
  unfold gridTime cellIndex
  have h1 : ((min N ⌊t / stepSize T N⌋₊ : ℕ) : ℝ) ≤ t / stepSize T N :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (div_nonneg ht hτ.le))
  calc ((min N ⌊t / stepSize T N⌋₊ : ℕ) : ℝ) * stepSize T N
      ≤ t / stepSize T N * stepSize T N := mul_le_mul_of_nonneg_right h1 hτ.le
    _ = t := div_mul_cancel₀ t hτ.ne'

lemma lt_gridTime_cellIndex_succ (hT : 0 < T) (hN : 1 ≤ N) {t : ℝ}
    (h : (cellIndex T N t : ℕ) < N) : t < gridTime T N ((cellIndex T N t : ℕ) + 1) := by
  have hτ := stepSize_pos hT hN
  have hmin : min N ⌊t / stepSize T N⌋₊ = ⌊t / stepSize T N⌋₊ := by
    simp only [cellIndex] at h; omega
  unfold gridTime
  simp only [cellIndex, hmin]
  have h2 := Nat.lt_floor_add_one (t / stepSize T N)
  push_cast
  calc t = t / stepSize T N * stepSize T N := (div_mul_cancel₀ t hτ.ne').symm
    _ < _ := mul_lt_mul_of_pos_right h2 hτ

lemma cellIndex_mono (hT : 0 < T) (hN : 1 ≤ N) {s t : ℝ} (hst : s ≤ t) :
    cellIndex T N s ≤ cellIndex T N t := by
  have hτ := stepSize_pos hT hN
  rw [Fin.le_iff_val_le_val]
  simp only [cellIndex]
  exact min_le_min_left _ (Nat.floor_le_floor (div_le_div_of_nonneg_right hst hτ.le))

lemma cellIndex_eq_of_mem (hT : 0 < T) (hN : 1 ≤ N) {k : ℕ} (hk : k < N) {t : ℝ}
    (ht : t ∈ Set.Ico (gridTime T N k) (gridTime T N (k + 1))) :
    (cellIndex T N t : ℕ) = k := by
  have hτ := stepSize_pos hT hN
  have hfl : ⌊t / stepSize T N⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hτ.le).trans ht.1) hτ.le)]
    unfold gridTime at ht
    push_cast at ht
    constructor
    · rw [le_div_iff₀ hτ]; exact ht.1
    · rw [div_lt_iff₀ hτ]; exact ht.2
  simp only [cellIndex, hfl]
  omega

lemma cellIndex_gridTime (hT : 0 < T) (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (cellIndex T N (gridTime T N k) : ℕ) = k := by
  have hτ := stepSize_pos hT hN
  have hfl : ⌊gridTime T N k / stepSize T N⌋₊ = k := by
    unfold gridTime; rw [mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
  simp only [cellIndex, hfl]
  omega

/-- A time of `[0, T]` whose cell index is `N` is `T`. -/
lemma eq_of_cellIndex_eq (hT : 0 < T) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (h : ¬ (cellIndex T N t : ℕ) < N) : t = T := by
  have h1 := gridTime_cellIndex_le hT hN ht.1
  have hN' : (cellIndex T N t : ℕ) = N := by have := (cellIndex T N t).isLt; omega
  rw [hN', gridTime_self hN] at h1
  exact le_antisymm ht.2 h1

end Cells

section Processes

variable {F : Type*} {T : ℝ} {N : ℕ}

/-- The step process with grid values `U`: `U_i` on `[t_i, t_{i+1})`, and `U_N` from `t_N` on. -/
def stepExtension (T : ℝ) (N : ℕ) (U : Fin (N + 1) → Ω → F) : ℝ → Ω → F :=
  fun t => U (cellIndex T N t)

/-- On `[0, T]`, a step process takes at `t` its value at the left end of the cell of `t`. -/
lemma IsStepProcess.eq_cell (hT : 0 < T) (hN : 1 ≤ N) {U : ℝ → Ω → F}
    (hU : IsStepProcess T N U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    U t = U (gridTime T N (cellIndex T N t)) := by
  by_cases h : (cellIndex T N t : ℕ) < N
  · exact hU ⟨_, h⟩ t ⟨gridTime_cellIndex_le hT hN ht.1, lt_gridTime_cellIndex_succ hT hN h⟩
  · have h1 := eq_of_cellIndex_eq hT hN ht h
    have hN' : (cellIndex T N t : ℕ) = N := by have := (cellIndex T N t).isLt; omega
    rw [hN', gridTime_self hN, h1]

lemma isStepProcess_stepExtension (hT : 0 < T) (hN : 1 ≤ N) (U : Fin (N + 1) → Ω → F) :
    IsStepProcess T N (stepExtension T N U) := by
  intro i t ht
  simp only [stepExtension]
  congr 1
  ext
  rw [cellIndex_eq_of_mem hT hN i.isLt ht, cellIndex_gridTime hT hN i.isLt.le]

lemma gridValues_stepExtension (hT : 0 < T) (hN : 1 ≤ N) (U : Fin (N + 1) → Ω → F) :
    gridValues T N (stepExtension T N U) = U := by
  funext i
  simp only [gridValues, stepExtension]
  congr 1
  ext
  exact cellIndex_gridTime hT hN (Nat.lt_succ_iff.1 i.isLt)

end Processes

section Martingale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {N : ℕ}

/-- A grid martingale is the conditional expectation of each later value:
`𝔼[U_k | 𝓕_{t_j}] = U_j` for `j ≤ k`. -/
lemma IsGridMartingale.condExp_of_le [IsFiniteMeasure P] (hT : 0 ≤ T)
    {U : Fin (N + 1) → Ω → E} (hU : IsGridMartingale P 𝓕 T N U) {j k : Fin (N + 1)}
    (hjk : j ≤ k) : P[U k | 𝓕 (gridTime T N j)] =ᵐ[P] U j := by
  have hk := hU.condExp_last hT k
  have htower := condExp_condExp_of_le (μ := P) (f := U (Fin.last N))
    (filtration_gridTime_mono (𝓕 := 𝓕) (N := N) hT (Fin.le_iff_val_le_val.1 hjk))
    (𝓕.le (gridTime T N k))
  exact (condExp_congr_ae hk.symm).trans (htower.trans (hU.condExp_last hT j))

/-- The grid values of a martingale on `[0, T]` form a martingale for the grid σ-algebras. -/
theorem IsMartingaleOn.isGridMartingale (hT : 0 ≤ T) (hN : 1 ≤ N) {M : ℝ → Ω → E}
    (hM : IsMartingaleOn P 𝓕 T M) : IsGridMartingale P 𝓕 T N (gridValues T N M) := by
  have hmem : ∀ k : ℕ, k ≤ N → gridTime T N k ∈ Set.Icc 0 T := fun k hk =>
    gridTime_mem_Icc hT hN hk
  refine ⟨fun i => hM.adapted _ (hmem _ (Nat.lt_succ_iff.1 i.isLt)),
    fun i => hM.integrable _ (hmem _ (Nat.lt_succ_iff.1 i.isLt)), fun i => ?_⟩
  have h := hM.condExp (gridTime T N i) (gridTime T N ((i : ℕ) + 1))
    (hmem _ i.isLt.le).1 (gridTime_mono hT N (Nat.le_succ _)) (hmem _ i.isLt).2
  simpa [gridValues] using h

/-- **What the literal reading forces.** A step process is a martingale for `𝓕` on `[0, T]`
exactly when its grid values form a grid martingale and, in every cell,
`𝔼[M_{t_{i+1}} | 𝓕_t] = M_{t_i}` for every `t ∈ [t_i, t_{i+1})`. -/
theorem isMartingaleOn_iff [IsFiniteMeasure P] (hT : 0 < T) (hN : 1 ≤ N) {M : ℝ → Ω → E}
    (hM : IsStepProcess T N M) :
    IsMartingaleOn P 𝓕 T M ↔ IsGridMartingale P 𝓕 T N (gridValues T N M) ∧
      ∀ i : Fin N, ∀ t ∈ Set.Ico (gridTime T N i) (gridTime T N ((i : ℕ) + 1)),
        P[M (gridTime T N ((i : ℕ) + 1)) | 𝓕 t] =ᵐ[P] M (gridTime T N i) := by
  have hmem : ∀ k : ℕ, k ≤ N → gridTime T N k ∈ Set.Icc 0 T := fun k hk =>
    gridTime_mem_Icc hT.le hN hk
  constructor
  · intro h
    refine ⟨h.isGridMartingale hT.le hN, fun i t ht => ?_⟩
    have ht0 : 0 ≤ t := (hmem _ i.isLt.le).1.trans ht.1
    rw [← hM i t ht]
    exact h.condExp t _ ht0 ht.2.le (hmem _ i.isLt).2
  · rintro ⟨hG, hI⟩
    have hval : ∀ t ∈ Set.Icc 0 T, M t = gridValues T N M (cellIndex T N t) :=
      fun t ht => hM.eq_cell hT hN ht
    have hadapt : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (M t) := by
      intro t ht
      rw [hval t ht]
      exact (hG.adapted _).mono (𝓕.mono (gridTime_cellIndex_le hT hN ht.1))
    refine ⟨hadapt, fun t ht => by rw [hval t ht]; exact hG.integrable _, ?_⟩
    intro s t hs hst htT
    have hsI : s ∈ Set.Icc 0 T := ⟨hs, hst.trans htT⟩
    have htI : t ∈ Set.Icc 0 T := ⟨hs.trans hst, htT⟩
    have hij := cellIndex_mono (N := N) hT hN hst
    rcases (Fin.le_iff_val_le_val.1 hij).lt_or_eq with hlt | heq
    · -- `t` lies in a later cell than `s`
      set i := cellIndex T N s
      have hiN : (i : ℕ) < N := lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 (cellIndex T N t).isLt)
      have hs1 : s < gridTime T N ((i : ℕ) + 1) := lt_gridTime_cellIndex_succ hT hN hiN
      set i1 : Fin (N + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hi1 : i1 ≤ cellIndex T N t := Fin.le_iff_val_le_val.2 hlt
      rw [hval t htI, hval s hsI]
      have htower := condExp_condExp_of_le (μ := P)
        (f := gridValues T N M (cellIndex T N t)) (𝓕.mono hs1.le) (𝓕.le (gridTime T N i1))
      refine htower.symm.trans
        ((condExp_congr_ae (IsGridMartingale.condExp_of_le hT.le hG hi1)).trans ?_)
      exact hI ⟨i, hiN⟩ s ⟨gridTime_cellIndex_le hT hN hs, hs1⟩
    · -- `s` and `t` lie in the same cell
      have hc : cellIndex T N t = cellIndex T N s := Fin.ext heq.symm
      rw [hval t htI, hc, ← hval s hsI]
      exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le s) (hadapt s hsI)
        (by rw [hval s hsI]; exact hG.integrable _))

/-- On a filtration constant on every cell, `𝓕_t = 𝓕_{t_i}` for `t ∈ [t_i, t_{i+1})`, a step
process whose grid values form a grid martingale is a martingale on `[0, T]`. -/
theorem isMartingaleOn_of_isGridMartingale [IsFiniteMeasure P] (hT : 0 < T) (hN : 1 ≤ N)
    (h𝓕 : ∀ i : Fin N, ∀ t ∈ Set.Ico (gridTime T N i) (gridTime T N ((i : ℕ) + 1)),
      𝓕 t = 𝓕 (gridTime T N i))
    {M : ℝ → Ω → E} (hM : IsStepProcess T N M)
    (hG : IsGridMartingale P 𝓕 T N (gridValues T N M)) : IsMartingaleOn P 𝓕 T M := by
  refine (isMartingaleOn_iff hT hN hM).2 ⟨hG, fun i t ht => ?_⟩
  rw [h𝓕 i t ht]
  simpa [gridValues] using hG.condExp_succ i

end Martingale

section SolutionSpace

variable {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {N n m d : ℕ}

/-- **The grid reading contains the literal one.** The grid values of a member of the literal
`𝒮_N` lie in the Lean `𝒮_N` for the grid values of `W`. -/
theorem LiteralInSN.inSN (hT : 0 ≤ T) (hN : 1 ≤ N) {W : ℝ → Ω → Vec d}
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} {M : ℝ → Ω → Vec m}
    (h : LiteralInSN P 𝓕 T N W X Y Z M) :
    InSN P 𝓕 T N (gridValues T N W) (literalTuple T N X Y Z M) := by
  have hmem : ∀ k : ℕ, k ≤ N → gridTime T N k ∈ Set.Icc 0 T := fun k hk =>
    gridTime_mem_Icc hT hN hk
  refine ⟨fun i => h.X_L2 _ (hmem _ (Nat.lt_succ_iff.1 i.isLt)),
    fun i => h.Y_L2 _ (hmem _ (Nat.lt_succ_iff.1 i.isLt)),
    fun i => h.Z_L2 _ (hmem _ i.isLt.le),
    fun i => h.M_L2 _ (hmem _ (Nat.lt_succ_iff.1 i.isLt)), ?_,
    h.martingale.isGridMartingale hT hN, h.orthogonal.isGridMartingale hT hN⟩
  have h0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
  change M (gridTime T N ((0 : Fin (N + 1)) : ℕ)) =ᵐ[P] 0
  rw [h0]
  exact h.M_zero

/-- **Uniqueness transfers from the grid reading to the literal one.** If any two members of
the Lean `𝒮_N` satisfying a property `Sol` agree almost surely at every grid index, then any two
members of the literal `𝒮_N` whose grid tuples satisfy `Sol` agree almost surely at every
`t ∈ [0, T]` (for `Z`, at every `t ∈ [0, T)`; the value `Z_T` enters no grid tuple). -/
theorem literal_unique_of_unique (hT : 0 < T) (hN : 1 ≤ N) {W : ℝ → Ω → Vec d}
    (Sol : Tuple Ω n m d N → Prop)
    (huniq : ∀ u v, InSN P 𝓕 T N (gridValues T N W) u → InSN P 𝓕 T N (gridValues T N W) v →
      Sol u → Sol v → Tuple.AEEq P u v)
    {X X' : ℝ → Ω → Vec n} {Y Y' M M' : ℝ → Ω → Vec m} {Z Z' : ℝ → Ω → Mat m d}
    (h : LiteralInSN P 𝓕 T N W X Y Z M) (h' : LiteralInSN P 𝓕 T N W X' Y' Z' M')
    (hs : Sol (literalTuple T N X Y Z M)) (hs' : Sol (literalTuple T N X' Y' Z' M')) :
    ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] X' t ∧ Y t =ᵐ[P] Y' t ∧ M t =ᵐ[P] M' t ∧
      (t < T → Z t =ᵐ[P] Z' t) := by
  obtain ⟨hX, hY, hZ, hM⟩ := huniq _ _ (h.inSN hT.le hN) (h'.inSN hT.le hN) hs hs'
  intro t ht
  refine ⟨?_, ?_, ?_, fun htT => ?_⟩
  · rw [h.step_X.eq_cell hT hN ht, h'.step_X.eq_cell hT hN ht]; exact hX _
  · rw [h.step_Y.eq_cell hT hN ht, h'.step_Y.eq_cell hT hN ht]; exact hY _
  · rw [h.step_M.eq_cell hT hN ht, h'.step_M.eq_cell hT hN ht]; exact hM _
  · have hc : (cellIndex T N t : ℕ) < N := by
      by_contra hc; exact absurd (eq_of_cellIndex_eq hT hN ht hc) htT.ne
    rw [h.step_Z.eq_cell hT hN ht, h'.step_Z.eq_cell hT hN ht]
    exact hZ ⟨_, hc⟩

/-- **Existence goes the other way only on special filtrations.** On a filtration constant on
every cell, the step extension of a member `u` of the Lean `𝒮_N` (with `Z_N := 0`) is a member
of the literal `𝒮_N` for the step extension of `W`, with grid tuple `u`. -/
theorem LiteralInSN.of_inSN [IsFiniteMeasure P] (hT : 0 < T) (hN : 1 ≤ N)
    (h𝓕 : ∀ i : Fin N, ∀ t ∈ Set.Ico (gridTime T N i) (gridTime T N ((i : ℕ) + 1)),
      𝓕 t = 𝓕 (gridTime T N i))
    {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) :
    LiteralInSN P 𝓕 T N (stepExtension T N W) (stepExtension T N u.X)
        (stepExtension T N u.Y) (stepExtension T N (Fin.snoc u.Z 0))
        (stepExtension T N u.M) ∧
      literalTuple T N (stepExtension T N u.X) (stepExtension T N u.Y)
        (stepExtension T N (Fin.snoc u.Z 0)) (stepExtension T N u.M) = u := by
  have hL2 : ∀ {E : Type} [NormedAddCommGroup E] (U : Fin (N + 1) → Ω → E),
      GridAdaptedL2 P 𝓕 T N U → ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (stepExtension T N U t) :=
    fun U hU t ht => ⟨((hU _).1.mono (𝓕.mono (gridTime_cellIndex_le hT hN ht.1))), (hU _).2⟩
  have hZ : GridAdaptedL2 P 𝓕 T N (Fin.snoc u.Z 0 : Fin (N + 1) → Ω → Mat m d) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact ⟨stronglyMeasurable_const, MemLp.zero'⟩
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact hu.Z j
  have hgv : ∀ {F : Type} (U : Fin (N + 1) → Ω → F), gridValues T N (stepExtension T N U) = U :=
    fun U => gridValues_stepExtension hT hN U
  have hM0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
  refine ⟨⟨isStepProcess_stepExtension hT hN _, isStepProcess_stepExtension hT hN _,
    isStepProcess_stepExtension hT hN _, isStepProcess_stepExtension hT hN _,
    hL2 _ hu.X, hL2 _ hu.Y, hL2 _ hZ, hL2 _ hu.M, ?_, ?_, ?_⟩, ?_⟩
  · have h0 := congrFun (hgv u.M) 0
    simp only [gridValues, hM0] at h0
    rw [h0]; exact hu.M_zero
  · exact isMartingaleOn_of_isGridMartingale hT hN h𝓕 (isStepProcess_stepExtension hT hN _)
      (by rw [hgv]; exact hu.martingale)
  · have hstep := isStepProcess_stepExtension hT hN
      (fun i ω => Mat.outer (u.M i ω) (W i ω))
    refine isMartingaleOn_of_isGridMartingale hT hN h𝓕 hstep ?_
    change IsGridMartingale P 𝓕 T N
      (gridValues T N (stepExtension T N fun i ω => Mat.outer (u.M i ω) (W i ω)))
    rw [hgv]; exact hu.orthogonal
  · have hZv : (fun i : Fin N => stepExtension T N (Fin.snoc u.Z 0 : Fin (N + 1) → Ω → Mat m d)
        (gridTime T N i)) = u.Z := by
      funext i
      have h1 := congrFun (hgv (Fin.snoc u.Z 0 : Fin (N + 1) → Ω → Mat m d)) i.castSucc
      simp only [gridValues, Fin.val_castSucc, Fin.snoc_castSucc] at h1
      exact h1
    cases u
    simp only [literalTuple, hgv]
    rw [hZv]

/-- The grid tuple of the step extension of a tuple, with `Z_N := 0`, is the tuple. -/
lemma literalTuple_stepExtension (hT : 0 < T) (hN : 1 ≤ N) (u : Tuple Ω n m d N) :
    literalTuple T N (stepExtension T N u.X) (stepExtension T N u.Y)
      (stepExtension T N (Fin.snoc u.Z 0)) (stepExtension T N u.M) = u := by
  have hgv : ∀ {F : Type} (U : Fin (N + 1) → Ω → F), gridValues T N (stepExtension T N U) = U :=
    fun U => gridValues_stepExtension hT hN U
  have hZv : (fun i : Fin N => stepExtension T N (Fin.snoc u.Z 0 : Fin (N + 1) → Ω → Mat m d)
      (gridTime T N i)) = u.Z := by
    funext i
    have h1 := congrFun (hgv (Fin.snoc u.Z 0 : Fin (N + 1) → Ω → Mat m d)) i.castSucc
    simp only [gridValues, Fin.val_castSucc, Fin.snoc_castSucc] at h1
    exact h1
  cases u
  simp only [literalTuple, hgv]
  rw [hZv]

/-- The zero process is a martingale on `[0, T]` for every filtration. -/
lemma isMartingaleOn_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    IsMartingaleOn P 𝓕 T fun (_ : ℝ) (_ : Ω) => (0 : E) :=
  ⟨fun _ _ => stronglyMeasurable_const, fun _ _ => integrable_zero _ _ _,
    fun _ _ _ _ _ => by simp⟩

/-- **Existence goes the other way when `M = 0`.** On every filtration and for every driver `W`
on `[0, T]`, the step extension of a member `u` of the Lean `𝒮_N` with `M = 0` (and `Z_N := 0`)
is a member of the literal `𝒮_N`, with grid tuple `u`. -/
theorem LiteralInSN.of_inSN_of_M_eq_zero (hT : 0 < T) (hN : 1 ≤ N)
    {w : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N w u)
    (hM : u.M = fun _ _ => 0) (W : ℝ → Ω → Vec d) :
    LiteralInSN P 𝓕 T N W (stepExtension T N u.X) (stepExtension T N u.Y)
        (stepExtension T N (Fin.snoc u.Z 0)) (stepExtension T N u.M) ∧
      literalTuple T N (stepExtension T N u.X) (stepExtension T N u.Y)
        (stepExtension T N (Fin.snoc u.Z 0)) (stepExtension T N u.M) = u := by
  have hL2 : ∀ {E : Type} [NormedAddCommGroup E] (U : Fin (N + 1) → Ω → E),
      GridAdaptedL2 P 𝓕 T N U → ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (stepExtension T N U t) :=
    fun U hU t ht => ⟨((hU _).1.mono (𝓕.mono (gridTime_cellIndex_le hT hN ht.1))), (hU _).2⟩
  have hZ : GridAdaptedL2 P 𝓕 T N (Fin.snoc u.Z 0 : Fin (N + 1) → Ω → Mat m d) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact ⟨stronglyMeasurable_const, MemLp.zero'⟩
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact hu.Z j
  have hM0 : stepExtension T N u.M = fun _ _ => 0 := by
    funext t ω; simp [stepExtension, hM]
  refine ⟨⟨isStepProcess_stepExtension hT hN _, isStepProcess_stepExtension hT hN _,
    isStepProcess_stepExtension hT hN _, isStepProcess_stepExtension hT hN _,
    hL2 _ hu.X, hL2 _ hu.Y, hL2 _ hZ, hL2 _ hu.M, ?_, ?_, ?_⟩,
    literalTuple_stepExtension hT hN u⟩
  · rw [hM0]; exact ae_of_all _ fun _ => rfl
  · rw [hM0]; exact isMartingaleOn_zero
  · have h0 : (fun t ω => Mat.outer (stepExtension T N u.M t ω) (W t ω)) =
        fun (_ : ℝ) (_ : Ω) => (0 : Mat m d) := by
      rw [hM0]; funext t ω; exact Mat.outer_zero_left _
    rw [h0]; exact isMartingaleOn_zero

end SolutionSpace

section Strict

/-- The filtration on `Bool` that is trivial before time `1/2` and discrete from then on. -/
def halfFiltration : Filtration ℝ (inferInstance : MeasurableSpace Bool) where
  seq t := if t < 1 / 2 then ⊥ else ⊤
  mono' s t hst := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · exact absurd (hst.trans_lt h2) h1
    · exact le_rfl
  le' t := by
    split_ifs
    · exact bot_le
    · exact fun s _ => MeasurableSet.of_discrete

lemma halfFiltration_of_lt {t : ℝ} (ht : t < 1 / 2) : halfFiltration t = ⊥ := if_pos ht

lemma halfFiltration_of_le {t : ℝ} (ht : 1 / 2 ≤ t) : halfFiltration t = ⊤ := if_neg (not_lt.2 ht)

/-- `halfFiltration` is right-continuous. -/
instance : halfFiltration.IsRightContinuous := by
  refine ⟨fun t => ?_⟩
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  rcases lt_or_ge t (1 / 2) with ht | ht
  · rw [halfFiltration_of_lt ht]
    refine iInf₂_le_of_le ((t + 1 / 2) / 2) (by linarith) ?_
    rw [halfFiltration_of_lt (by linarith)]
  · rw [halfFiltration_of_le ht]; exact le_top

/-- The fair coin on `Bool` is complete: every set is measurable. -/
instance : fairCoin.IsComplete := ⟨fun _ _ => MeasurableSet.of_discrete⟩

/-- The sign `±1` shown by a coin. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- The grid martingale `M_0 = 0`, `M_1 = ±1` on the grid `{0, 1}` (`T = 1`, `N = 1`). -/
def signMartingale : Fin 2 → Bool → ℝ := ![fun _ => 0, boolSign]

lemma isGridMartingale_signMartingale :
    IsGridMartingale fairCoin halfFiltration 1 1 signMartingale := by
  have h0 : gridTime 1 1 0 = 0 := by simp [gridTime]
  refine ⟨fun i => ?_, fun i => Integrable.of_finite, fun i => ?_⟩
  · fin_cases i
    · exact stronglyMeasurable_const
    · change StronglyMeasurable[halfFiltration (gridTime 1 1 1)] boolSign
      rw [halfFiltration_of_le (by simp [gridTime, stepSize]; norm_num)]
      exact (@measurable_from_top _ _ _ boolSign).stronglyMeasurable
  · fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, h0]
    rw [halfFiltration_of_lt (by norm_num), condExp_bot]
    have : ∫ x, signMartingale (Fin.succ 0) x ∂fairCoin = 0 := by
      rw [integral_fintype Integrable.of_finite]
      simp [Measure.real, fairCoin_singleton, signMartingale, boolSign]
    rw [this]
    rfl

/-- **The inclusion is strict.** On the complete space of a fair coin with the right-continuous
`halfFiltration`, the grid values `0, ±1` form a grid martingale on the grid `{0, 1}`, but their
step extension is not a martingale on `[0, 1]`: `𝓕_{1/2}` already reveals the coin. -/
theorem not_isMartingaleOn_stepExtension :
    IsGridMartingale fairCoin halfFiltration 1 1 signMartingale ∧
      ¬ IsMartingaleOn fairCoin halfFiltration 1 (stepExtension 1 1 signMartingale) := by
  refine ⟨isGridMartingale_signMartingale, fun h => ?_⟩
  have h1 := h.condExp (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  have hc1 : cellIndex 1 1 1 = 1 := by ext; simp [cellIndex, stepSize]
  have hc2 : cellIndex 1 1 (1 / 2) = 0 := by
    ext; simp [cellIndex, stepSize, Nat.floor_eq_zero]; norm_num
  simp only [stepExtension, hc1, hc2, halfFiltration_of_le (le_refl (1 / 2 : ℝ))] at h1
  have hm : StronglyMeasurable[⊤] (signMartingale 1) :=
    (@measurable_from_top _ _ _ (signMartingale 1)).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (fun s _ => MeasurableSet.of_discrete) hm
    Integrable.of_finite] at h1
  have h2 : fairCoin {b | signMartingale 1 b ≠ signMartingale 0 b} = 0 := ae_iff.1 h1
  have h3 : {b | signMartingale 1 b ≠ signMartingale 0 b} = Set.univ := by
    ext b; cases b <;> simp [signMartingale, boolSign]
  rw [h3, measure_univ] at h2
  exact one_ne_zero h2

end Strict

end Bridges

end MVFBSDE
