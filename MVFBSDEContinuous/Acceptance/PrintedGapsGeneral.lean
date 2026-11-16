/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.PrintedGapsPositive
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Proposition 2.4 read literally at `λ₀ > 0`: affine perturbations of adapted generators

PLACEHOLDER
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

namespace LiteralGeneral

/-- No `r + 1` vectors `w_l` of a space `E` of dimension `r` and functionals `ℓ_j` satisfy
`ℓ_j(w_l) = ζ_j` for `j ≤ l` and `ℓ_j(w_l) = 0` for `l < j` with every `ζ_j ≠ 0`: the matrix
`(ℓ_j(w_l))` would be triangular with a nonzero diagonal and have rank at most `r`. -/
theorem exists_eq_zero_of_triangular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ℓ : Fin (Module.finrank ℝ E + 1) → E →L[ℝ] ℝ)
    (w : Fin (Module.finrank ℝ E + 1) → E) (ζ : Fin (Module.finrank ℝ E + 1) → ℝ)
    (h : ∀ j l : Fin (Module.finrank ℝ E + 1), ℓ j (w l) = if (j : ℕ) ≤ l then ζ j else 0) :
    ∃ j, ζ j = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hli : ¬ LinearIndependent ℝ w := fun hli => by
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, l₀, hl₀⟩ := Fintype.not_linearIndependent_iff.1 hli
  set S := Finset.univ.filter fun l => g l ≠ 0
  have hS : S.Nonempty := ⟨l₀, by simp [S, hl₀]⟩
  set l' := S.max' hS
  have hl' : g l' ≠ 0 := by simpa [S] using S.max'_mem hS
  have hsum := congrArg (ℓ l') hg
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, h] at hsum
  rw [Finset.sum_eq_single l'] at hsum
  · simp only [le_refl, if_true] at hsum
    exact mul_ne_zero hl' (hne l') hsum
  · intro l _ hl
    split_ifs with hle
    · have hlt : l' < l := lt_of_le_of_ne (Fin.le_iff_val_le_val.2 hle) (Ne.symm hl)
      have hgl : g l = 0 := by
        by_contra hgl
        exact absurd (S.le_max' l (by simp [S, hgl])) (not_le.2 hlt)
      rw [hgl, zero_mul]
    · rw [mul_zero]
  · simp

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0} {n m d : ℕ}

/-- On a filtration with a driver `V` on `[0, T]` for the grid `π_{(r+2)N}`, not every
`ζ ∈ L²(𝓕_T)` has `t ↦ 𝔼[ζ | 𝓕_t]` on the last cell `[t_{N-1}, T)` of `π_N` affine in
`U_t - U_{t_{N-1}}` with coefficients that do not depend on `t`, for any process `U` with values in
a space of dimension `r`: the coordinates of `r + 1` increments of `V` inside the last cell would
be triangular against `r + 1` functionals (`exists_eq_zero_of_triangular`), while with positive
probability none of them vanishes (`LiteralZero.pos_all_ne_zero`). -/
theorem false_of_forall_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : ℝ} (hT0 : 0 < T) (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N)
    {U : ℝ → Ω → E} {V : ℝ → Ω → Vec d}
    (hV : Bridges.IsContinuousDriver P 𝓕 T
      ((N - 1) * (Module.finrank ℝ E + 2) + (Module.finrank ℝ E + 2)) V)
    (hrep : ∀ ζ : Ω → ℝ, MemL2At P (𝓕 T) ζ → ∃ (c : Ω → ℝ) (ℓ : Ω → E →L[ℝ] ℝ),
      ∀ t, gridTime T N (N - 1) ≤ t → t < T →
        P[ζ | 𝓕 t] =ᵐ[P] fun ω => c ω + ℓ ω (U t ω - U (gridTime T N (N - 1)) ω)) :
    False := by
  set r := Module.finrank ℝ E with hr
  set K := r + 2 with hK
  set Q := (N - 1) * K with hQ
  set N' := Q + K with hN'
  have hN'1 : 1 ≤ N' := by omega
  set a := gridTime T N (N - 1) with ha
  set s : ℕ → ℝ := fun l => gridTime T N' (Q + l) with hs
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNK : ((N' : ℕ) : ℝ) = N * K := by
    rw [hN', hQ]; push_cast [Nat.cast_sub hN]; ring
  have hQr : ((Q : ℕ) : ℝ) = (N - 1) * K := by
    rw [hQ]; push_cast [Nat.cast_sub hN]; ring
  have hKr : (0 : ℝ) < K := by positivity
  have hs0 : s 0 = a := by
    simp only [s, a, gridTime, stepSize, add_zero]
    rw [hNK, hQr, Nat.cast_sub hN, Nat.cast_one]
    field_simp
  have hτpos : 0 < stepSize T N' := div_pos hT0 (by exact_mod_cast hN'1)
  have hs_mono : Monotone s := fun l l' h => by
    simp only [s, gridTime]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h Q) hτpos.le
  have hsK : s K = T := Bridges.gridTime_self hN'1
  have hs_lt : ∀ l, l < K → s l < T := fun l hl => by
    rw [← hsK]
    simp only [s, gridTime]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_left hl Q) hτpos
  have hs_mem : ∀ l, l ≤ K → s l ∈ Set.Icc 0 T := fun l hl =>
    gridTime_mem_Icc hT0.le hN'1 (by omega)
  have ha_le : ∀ l, a ≤ s l := fun l => hs0 ▸ hs_mono (Nat.zero_le l)
  set o' : Fin d := ⟨0, hd⟩
  let pr : Vec d →L[ℝ] ℝ := EuclideanSpace.proj o'
  set ζ : ℕ → Ω → ℝ := fun j ω => V (s (j + 1)) ω o' - V (s j) ω o' with hζ_def
  have hVt : ∀ l, l ≤ K → MemL2At P (𝓕 (s l)) (V (s l)) := fun l hl =>
    hV.adaptedL2 _ (hs_mem l hl)
  have hD : ∀ j, (fun ω => pr (V (s (j + 1)) ω - V (s j) ω)) = ζ j := fun j => by
    funext ω; simp [pr, ζ]
  have hζ_meas : ∀ j, j < K → StronglyMeasurable[𝓕 (s (j + 1))] (ζ j) := fun j hj => by
    rw [← hD]
    exact pr.continuous.comp_stronglyMeasurable ((hVt (j + 1) (by omega)).1.sub
      ((hVt j hj.le).1.mono (𝓕.mono (hs_mono (Nat.le_succ j)))))
  have hDL2 : ∀ j, j < K → MemLp (fun ω => V (s (j + 1)) ω - V (s j) ω) 2 P := fun j hj =>
    (hVt (j + 1) (by omega)).2.sub (hVt j hj.le).2
  have hζ_L2 : ∀ j, j < K → MemLp (ζ j) 2 P := fun j hj => by
    rw [← hD]; exact pr.comp_memLp' (hDL2 j hj)
  have hζT : ∀ j, j < K → MemL2At P (𝓕 T) (ζ j) := fun j hj =>
    ⟨(hζ_meas j hj).mono (𝓕.mono (hs_mem (j + 1) (by omega)).2), hζ_L2 j hj⟩
  have hζ_after : ∀ j l, j + 1 ≤ l → l ≤ K → j < K → P[ζ j | 𝓕 (s l)] = ζ j :=
    fun j l hjl _ hj => condExp_of_stronglyMeasurable (𝓕.le _)
      ((hζ_meas j hj).mono (𝓕.mono (hs_mono hjl))) ((hζ_L2 j hj).integrable one_le_two)
  have hζ_before : ∀ j l, l ≤ j → j < K → P[ζ j | 𝓕 (s l)] =ᵐ[P] 0 := fun j l hlj hj => by
    have hl0 : 0 ≤ s l := (hs_mem l (by omega)).1
    have h1 := hV.martingale.condExp (s l) (s (j + 1)) hl0 (hs_mono (by omega))
      (hs_mem (j + 1) (by omega)).2
    have h2 := hV.martingale.condExp (s l) (s j) hl0 (hs_mono hlj) (hs_mem j hj.le).2
    have h3 := condExp_sub ((hVt (j + 1) (by omega)).2.integrable one_le_two)
      ((hVt j hj.le).2.integrable one_le_two) (𝓕 (s l))
    have h4 := pr.comp_condExp_comm (m := 𝓕 (s l)) ((hDL2 j hj).integrable one_le_two)
    have h5 : (⇑pr ∘ fun ω => V (s (j + 1)) ω - V (s j) ω) = ζ j := hD j
    rw [h5] at h4
    filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
    rw [← e4, Function.comp_apply,
      show (fun ω => V (s (j + 1)) ω - V (s j) ω) = V (s (j + 1)) - V (s j) from rfl, e3,
      Pi.sub_apply, e1, e2, sub_self, map_zero, Pi.zero_apply]
  have hcv : ∀ j, j < K → P[fun ω => ζ j ω ^ 2 | 𝓕 (s j)] =ᵐ[P] fun _ => stepSize T N' :=
    fun j hj => LiteralZero.condExp_sq_coord hT0.le hN'1 hV ⟨Q + j, by omega⟩ o'
  have hrep' : ∀ j : Fin (r + 1), ∃ (c : Ω → ℝ) (ℓ : Ω → E →L[ℝ] ℝ),
      ∀ t, a ≤ t → t < T → P[ζ j | 𝓕 t] =ᵐ[P] fun ω => c ω + ℓ ω (U t ω - U a ω) :=
    fun j => hrep (ζ j) (hζT j (by omega))
  choose c ℓ hcl using hrep'
  have hrel : ∀ᵐ ω ∂P, ∀ jl : Fin (r + 1) × Fin (r + 2),
      c jl.1 ω + ℓ jl.1 ω (U (s jl.2) ω - U a ω) =
        if (jl.1 : ℕ) + 1 ≤ jl.2 then ζ jl.1 ω else 0 := by
    rw [ae_all_iff]
    rintro ⟨j, l⟩
    have h1 := hcl j (s l) (ha_le l) (hs_lt l (by omega))
    dsimp only
    split_ifs with hjl
    · rw [hζ_after j l hjl (by omega) (by omega)] at h1
      filter_upwards [h1] with ω h
      exact h.symm
    · filter_upwards [h1, hζ_before j l (by omega) (by omega)] with ω h h'
      rw [← h, h']
      rfl
  have hall0 : ∀ᵐ ω ∂P, ∃ j : Fin (r + 1), ζ j ω = 0 := by
    filter_upwards [hrel] with ω h
    have hc0 : ∀ j : Fin (r + 1), c j ω = 0 := fun j => by
      have := h (j, 0)
      simpa [hs0] using this
    refine exists_eq_zero_of_triangular (fun j => ℓ j ω)
      (fun l => U (s (l + 1)) ω - U a ω) (fun j => ζ j ω) fun j l => ?_
    have := h (j, l.succ)
    simp only [Fin.val_succ, hc0 j, zero_add] at this
    rw [this]
    simp only [Nat.add_le_add_iff_right]
  obtain ⟨hpos, -⟩ := LiteralZero.pos_all_ne_zero (P := P) (𝓕 := 𝓕) hs_mono hτpos (r + 1)
    (fun j hj => (hζ_meas j (by omega)).measurable)
    (fun j hj => (hζ_L2 j (by omega)).integrable_sq) (fun j hj => hcv j (by omega))
  rw [ae_iff] at hall0
  refine hpos.ne' (measure_mono_null (fun ω hω => ?_) hall0)
  rintro ⟨j, hj⟩
  exact hω j j.isLt hj

/-- On a cell `[a, T]` where a martingale `M` on `[0, T]` is constant on `[a, T)`, if
`M_T - M_a = ξ + C + α(r)` almost surely with `C` and the linear map `α` measurable for `𝓕_a` and
`r` integrable, then `𝔼[ξ | 𝓕_t] = -C - α(𝔼[r | 𝓕_t])` for `t ∈ [a, T)`. -/
theorem rep_of_increment {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
    {T a : ℝ} (ha0 : 0 ≤ a) (haT : a < T) {M : ℝ → Ω → Vec m}
    (hMm : Bridges.IsMartingaleOn P 𝓕 T M) (hstep : ∀ t, a ≤ t → t < T → M t = M a)
    {ξ C : Ω → Vec m} {α : Ω → R →L[ℝ] Vec m} {r : Ω → R} (hξ : Integrable ξ P)
    (hC : StronglyMeasurable[𝓕 a] C) (hCi : Integrable C P) (hα : StronglyMeasurable[𝓕 a] α)
    (hr : Integrable r P)
    (key : (fun ω => M T ω - M a ω) =ᵐ[P] ξ + C + fun ω => α ω (r ω))
    {t : ℝ} (hat : a ≤ t) (htT : t < T) :
    P[ξ | 𝓕 t] =ᵐ[P] fun ω => -C ω - α ω (P[r | 𝓕 t] ω) := by
  have haI : a ∈ Set.Icc 0 T := ⟨ha0, haT.le⟩
  have hTI : T ∈ Set.Icc 0 T := ⟨ha0.trans haT.le, le_rfl⟩
  have ht0 : 0 ≤ t := ha0.trans hat
  have hle : 𝓕 a ≤ 𝓕 t := 𝓕.mono hat
  have hMT := hMm.integrable T hTI
  have hMa := hMm.integrable a haI
  have hαi : Integrable (fun ω => α ω (r ω)) P := by
    refine (((hMT.sub hMa).sub hξ).sub hCi).congr ?_
    filter_upwards [key] with ω hω
    simp only [Pi.sub_apply, Pi.add_apply] at hω ⊢
    rw [hω]
    abel
  have hF : P[fun ω => M T ω - M a ω | 𝓕 t] =ᵐ[P] 0 := by
    have h1 := condExp_sub hMT hMa (𝓕 t)
    have h2 : P[M a | 𝓕 t] = M a :=
      condExp_of_stronglyMeasurable (𝓕.le t) ((hMm.adapted a haI).mono hle) hMa
    filter_upwards [h1, hMm.condExp t T ht0 htT.le le_rfl] with ω e1 e2
    rw [show (fun ω => M T ω - M a ω) = M T - M a from rfl, e1, Pi.sub_apply, e2, h2,
      hstep t hat htT, sub_self, Pi.zero_apply]
  have hR := (condExp_congr_ae (m := 𝓕 t) key).symm.trans hF
  have hadd1 := condExp_add (hξ.add hCi) hαi (𝓕 t)
  have hadd2 := condExp_add hξ hCi (𝓕 t)
  have hCt : P[C | 𝓕 t] = C := condExp_of_stronglyMeasurable (𝓕.le t) (hC.mono hle) hCi
  have hpull : P[fun ω => α ω (r ω) | 𝓕 t] =ᵐ[P] fun ω => α ω (P[r | 𝓕 t] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (m := 𝓕 t) (μ := P)
      (ContinuousLinearMap.id ℝ (R →L[ℝ] Vec m)) (f := α) (g := r) (hα.mono hle) hαi hr
  filter_upwards [hR, hadd1, hadd2, hpull] with ω r1 a1 a2 p1
  rw [a1, Pi.add_apply, a2, Pi.add_apply, hCt, p1, Pi.zero_apply] at r1
  calc P[ξ | 𝓕 t] ω = (P[ξ | 𝓕 t] ω + C ω + α ω (P[r | 𝓕 t] ω)) - C ω
        - α ω (P[r | 𝓕 t] ω) := by abel
    _ = -C ω - α ω (P[r | 𝓕 t] ω) := by rw [r1]; abel

/-- On a filtration with a driver `V` on `[0, T]` for the grid `π_{(r+2)N}`, where `r` is the
dimension of a space `R`, and a fixed integrable `r : Ω → R`, some `ζ ∈ L²(𝓕_T)` admits no
martingale `M` on `[0, T]` constant on the last cell `[t_{N-1}, T)` of `π_N` with
`M_T - M_{t_{N-1}} = ζ e_o + C + α(r)` almost surely for some `C` and some linear map `α`
measurable for `𝓕_{t_{N-1}}`: by `rep_of_increment`, `𝔼[ζ | 𝓕_t]` would be affine in
`𝔼[r | 𝓕_t] - 𝔼[r | 𝓕_{t_{N-1}}]` on the last cell for every `ζ`, which `false_of_forall_rep`
excludes. -/
theorem false_of_lastCell {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [CompleteSpace R] [FiniteDimensional ℝ R] {T : ℝ} (hT0 : 0 < T) (hd : 0 < d) {N : ℕ}
    (hN : 1 ≤ N) {V : ℝ → Ω → Vec d}
    (hV : Bridges.IsContinuousDriver P 𝓕 T
      ((N - 1) * (Module.finrank ℝ R + 2) + (Module.finrank ℝ R + 2)) V)
    (o : Fin m) {r : Ω → R} (hr : Integrable r P)
    (hlast : ∀ ζ : Ω → ℝ, MemL2At P (𝓕 T) ζ → ∃ (M : ℝ → Ω → Vec m) (C : Ω → Vec m)
      (α : Ω → R →L[ℝ] Vec m), Bridges.IsMartingaleOn P 𝓕 T M ∧
      (∀ t, gridTime T N (N - 1) ≤ t → t < T → M t = M (gridTime T N (N - 1))) ∧
      StronglyMeasurable[𝓕 (gridTime T N (N - 1))] C ∧ Integrable C P ∧
      StronglyMeasurable[𝓕 (gridTime T N (N - 1))] α ∧
      (fun ω => M T ω - M (gridTime T N (N - 1)) ω) =ᵐ[P]
        (fun ω => ζ ω • EuclideanSpace.single o (1 : ℝ)) + C + fun ω => α ω (r ω)) :
    False := by
  set a := gridTime T N (N - 1) with ha
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : 0 ≤ a := (gridTime_mem_Icc hT0.le hN (Nat.sub_le N 1)).1
  have haT : a < T := by
    have h1 : a = T - T / N := by
      simp only [a, gridTime, stepSize]
      rw [Nat.cast_sub hN, Nat.cast_one]
      field_simp
    rw [h1]
    linarith [div_pos hT0 hN']
  refine false_of_forall_rep hT0 hd hN hV (U := fun t => P[r | 𝓕 t]) fun ζ hζ => ?_
  obtain ⟨M, C, α, hMm, hstep, hC, hCi, hα, key⟩ := hlast ζ hζ
  have hξ : Integrable (fun ω => ζ ω • EuclideanSpace.single o (1 : ℝ)) P :=
    (hζ.2.integrable one_le_two).smul_const _
  refine ⟨fun ω => -C ω o - α ω (P[r | 𝓕 a] ω) o,
    fun ω => -((EuclideanSpace.proj o : Vec m →L[ℝ] ℝ).comp (α ω)), fun t hat htT => ?_⟩
  have hv := rep_of_increment ha0 haT hMm hstep hξ hC hCi hα hr key hat htT
  have hc := (EuclideanSpace.proj o : Vec m →L[ℝ] ℝ).comp_condExp_comm (m := 𝓕 t) hξ
  have hfun : (⇑(EuclideanSpace.proj o : Vec m →L[ℝ] ℝ) ∘
      fun ω => ζ ω • EuclideanSpace.single o (1 : ℝ)) = ζ := by
    funext ω; simp
  rw [hfun] at hc
  filter_upwards [hv, hc] with ω h1 h2
  rw [← h2, Function.comp_apply, h1]
  simp only [map_sub, map_neg, neg_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  ring


section AffinePerturbation

/-- The values on the last cell of the random coefficients that multiply one coefficient of the
generator `g(ω, x, ν) = ∑ₖ κₖ(ν) (Γₖ(ω) x + cₖ(ω))`: `Γₖ`, `Γₖ` composed with `H ↦ H ΔW`,
`Γₖ` composed with the random linear part of the state, and `cₖ`. -/
abbrev CellData (n m d : ℕ) : Type :=
  (Vec n →L[ℝ] Vec m) × (Mat n d →L[ℝ] Vec m) × (Triple n m d →L[ℝ] Vec m) × Vec m

/-- The random data on the last cell that enter the increment of `M` linearly: the increment
`ΔW` of the driver, the random linear part of the state `X_T`, the data of `CellData` for each
coefficient of `g`, and the random linear part of `f`. -/
abbrev NoiseSpace (n m d : ℕ) (ι : Type) : Type :=
  Vec d × (Triple n m d →L[ℝ] Vec n) × (ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m)

/-- The map `H ↦ H w` from `ℝ^{n×d}` to `ℝ^n`. -/
def mulVecAt (w : Vec d) : Mat n d →L[ℝ] Vec n := (Mat.mulVecL (k := n) (l := d)).flip w

@[simp] lemma mulVecAt_apply (w : Vec d) (H : Mat n d) : mulVecAt w H = Mat.mulVec H w := rfl

lemma continuous_mulVecAt : Continuous (mulVecAt (n := n) (d := d)) :=
  (Mat.mulVecL (k := n) (l := d)).flip.continuous

lemma norm_mulVecAt_le (w : Vec d) :
    ‖mulVecAt (n := n) w‖ ≤ ‖(Mat.mulVecL (k := n) (l := d)).flip‖ * ‖w‖ :=
  (Mat.mulVecL (k := n) (l := d)).flip.le_opNorm w

/-- The random linear part `θ ↦ τ λ B θ + λ (S θ) w` of the state at the end of a cell. -/
def lastQ (τ lam : ℝ) (B : Triple n m d →L[ℝ] Vec n) (S : Triple n m d →L[ℝ] Mat n d)
    (w : Vec d) : Triple n m d →L[ℝ] Vec n :=
  (τ * lam) • B + lam • (mulVecAt w).comp S

lemma lastQ_apply (τ lam : ℝ) (B : Triple n m d →L[ℝ] Vec n) (S : Triple n m d →L[ℝ] Mat n d)
    (w : Vec d) (θ : Triple n m d) :
    lastQ τ lam B S w θ = (τ * lam) • B θ + lam • Mat.mulVec (S θ) w := rfl

/-- The point of `NoiseSpace` built from the increment `w` of the driver, the values `B`, `S`,
`F` of the random linear parts of `b`, `σ`, `f` and the coefficients `Γₖ`, `cₖ`. -/
def noiseOf {ι : Type} (τ lam : ℝ) (w : Vec d) (B : Triple n m d →L[ℝ] Vec n)
    (S : Triple n m d →L[ℝ] Mat n d) (F : Triple n m d →L[ℝ] Vec m)
    (Γ : ι → Vec n →L[ℝ] Vec m) (c : ι → Vec m) : NoiseSpace n m d ι :=
  (w, lastQ τ lam B S w,
    fun k => (Γ k, (Γ k).comp (mulVecAt w), (Γ k).comp (lastQ τ lam B S w), c k), F)

/-- The linear map on `CellData` of the terms of `g` that depend on the state at the start of the
last cell: `(γ, γ', γ'', v) ↦ γ X̂ + γ' Ĥ + γ'' θ`. -/
def cellCoef (Xh : Vec n) (Hh : Mat n d) (θ : Triple n m d) : CellData n m d →L[ℝ] Vec m :=
  (ContinuousLinearMap.apply ℝ (Vec m) Xh).comp (ContinuousLinearMap.fst ℝ _ _)
  + (ContinuousLinearMap.apply ℝ (Vec m) Hh).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  + (ContinuousLinearMap.apply ℝ (Vec m) θ).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The last component `v` of a point of `CellData`. -/
def cellConst : CellData n m d →L[ℝ] Vec m :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The four projections of `NoiseSpace`. -/
def nsW (ι : Type) : NoiseSpace n m d ι →L[ℝ] Vec d :=
  ContinuousLinearMap.fst ℝ (Vec d)
    ((Triple n m d →L[ℝ] Vec n) × (ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m))

/-- The second projection of `NoiseSpace`. -/
def nsQ (ι : Type) : NoiseSpace n m d ι →L[ℝ] (Triple n m d →L[ℝ] Vec n) :=
  (ContinuousLinearMap.fst ℝ (Triple n m d →L[ℝ] Vec n)
    ((ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m))).comp
  (ContinuousLinearMap.snd ℝ (Vec d)
    ((Triple n m d →L[ℝ] Vec n) × (ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m)))

/-- The third projection of `NoiseSpace`, followed by the evaluation at `k`. -/
def nsCell {ι : Type} (k : ι) : NoiseSpace n m d ι →L[ℝ] CellData n m d :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => CellData n m d) k).comp
  ((ContinuousLinearMap.fst ℝ (ι → CellData n m d) (Triple n m d →L[ℝ] Vec m)).comp
  ((ContinuousLinearMap.snd ℝ (Triple n m d →L[ℝ] Vec n)
    ((ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m))).comp
  (ContinuousLinearMap.snd ℝ (Vec d)
    ((Triple n m d →L[ℝ] Vec n) × (ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m)))))

/-- The fourth projection of `NoiseSpace`. -/
def nsF (ι : Type) : NoiseSpace n m d ι →L[ℝ] (Triple n m d →L[ℝ] Vec m) :=
  (ContinuousLinearMap.snd ℝ (ι → CellData n m d) (Triple n m d →L[ℝ] Vec m)).comp
  ((ContinuousLinearMap.snd ℝ (Triple n m d →L[ℝ] Vec n)
    ((ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m))).comp
  (ContinuousLinearMap.snd ℝ (Vec d)
    ((Triple n m d →L[ℝ] Vec n) × (ι → CellData n m d) × (Triple n m d →L[ℝ] Vec m))))

@[simp] lemma nsW_apply (ι : Type) (p : NoiseSpace n m d ι) : nsW ι p = p.1 := rfl
@[simp] lemma nsQ_apply (ι : Type) (p : NoiseSpace n m d ι) : nsQ ι p = p.2.1 := rfl
@[simp] lemma nsCell_apply {ι : Type} (k : ι) (p : NoiseSpace n m d ι) :
    nsCell k p = p.2.2.1 k := rfl
@[simp] lemma nsF_apply (ι : Type) (p : NoiseSpace n m d ι) : nsF ι p = p.2.2.2 := rfl

@[simp] lemma cellCoef_apply (Xh : Vec n) (Hh : Mat n d) (θ : Triple n m d)
    (p : CellData n m d) : cellCoef Xh Hh θ p = p.1 Xh + p.2.1 Hh + p.2.2.1 θ := rfl
@[simp] lemma cellConst_apply (p : CellData n m d) : cellConst p = p.2.2.2 := rfl

/-- The linear map on `NoiseSpace` that gives the increment of `M` over the last cell, up to the
terminal source and a term measurable at the start of the cell, for the state
`q = (Ĥ, Z, θ, X̂)` at the start of the cell and the coefficients `κ` of `g`. -/
def lastCoef {ι : Type} [Fintype ι] (G : Matrix (Fin m) (Fin n) ℝ) (lam τ : ℝ) (κ : ι → ℝ)
    (q : Mat n d × Mat m d × Triple n m d × Vec n) : NoiseSpace n m d ι →L[ℝ] Vec m :=
  ((((1 - lam) • LiteralZero.matL G).comp (Mat.mulVecL q.1) - Mat.mulVecL q.2.1).comp (nsW ι)
  + (((1 - lam) • LiteralZero.matL G).comp
      (ContinuousLinearMap.apply ℝ (Vec n) q.2.2.1)).comp (nsQ ι))
  + (lam • ∑ k, κ k • (cellCoef q.2.2.2 q.1 q.2.2.1 + cellConst).comp (nsCell k)
  + (τ * lam) • (ContinuousLinearMap.apply ℝ (Vec m) q.2.2.1).comp (nsF ι))

lemma lastCoef_apply {ι : Type} [Fintype ι] (G : Matrix (Fin m) (Fin n) ℝ) (lam τ : ℝ)
    (κ : ι → ℝ) (q : Mat n d × Mat m d × Triple n m d × Vec n) (p : NoiseSpace n m d ι) :
    lastCoef G lam τ κ q p =
      (1 - lam) • Matrix.toEuclideanLin G (Mat.mulVec q.1 p.1) - Mat.mulVec q.2.1 p.1
      + (1 - lam) • Matrix.toEuclideanLin G (p.2.1 q.2.2.1)
      + (lam • ∑ k, κ k • ((p.2.2.1 k).1 q.2.2.2 + (p.2.2.1 k).2.1 q.1
          + (p.2.2.1 k).2.2.1 q.2.2.1 + (p.2.2.1 k).2.2.2)
      + (τ * lam) • p.2.2.2 q.2.2.1) := by
  simp only [lastCoef, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.sum_apply, nsW_apply, nsQ_apply, nsCell_apply, nsF_apply,
    cellCoef_apply, cellConst_apply, ContinuousLinearMap.apply_apply, Mat.mulVecL_apply,
    LiteralZero.matL_apply]

lemma continuous_lastCoef {ι : Type} [Fintype ι] (G : Matrix (Fin m) (Fin n) ℝ) (lam τ : ℝ)
    (κ : ι → ℝ) : Continuous (lastCoef (d := d) G lam τ κ) := by
  unfold lastCoef cellCoef
  fun_prop

end AffinePerturbation

end LiteralGeneral

end MVFBSDE
