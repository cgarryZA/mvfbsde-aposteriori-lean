/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.PrintedGapsPositive
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Proposition 2.4 read literally at `λ₀ > 0`: affine perturbations of adapted generators

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) read literally,
`PaperSpec.moc_bwd_imp_literal`, has a hypothesis that fails at `λ₀ = 0` for every generator
(`Acceptance.moc_bwd_imp_literal_hypothesis_zero`) and at every `λ₀` for adapted generators whose
terminal function is affine in the state with deterministic coefficients
(`Acceptance.moc_bwd_imp_literal_hypothesis_affine`). This file shows that it fails at every `λ₀`
for the generators of `LiteralGeneral.IsAffinePerturbation`: an adapted generator with (H.1)(2)
and the part of (H.1)(3) on the coefficients, plus terms `B θ`, `S θ`, `F θ` in `b`, `σ`, `f`
linear in the state with bounded random coefficients that need not be adapted, with a terminal
function `g(ω, x, ν) = ∑ₖ κₖ(ν) (Γₖ(ω) x + cₖ(ω))` for a fixed finite family of random `Γₖ`,
`cₖ`. The class contains the adapted generators with affine terminal function
(`LiteralGeneral.isAffinePerturbation_of_affine`). For such generators the proposition read
literally holds, its hypothesis being void (`Acceptance.moc_bwd_imp_literal_of_affinePerturbation`).
Generators whose terminal function is not affine in the state, or whose coefficients depend on the
state through non-adapted terms that are not linear, or on the law through random terms of
infinite rank, are not covered here.

* `LiteralGeneral.false_of_forall_rep`: for a process `U` with values in a space of dimension
  `r` and a driver for the grid `π_{(r+2)N}`, not every `ζ ∈ L²(𝓕_T)` has `𝔼[ζ | 𝓕_t]` affine in
  `U_t - U_{t_{N-1}}` on the last cell, with coefficients that do not depend on `t`.
* `LiteralGeneral.false_of_lastCell`: no fixed integrable `r` makes the last increment of a
  martingale constant on the last cell equal to `ζ e_o + C + α(r)`, with `C`, `α` measurable at
  the start of the cell, for every `ζ ∈ L²(𝓕_T)`.
* `LiteralGeneral.lastCell_affinePerturbation`: for the generators of the class, a literal
  solution for the terminal source `ζ e_o` has such an increment, with
  `r = LiteralGeneral.lastNoise …`, which depends on neither `ζ` nor the solution.
-/

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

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

/-- The state at the start of the last cell that enters `lastCoef`: `(Ĥ, Z, θ, X̂, s)`, where
`s` multiplies the constant terms. -/
abbrev CellState (n m d : ℕ) : Type := Mat n d × Mat m d × Triple n m d × Vec n × ℝ

/-- The bilinear expression of the increment of `M` over the last cell, up to the terminal source
and a term measurable at the start of the cell, in the state `q` at the start of the cell and the
random data `p` on the cell, for the coefficients `κ` of `g`. -/
def coefFun {ι : Type} [Fintype ι] (G : Matrix (Fin m) (Fin n) ℝ) (lam τ : ℝ) (κ : ι → ℝ)
    (q : CellState n m d) (p : NoiseSpace n m d ι) : Vec m :=
  (1 - lam) • Matrix.toEuclideanLin G (Mat.mulVecL q.1 p.1) - Mat.mulVecL q.2.1 p.1
    + (1 - lam) • Matrix.toEuclideanLin G (p.2.1 q.2.2.1)
    + lam • ∑ k, κ k • ((p.2.2.1 k).1 q.2.2.2.1 + (p.2.2.1 k).2.1 q.1
        + (p.2.2.1 k).2.2.1 q.2.2.1 + q.2.2.2.2 • (p.2.2.1 k).2.2.2)
    + (τ * lam) • p.2.2.2 q.2.2.1

section CoefFun

variable {ι : Type} [Fintype ι] (G : Matrix (Fin m) (Fin n) ℝ) (lam τ : ℝ) (κ : ι → ℝ)

lemma coefFun_add_left (q q' : CellState n m d) (p : NoiseSpace n m d ι) :
    coefFun G lam τ κ (q + q') p = coefFun G lam τ κ q p + coefFun G lam τ κ q' p := by
  simp only [coefFun, Prod.fst_add, Prod.snd_add, map_add, add_apply, add_smul, smul_add,
    Finset.sum_add_distrib]
  abel

omit [Fintype ι] in
lemma sum_smul_smul_comm [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ)
    (v : ι → E) : ∑ k, κ k • (c • v k) = c • ∑ k, κ k • v k := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

lemma coefFun_smul_left (c : ℝ) (q : CellState n m d) (p : NoiseSpace n m d ι) :
    coefFun G lam τ κ (c • q) p = c • coefFun G lam τ κ q p := by
  have hk : ∀ k, (p.2.2.1 k).1 (c • q).2.2.2.1 + (p.2.2.1 k).2.1 (c • q).1
      + (p.2.2.1 k).2.2.1 (c • q).2.2.1 + (c • q).2.2.2.2 • (p.2.2.1 k).2.2.2
      = c • ((p.2.2.1 k).1 q.2.2.2.1 + (p.2.2.1 k).2.1 q.1
      + (p.2.2.1 k).2.2.1 q.2.2.1 + q.2.2.2.2 • (p.2.2.1 k).2.2.2) := fun k => by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, mul_smul, smul_add]
  simp only [coefFun]
  simp only [hk, sum_smul_smul_comm]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply]
  module

lemma coefFun_add_right (q : CellState n m d) (p p' : NoiseSpace n m d ι) :
    coefFun G lam τ κ q (p + p') = coefFun G lam τ κ q p + coefFun G lam τ κ q p' := by
  simp only [coefFun, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_apply, smul_add,
    Finset.sum_add_distrib]
  abel

lemma coefFun_smul_right (c : ℝ) (q : CellState n m d) (p : NoiseSpace n m d ι) :
    coefFun G lam τ κ q (c • p) = c • coefFun G lam τ κ q p := by
  have hk : ∀ k, ((c • p).2.2.1 k).1 q.2.2.2.1 + ((c • p).2.2.1 k).2.1 q.1
      + ((c • p).2.2.1 k).2.2.1 q.2.2.1 + q.2.2.2.2 • ((c • p).2.2.1 k).2.2.2
      = c • ((p.2.2.1 k).1 q.2.2.2.1 + (p.2.2.1 k).2.1 q.1
      + (p.2.2.1 k).2.2.1 q.2.2.1 + q.2.2.2.2 • (p.2.2.1 k).2.2.2) := fun k => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_apply, smul_add]
    rw [smul_comm q.2.2.2.2 c]
  simp only [coefFun]
  simp only [hk, sum_smul_smul_comm]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply]
  module

/-- `coefFun` as a bilinear map. -/
def coefLin : CellState n m d →ₗ[ℝ] NoiseSpace n m d ι →ₗ[ℝ] Vec m :=
  LinearMap.mk₂ ℝ (coefFun G lam τ κ) (coefFun_add_left G lam τ κ) (coefFun_smul_left G lam τ κ)
    (coefFun_add_right G lam τ κ) (coefFun_smul_right G lam τ κ)

/-- `coefFun` at a state `q` as a continuous linear map. -/
def lastCoef (q : CellState n m d) : NoiseSpace n m d ι →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap (coefLin G lam τ κ q)

@[simp] lemma lastCoef_apply (q : CellState n m d) (p : NoiseSpace n m d ι) :
    lastCoef G lam τ κ q p = coefFun G lam τ κ q p := rfl

lemma continuous_lastCoef : Continuous (lastCoef (d := d) G lam τ κ) := by
  let L : CellState n m d →ₗ[ℝ] (NoiseSpace n m d ι →L[ℝ] Vec m) :=
    (LinearMap.toContinuousLinearMap :
        (NoiseSpace n m d ι →ₗ[ℝ] Vec m) ≃ₗ[ℝ] (NoiseSpace n m d ι →L[ℝ] Vec m)).toLinearMap
      ∘ₗ coefLin (d := d) G lam τ κ
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := CellState n m d)
    (F' := NoiseSpace n m d ι →L[ℝ] Vec m) L

end CoefFun

end AffinePerturbation


section Instantiation

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0}

/-- A generator `gen` that differs from an adapted generator `gen₀` with (H.1)(2) and the part
of (H.1)(3) on the coefficients by terms linear in the state with bounded random coefficients,
`b = b₀ + B θ`, `σ = σ₀ + S θ`, `f = f₀ + F θ` almost surely, and whose terminal function is
affine in the state with coefficients in a fixed finite family,
`g(ω, x, ν) = ∑ₖ κₖ(ν) (Γₖ(ω) x + cₖ(ω))` almost surely, with bounded `Γₖ` and integrable `cₖ`.
The coefficients `B`, `S`, `F`, `Γₖ`, `cₖ` need not be adapted. -/
structure IsAffinePerturbation (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    (gen gen₀ : Generator Ω n m d) (L K : ℝ) {ι : Type} [Fintype ι]
    (B : Ω → ℝ → Triple n m d →L[ℝ] Vec n) (S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d)
    (F : Ω → ℝ → Triple n m d →L[ℝ] Vec m) (Γ : ι → Ω → Vec n →L[ℝ] Vec m)
    (c : ι → Ω → Vec m) : Prop where
  adapted : gen₀.IsAdapted 𝓕 T
  lipschitz : LipschitzH1 P T gen₀ L
  integrable : CoeffIntegrability P 𝓕 T gen₀
  meas_B : ∀ t, StronglyMeasurable fun ω => B ω t
  meas_S : ∀ t, StronglyMeasurable fun ω => S ω t
  meas_F : ∀ t, StronglyMeasurable fun ω => F ω t
  meas_Γ : ∀ k, StronglyMeasurable (Γ k)
  integrable_c : ∀ k, Integrable (c k) P
  bound_B : ∀ ω t, ‖B ω t‖ ≤ K
  bound_S : ∀ ω t, ‖S ω t‖ ≤ K
  bound_F : ∀ ω t, ‖F ω t‖ ≤ K
  bound_Γ : ∀ k ω, ‖Γ k ω‖ ≤ K
  b_eq : ∀ᵐ ω ∂P, ∀ t θ μ, gen.b ω t θ μ = gen₀.b ω t θ μ + B ω t θ
  σ_eq : ∀ᵐ ω ∂P, ∀ t θ μ, gen.σ ω t θ μ = gen₀.σ ω t θ μ + S ω t θ
  f_eq : ∀ᵐ ω ∂P, ∀ t θ μ, gen.f ω t θ μ = gen₀.f ω t θ μ + F ω t θ
  g_eq : ∀ ν ∈ P2 (Vec n), ∃ κ : ι → ℝ, ∀ᵐ ω ∂P, ∀ x,
    gen.g ω x ν = ∑ k, κ k • (Γ k ω x + c k ω)

/-- The random data `noiseOf` on the last cell `[t_{N-1}, T]` of `π_N`. -/
def lastNoise {ι : Type} (T : ℝ) (N : ℕ) (lam : ℝ) (W : ℝ → Ω → Vec d)
    (B : Ω → ℝ → Triple n m d →L[ℝ] Vec n) (S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d)
    (F : Ω → ℝ → Triple n m d →L[ℝ] Vec m) (Γ : ι → Ω → Vec n →L[ℝ] Vec m)
    (c : ι → Ω → Vec m) (ω : Ω) : NoiseSpace n m d ι :=
  noiseOf (stepSize T N) lam (W T ω - W (gridTime T N (N - 1)) ω) (B ω (gridTime T N (N - 1)))
    (S ω (gridTime T N (N - 1))) (F ω (gridTime T N (N - 1))) (fun k => Γ k ω) (fun k => c k ω)

omit [IsProbabilityMeasure P] in
lemma mulVec_smul_left {k l : ℕ} (a : ℝ) (z : Mat k l) (w : Vec l) :
    Mat.mulVec (a • z) w = a • Mat.mulVec z w := by
  rw [← Mat.mulVecL_apply, map_smul, smul_apply, Mat.mulVecL_apply]

lemma integrable_of_norm_le {E : Type*} [NormedAddCommGroup E] {f : Ω → E} {K : ℝ}
    (hf : StronglyMeasurable f) (hK : ∀ ω, ‖f ω‖ ≤ K) : Integrable f P :=
  Integrable.mono' (integrable_const K) hf.aestronglyMeasurable (ae_of_all _ hK)

/-- The data `noiseOf` built from an integrable increment and bounded measurable coefficients,
with integrable `cₖ`, is integrable. -/
theorem integrable_noiseOf {ι : Type} [Fintype ι] (τ lam : ℝ) {K : ℝ} {w : Ω → Vec d}
    {B : Ω → Triple n m d →L[ℝ] Vec n} {S : Ω → Triple n m d →L[ℝ] Mat n d}
    {F : Ω → Triple n m d →L[ℝ] Vec m} {Γ : ι → Ω → Vec n →L[ℝ] Vec m} {c : ι → Ω → Vec m}
    (hw : Integrable w P) (hwm : StronglyMeasurable w) (hB : StronglyMeasurable B)
    (hS : StronglyMeasurable S) (hF : StronglyMeasurable F)
    (hΓ : ∀ k, StronglyMeasurable (Γ k)) (hc : ∀ k, Integrable (c k) P)
    (bB : ∀ ω, ‖B ω‖ ≤ K) (bS : ∀ ω, ‖S ω‖ ≤ K) (bF : ∀ ω, ‖F ω‖ ≤ K)
    (bΓ : ∀ k ω, ‖Γ k ω‖ ≤ K) :
    Integrable (fun ω => noiseOf τ lam (w ω) (B ω) (S ω) (F ω) (fun k => Γ k ω)
      (fun k => c k ω)) P := by
  set A := ‖(Mat.mulVecL (k := n) (l := d)).flip‖ with hA
  have hA0 : 0 ≤ A := ContinuousLinearMap.opNorm_nonneg _
  have hcont : Continuous fun p : Vec d × (Triple n m d →L[ℝ] Mat n d) =>
      (mulVecAt (n := n) p.1).comp p.2 :=
    (continuous_mulVecAt.comp continuous_fst).clm_comp continuous_snd
  have hMm : StronglyMeasurable fun ω => (mulVecAt (n := n) (w ω)).comp (S ω) := by
    have := hcont.comp_stronglyMeasurable (hwm.prodMk hS)
    simpa only [Function.comp_def] using this
  have hMb : ∀ ω, ‖(mulVecAt (n := n) (w ω)).comp (S ω)‖ ≤ A * ‖w ω‖ * K := fun ω =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_mulVecAt_le _) (bS ω) (norm_nonneg _)
        (mul_nonneg hA0 (norm_nonneg _)))
  have hMi : Integrable (fun ω => (mulVecAt (n := n) (w ω)).comp (S ω)) P :=
    Integrable.mono' ((hw.norm.const_mul A).mul_const K) hMm.aestronglyMeasurable
      (ae_of_all _ hMb)
  have hQm : StronglyMeasurable fun ω => lastQ τ lam (B ω) (S ω) (w ω) :=
    (hB.const_smul (τ * lam)).add (hMm.const_smul lam)
  have hQi : Integrable (fun ω => lastQ τ lam (B ω) (S ω) (w ω)) P :=
    ((integrable_of_norm_le (P := P) hB bB).smul (τ * lam)).add (hMi.smul lam)
  refine hw.prodMk (hQi.prodMk (Integrable.prodMk ?_ (integrable_of_norm_le (P := P) hF bF)))
  refine Integrable.of_eval fun k => ?_
  have h1 : Integrable (fun ω => (Γ k ω).comp (mulVecAt (n := n) (w ω))) P := by
    have hc1 : Continuous fun p : (Vec n →L[ℝ] Vec m) × Vec d =>
        p.1.comp (mulVecAt (n := n) p.2) :=
      continuous_fst.clm_comp (continuous_mulVecAt.comp continuous_snd)
    have hm1 : StronglyMeasurable fun ω => (Γ k ω).comp (mulVecAt (n := n) (w ω)) := by
      have := hc1.comp_stronglyMeasurable ((hΓ k).prodMk hwm)
      simpa only [Function.comp_def] using this
    refine Integrable.mono' ((hw.norm.const_mul A).const_mul K) hm1.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (bΓ k ω) (norm_mulVecAt_le _) (norm_nonneg _)
        ((norm_nonneg _).trans (bΓ k ω)))
  have h2 : Integrable (fun ω => (Γ k ω).comp (lastQ τ lam (B ω) (S ω) (w ω))) P := by
    have hc2 : Continuous fun p : (Vec n →L[ℝ] Vec m) × (Triple n m d →L[ℝ] Vec n) =>
        p.1.comp p.2 :=
      continuous_fst.clm_comp continuous_snd
    have hm2 : StronglyMeasurable fun ω => (Γ k ω).comp (lastQ τ lam (B ω) (S ω) (w ω)) := by
      have := hc2.comp_stronglyMeasurable ((hΓ k).prodMk hQm)
      simpa only [Function.comp_def] using this
    refine Integrable.mono' (hQi.norm.const_mul K) hm2.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (bΓ k ω) le_rfl (norm_nonneg _) ((norm_nonneg _).trans (bΓ k ω)))
  exact (integrable_of_norm_le (P := P) (hΓ k) (bΓ k)).prodMk (h1.prodMk (h2.prodMk (hc k)))

/-- On the last cell `[t_{N-1}, T]` of a grid, for a generator of the class
`IsAffinePerturbation`, a literal solution of (2.3) at any `λ` for the sources
`termSource N o ζ` has `M_T - M_{t_{N-1}} = ζ e_o + C + α(r)` almost surely, with `C` and the
linear map `α` measurable for `𝓕_{t_{N-1}}` and `r = lastNoise …` a random variable that does
not depend on `ζ` or on the solution. -/
theorem lastCell_affinePerturbation {T : ℝ} (hT0 : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {W : ℝ → Ω → Vec d} (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n)
    {gen gen₀ : Generator Ω n m d} {L K : ℝ} {ι : Type} [Fintype ι]
    {B : Ω → ℝ → Triple n m d →L[ℝ] Vec n} {S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d}
    {F : Ω → ℝ → Triple n m d →L[ℝ] Vec m} {Γ : ι → Ω → Vec n →L[ℝ] Vec m}
    {c : ι → Ω → Vec m} (hcls : IsAffinePerturbation P 𝓕 T gen gen₀ L K B S F Γ c)
    (o : Fin m) (ζ : Ω → ℝ) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    {M : ℝ → Ω → Vec m} (hlit : Bridges.LiteralInSN P 𝓕 T N W X Y Z M)
    (hs : SolvesLambda P T N G β₁ β₂ lam ξ₀ gen (LiteralZero.termSource N o ζ)
      (Bridges.gridValues T N W) (Bridges.literalTuple T N X Y Z M)) :
    ∃ (C : Ω → Vec m) (α : Ω → NoiseSpace n m d ι →L[ℝ] Vec m),
      StronglyMeasurable[𝓕 (gridTime T N (N - 1))] C ∧ Integrable C P ∧
      StronglyMeasurable[𝓕 (gridTime T N (N - 1))] α ∧
      (fun ω => M T ω - M (gridTime T N (N - 1)) ω) =ᵐ[P]
        (fun ω => ζ ω • EuclideanSpace.single o (1 : ℝ)) + C +
          fun ω => α ω (lastNoise T N lam W B S F Γ c ω) := by
  set a := gridTime T N (N - 1) with ha
  set τ := stepSize T N with hτ
  set u := Bridges.literalTuple T N X Y Z M with hu
  have hTN : gridTime T N N = T := Bridges.gridTime_self hN
  set i : Fin N := ⟨N - 1, by omega⟩ with hi_def
  have hsucc : gridTime T N ((i.succ : Fin (N + 1)) : ℕ) = T := by
    rw [← hTN, Fin.val_succ]; congr 1; simp only [i]; omega
  have hcast : gridTime T N ((i.castSucc : Fin (N + 1)) : ℕ) = a := rfl
  have hlast : gridTime T N ((Fin.last N : Fin (N + 1)) : ℕ) = T := hTN
  have hi : gridTime T N (i : ℕ) = a := rfl
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : 0 ≤ a := (gridTime_mem_Icc hT0.le hN (Nat.sub_le N 1)).1
  have haT : a < T := by
    have h1 : a = T - T / N := by
      simp only [a, gridTime, stepSize]
      rw [Nat.cast_sub hN, Nat.cast_one]
      field_simp
    rw [h1]
    linarith [div_pos hT0 hN']
  have haI : a ∈ Set.Icc 0 T := ⟨ha0, haT.le⟩
  have hXa := hlit.X_L2 a haI
  have hYa := hlit.Y_L2 a haI
  have hZa := hlit.Z_L2 a haI
  have huA : u.IsAdaptedL2 P 𝓕 T N := (hlit.inSN hT0.le hN).isAdaptedL2
  obtain ⟨θ, hθ_def⟩ : ∃ θ : Ω → Triple n m d, θ = u.Θ i := ⟨_, rfl⟩
  have hθ : MemL2At P (𝓕 a) θ := by
    obtain ⟨hX', hY', hZ'⟩ := huA
    rw [hθ_def]
    exact ⟨stronglyMeasurable_tripleMk (hX' i.castSucc).1 (hY' i.castSucc).1 (hZ' i).1,
      memLp_tripleMk (hX' i.castSucc).2 (hY' i.castSucc).2 (hZ' i).2⟩
  have hba : MemL2At P (𝓕 a) fun ω => gen₀.b ω a (θ ω) (law P θ) := by
    rw [hθ_def]
    exact Reliability.coef_memL2 hT0 hN gen₀.b hcls.adapted.b
      (fun t ht => hcls.lipschitz.ae.mono fun ω h => (h.1 t ht).1) hcls.integrable.b huA i
  have hσa : MemL2At P (𝓕 a) fun ω => gen₀.σ ω a (θ ω) (law P θ) := by
    rw [hθ_def]
    exact Reliability.coef_memL2 hT0 hN gen₀.σ hcls.adapted.σ
      (fun t ht => hcls.lipschitz.ae.mono fun ω h => (h.1 t ht).2.1) hcls.integrable.σ huA i
  have hfa : MemL2At P (𝓕 a) fun ω => gen₀.f ω a (θ ω) (law P θ) := by
    rw [hθ_def]
    exact Reliability.coef_memL2 hT0 hN gen₀.f hcls.adapted.f
      (fun t ht => hcls.lipschitz.ae.mono fun ω h => (h.1 t ht).2.2) hcls.integrable.f huA i
  have hν : law P (u.X (Fin.last N)) ∈ P2 (Vec n) := by
    have : u.X (Fin.last N) = X T := by
      show X (gridTime T N ((Fin.last N : Fin (N + 1)) : ℕ)) = X T
      rw [hlast]
    rw [this]
    exact law_mem_P2 (hlit.X_L2 T ⟨hT0.le, le_rfl⟩).2
  obtain ⟨κ, hκ⟩ := hcls.g_eq _ hν
  obtain ⟨Xh, hXh⟩ : ∃ Xh : Ω → Vec n, Xh = fun ω => X a ω + τ •
      ((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y a ω)
        + lam • gen₀.b ω a (θ ω) (law P θ)) := ⟨_, rfl⟩
  obtain ⟨Hh, hHh⟩ : ∃ Hh : Ω → Mat n d, Hh = fun ω =>
      (1 - lam) • β₁ • -Mat.leftMul G.transpose (Z a ω) + lam • gen₀.σ ω a (θ ω) (law P θ) :=
    ⟨_, rfl⟩
  have hXhm : MemL2At P (𝓕 a) Xh := by
    rw [hXh]
    exact hXa.add (((((hYa.toEuclideanLin G.transpose).neg.const_smul β₁).const_smul
      (1 - lam)).add (hba.const_smul lam)).const_smul τ)
  have hHhm : MemL2At P (𝓕 a) Hh := by
    rw [hHh]
    exact (((hZa.leftMul G.transpose).neg.const_smul β₁).const_smul (1 - lam)).add
      (hσa.const_smul lam)
  have hCm : MemL2At P (𝓕 a) fun ω => (1 - lam) • Matrix.toEuclideanLin G (Xh ω) - Y a ω
      + τ • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (X a ω)
        + lam • gen₀.f ω a (θ ω) (law P θ)) :=
    (((hXhm.toEuclideanLin G).const_smul (1 - lam)).sub hYa).add
      (((((hXa.toEuclideanLin G).const_smul β₂).const_smul (1 - lam)).add
        (hfa.const_smul lam)).const_smul τ)
  refine ⟨fun ω => (1 - lam) • Matrix.toEuclideanLin G (Xh ω) - Y a ω
      + τ • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (X a ω) + lam • gen₀.f ω a (θ ω) (law P θ)),
    fun ω => lastCoef G lam τ κ (Hh ω, Z a ω, θ ω, Xh ω, 1), hCm.1,
    hCm.2.integrable one_le_two, ?_, ?_⟩
  · exact (continuous_lastCoef G lam τ κ).comp_stronglyMeasurable
      (hHhm.1.prodMk (hZa.1.prodMk (hθ.1.prodMk (hXhm.1.prodMk stronglyMeasurable_const))))
  filter_upwards [hs.forward i, hs.backward i, hs.terminal, hκ, hcls.b_eq, hcls.σ_eq,
    hcls.f_eq] with ω h1 h2 h3 h4 hb hσ hf
  rw [hb, hσ] at h1
  rw [hf] at h2
  rw [h4] at h3
  rw [← hθ_def] at h1 h2
  simp only [increment_apply, hu, Bridges.literalTuple, Bridges.gridValues, hsucc, hcast,
    hlast, hi, LiteralZero.termSource, add_zero, ← hτ] at h1 h2 h3
  set ΔW := W T ω - W a ω with hΔW
  set Q := lastQ τ lam (B ω a) (S ω a) ΔW with hQ
  have hXT : X T ω = Xh ω + Mat.mulVec (Hh ω) ΔW + Q (θ ω) := by
    have hX : X T ω = X a ω + (X T ω - X a ω) := by abel
    rw [hX, h1, hQ, lastQ_apply, hXh, hHh]
    simp only [Mat.mulVec_add_left, mulVec_smul_left, smul_add]
    module
  have hMinc : M T ω - M a ω = Y T ω - Y a ω
      + τ • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (X a ω)
        + lam • (gen₀.f ω a (θ ω) (law P θ) + F ω a (θ ω)))
      - Mat.mulVec (Z a ω) ΔW := by
    rw [h2]; abel
  simp only [Pi.add_apply]
  rw [hMinc, h3, hXT]
  simp only [lastCoef_apply, coefFun, lastNoise, noiseOf, Mat.mulVecL_apply,
    ContinuousLinearMap.comp_apply, mulVecAt_apply, map_add, one_smul]
  module

/-- On a filtration with a driver `W` on `[0, T]` for the grid `π_N` and a driver `V` on `[0, T]`
for the grid `π_{(r+2)N}`, `r` the dimension of `NoiseSpace n m d ι`, for every generator of the
class `IsAffinePerturbation`, some admissible sources make (2.3) at `λ` without a solution in the
solution space of Definition 2.1 on `[0, T]`, for every `λ`, `G`, `β₁`, `β₂` and initial value.
The sources are terminal sources `ζ e_0`: by `lastCell_affinePerturbation` and
`false_of_lastCell`. -/
theorem not_forall_literal_solvable_affinePerturbation {T : ℝ} (hT0 : 0 < T) (hm : 0 < m)
    (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι] {W V : ℝ → Ω → Vec d}
    (hW : Bridges.IsContinuousDriver P 𝓕 T N W)
    (hV : Bridges.IsContinuousDriver P 𝓕 T
      ((N - 1) * (Module.finrank ℝ (NoiseSpace n m d ι) + 2)
        + (Module.finrank ℝ (NoiseSpace n m d ι) + 2)) V)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n)
    {gen gen₀ : Generator Ω n m d} {L K : ℝ}
    {B : Ω → ℝ → Triple n m d →L[ℝ] Vec n} {S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d}
    {F : Ω → ℝ → Triple n m d →L[ℝ] Vec m} {Γ : ι → Ω → Vec n →L[ℝ] Vec m}
    {c : ι → Ω → Vec m} (hcls : IsAffinePerturbation P 𝓕 T gen gen₀ L K B S F Γ c) :
    ¬ ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M ∧
        SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) := by
  intro hall
  set o : Fin m := ⟨0, hm⟩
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
  have hip : gridTime T N (N - 1 + 1) = T := by
    rw [Nat.sub_add_cancel hN]; exact Bridges.gridTime_self hN
  have hWT := hW.adaptedL2 T ⟨hT0.le, le_rfl⟩
  have hWa := hW.adaptedL2 a ⟨ha0, haT.le⟩
  have hr : Integrable (lastNoise T N lam W B S F Γ c) P :=
    integrable_noiseOf (P := P) (stepSize T N) lam
      ((hWT.2.sub hWa.2).integrable one_le_two)
      ((hWT.1.mono (𝓕.le T)).sub (hWa.1.mono (𝓕.le a))) (hcls.meas_B a) (hcls.meas_S a)
      (hcls.meas_F a) hcls.meas_Γ hcls.integrable_c (fun ω => hcls.bound_B ω a)
      (fun ω => hcls.bound_S ω a) (fun ω => hcls.bound_F ω a) hcls.bound_Γ
  refine false_of_lastCell hT0 hd hN hV o hr fun ζ hζ => ?_
  obtain ⟨X, Y, Z, M, hlit, hsol⟩ := hall _ (LiteralZero.termSource_admissible o hζ)
  obtain ⟨C, α, hC, hCi, hα, key⟩ :=
    lastCell_affinePerturbation hT0 hN G β₁ β₂ lam ξ₀ hcls o ζ hlit hsol
  exact ⟨M, C, α, hlit.martingale, fun t hat htT =>
    hlit.step_M ⟨N - 1, by omega⟩ t ⟨hat, by rw [hip]; exact htT⟩, hC, hCi, hα, key⟩

/-- The class `IsAffinePerturbation` contains the adapted generators with (H.1)(2), the part of
(H.1)(3) on the coefficients and a terminal function affine in the state,
`g(ω, x, ν) = Γ_ν x + c_ν + g(ω, 0, δ₀)` with `Γ_ν` linear and `c_ν` constant: take `gen₀ = gen`,
no random linear part in `b`, `σ`, `f`, and for `g` a basis of the linear maps, a basis of
`ℝ^m` and the random vector `g(·, 0, δ₀)`. -/
theorem isAffinePerturbation_of_affine {T L : ℝ} {gen : Generator Ω n m d}
    (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L)
    (hint : CoeffIntegrability P 𝓕 T gen)
    (hg : ∀ ν ∈ P2 (Vec n), ∃ (Γ : Vec n →L[ℝ] Vec m) (c : Vec m), ∀ᵐ ω ∂P, ∀ x,
      gen.g ω x ν = Γ x + c + gen.g ω 0 (Measure.dirac 0)) :
    ∃ (K : ℝ) (ι : Type) (_ : Fintype ι) (Γ : ι → Ω → Vec n →L[ℝ] Vec m)
      (c : ι → Ω → Vec m),
      IsAffinePerturbation P 𝓕 T gen gen L K (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) Γ c := by
  classical
  set bL := Module.finBasis ℝ (Vec n →L[ℝ] Vec m)
  set bV := Module.finBasis ℝ (Vec m)
  set K : ℝ := ∑ j, ‖bL j‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg _
  let Γ : (Fin (Module.finrank ℝ (Vec n →L[ℝ] Vec m)) ⊕ Fin (Module.finrank ℝ (Vec m)) ⊕ Unit) →
      Ω → Vec n →L[ℝ] Vec m := fun k _ => Sum.elim (fun j => bL j) (fun _ => 0) k
  let c : (Fin (Module.finrank ℝ (Vec n →L[ℝ] Vec m)) ⊕ Fin (Module.finrank ℝ (Vec m)) ⊕ Unit) →
      Ω → Vec m := fun k ω =>
    Sum.elim (fun _ => 0) (Sum.elim (fun j => bV j) fun _ => gen.g ω 0 (Measure.dirac 0)) k
  refine ⟨K, _, inferInstance, Γ, c, ?_⟩
  refine
    { adapted := had
      lipschitz := hlip
      integrable := hint
      meas_B := fun _ => stronglyMeasurable_const
      meas_S := fun _ => stronglyMeasurable_const
      meas_F := fun _ => stronglyMeasurable_const
      meas_Γ := fun k => stronglyMeasurable_const
      integrable_c := fun k => ?_
      bound_B := fun _ _ => by simpa using hK0
      bound_S := fun _ _ => by simpa using hK0
      bound_F := fun _ _ => by simpa using hK0
      bound_Γ := fun k _ => ?_
      b_eq := ae_of_all _ fun _ _ _ _ => by simp
      σ_eq := ae_of_all _ fun _ _ _ _ => by simp
      f_eq := ae_of_all _ fun _ _ _ _ => by simp
      g_eq := fun ν hν => ?_ }
  · rcases k with j | j | j
    · exact integrable_zero _ _ _
    · exact integrable_const _
    · exact hint.g.2.integrable one_le_two
  · rcases k with j | j
    · exact Finset.single_le_sum (f := fun j => ‖bL j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ j)
    · show ‖(0 : Vec n →L[ℝ] Vec m)‖ ≤ K
      simpa using hK0
  · obtain ⟨Γν, cν, hΓν⟩ := hg ν hν
    refine ⟨Sum.elim (fun j => bL.repr Γν j) (Sum.elim (fun j => bV.repr cν j) fun _ => 1), ?_⟩
    filter_upwards [hΓν] with ω hω x
    rw [hω]
    have h1 : ∑ j, bL.repr Γν j • bL j = Γν := bL.sum_repr Γν
    have h2 : ∑ j, bV.repr cν j • bV j = cν := bV.sum_repr cν
    have h1' : Γν x = ∑ j, bL.repr Γν j • bL j x := by
      have := congrArg (fun f : Vec n →L[ℝ] Vec m => f x) h1
      simp only [sum_apply, smul_apply] at this
      exact this.symm
    simp only [Fintype.sum_sum_type, Fintype.univ_unit, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, Γ, c, zero_apply, add_zero, zero_add, one_smul]
    rw [h1', h2, add_assoc]

end Instantiation

end LiteralGeneral

end MVFBSDE

namespace MVFBSDE.Acceptance

/-- The hypothesis of Proposition 2.4 read literally (`PaperSpec.moc_bwd_imp_literal`) fails at
every `λ` for the generators of `LiteralGeneral.IsAffinePerturbation`: on every space and
filtration with a family `N ↦ W^N` of driving martingales on `[0, T]`, for every grid `π_N`,
every `G`, `β₁`, `β₂` and initial value, and every generator that differs from an adapted
generator with (H.1)(2) and the part of (H.1)(3) on the coefficients by terms linear in the state
with bounded random coefficients and whose terminal function is
`g(ω, x, ν) = ∑ₖ κₖ(ν) (Γₖ(ω) x + cₖ(ω))`, some admissible sources make (2.3) on the grid values
of `W^N` without a solution in the solution space of Definition 2.1 on `[0, T]`. -/
theorem moc_bwd_imp_literal_hypothesis_affinePerturbation :
    ∀ (n m d : ℕ), 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen gen₀ : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ L K : ℝ) (ι : Type) [Fintype ι]
      (B : Ω → ℝ → Triple n m d →L[ℝ] Vec n) (S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d)
      (F : Ω → ℝ → Triple n m d →L[ℝ] Vec m) (Γ : ι → Ω → Vec n →L[ℝ] Vec m)
      (c : ι → Ω → Vec m),
    LiteralGeneral.IsAffinePerturbation P 𝓕 T gen gen₀ L K B S F Γ c →
    ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
    ∀ N : ℕ, 1 ≤ N → ∀ lam : ℝ,
      ¬ ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
        ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
          (M : ℝ → Ω → Vec m),
          Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
          SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N X Y Z M) := by
  intro n m d hm hd T hT Ω m0 P _ 𝓕 ξ₀ gen gen₀ G β₁ β₂ L K ι _ B S F Γ c hcls W hW N hN lam
  exact LiteralGeneral.not_forall_literal_solvable_affinePerturbation hT hm hd hN (hW N hN)
    (hW _ (by omega)) G β₁ β₂ lam ξ₀ hcls

/-- Proposition 2.4 read literally (`PaperSpec.moc_bwd_imp_literal`) for the generators of
`LiteralGeneral.IsAffinePerturbation`: the statement with this hypothesis added holds, with
`N₀ = 1`, because its hypothesis on `λ₀` never holds
(`moc_bwd_imp_literal_hypothesis_affinePerturbation`). -/
theorem moc_bwd_imp_literal_of_affinePerturbation :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
    (∃ (gen₀ : Generator Ω n m d) (L₀ K : ℝ) (ι : Type) (_ : Fintype ι)
      (B : Ω → ℝ → Triple n m d →L[ℝ] Vec n) (S : Ω → ℝ → Triple n m d →L[ℝ] Mat n d)
      (F : Ω → ℝ → Triple n m d →L[ℝ] Vec m) (Γ : ι → Ω → Vec n →L[ℝ] Vec m)
      (c : ι → Ω → Vec m), LiteralGeneral.IsAffinePerturbation P 𝓕 T gen gen₀ L₀ K B S F Γ c) →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
    (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M)) ∧
      ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
        (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d)
        (M' : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X Y Z M) →
        Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
        SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s (Bridges.gridValues T N (W N))
          (Bridges.literalTuple T N X' Y' Z' M') →
        (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')) →
  ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
  ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
    (∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M)) ∧
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m)
      (X' : ℝ → Ω → Vec n) (Y' : ℝ → Ω → Vec m) (Z' : ℝ → Ω → Mat m d)
      (M' : ℝ → Ω → Vec m),
      Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X Y Z M) →
      Bridges.LiteralInSN P 𝓕 T N (W N) X' Y' Z' M' →
      SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
        (Bridges.literalTuple T N X' Y' Z' M') →
      (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M') := by
  intro n m d _ hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L _ hcls W hW
  obtain ⟨gen₀, L₀, K, ι, _, B, S, F, Γ, c, hcls⟩ := hcls
  refine ⟨1, le_rfl, fun N hN _ lam₀ _ hyp => ?_⟩
  exact (moc_bwd_imp_literal_hypothesis_affinePerturbation n m d hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen
    gen₀ G β₁ β₂ L₀ K ι B S F Γ c hcls W hW N hN lam₀ fun s hs => (hyp s hs).1).elim

end MVFBSDE.Acceptance
