/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.PrintedGaps

/-!
# Proposition 2.4 read literally at `λ₀ > 0`: adapted generators with affine terminal function

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) read literally,
`PaperSpec.moc_bwd_imp_literal`, has a hypothesis that fails at `λ₀ = 0` for every generator
(`Acceptance.moc_bwd_imp_literal_hypothesis_zero`). This file shows that it fails at every
`λ₀`, on every space and filtration with a family of drivers on `[0, T]` and for every grid,
when the generator is adapted (`Generator.IsAdapted`), satisfies (H.1)(2) and the part of
(H.1)(3) on the coefficients, and its terminal function is affine in the state:
`g(ω, x, ν) = Γ_ν x + c_ν + g(ω, 0, δ₀)` almost surely, with `Γ_ν` linear and `c_ν` constant.
For such generators the proposition read literally holds, its hypothesis being void
(`Acceptance.moc_bwd_imp_literal_of_affine`); `Acceptance.moc_bwd_imp_literal_of_affine_hypotheses`
shows that the hypotheses before `N₀` hold together on the completed Wiener space. Generators
outside this class, among them those with non-adapted `b`, `σ`, `f` or a terminal function not
affine in the state, are not covered here.

* `LiteralPositive.rep_of_increment`: if the increment of a literal `M` over the last cell
  `[a, T]` is `ξ + C + Λ (W_T - W_a)` with `C` and `Λ` measurable for `𝓕_a`, then on `[a, T)`,
  `𝔼[ξ | 𝓕_t] = -C - Λ (W_t - W_a)`.
* `LiteralPositive.rep_lastCell_affine`: for the generators above, a literal solution of (2.3)
  at any `λ` for the terminal source `ζ e_o` makes `t ↦ 𝔼[ζ + λ g(·, 0, δ₀)_o | 𝓕_t]` affine in
  `W_t - W_{t_{N-1}}` on the last cell.
* `LiteralPositive.false_of_forall_rep`: not every `ζ ∈ L²(𝓕_T)` has such a representation;
  this is the counting argument of `LiteralZero.not_forall_literal_solvable_zero`.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

namespace LiteralPositive

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0} {n m d : ℕ}

/-- On a cell `[a, T]` where a martingale `M` on `[0, T]` is constant on `[a, T)`, if
`M_T - M_a = ξ + C + Λ (W_T - W_a)` almost surely with `C` and `Λ` measurable for `𝓕_a` and `W` a
martingale on `[0, T]`, then `𝔼[ξ | 𝓕_t] = -C - Λ (W_t - W_a)` for `t ∈ [a, T)`. -/
theorem rep_of_increment {T a : ℝ} (ha0 : 0 ≤ a) (haT : a < T) {W : ℝ → Ω → Vec d}
    (hWm : Bridges.IsMartingaleOn P 𝓕 T W) {M : ℝ → Ω → Vec m}
    (hMm : Bridges.IsMartingaleOn P 𝓕 T M) (hstep : ∀ t, a ≤ t → t < T → M t = M a)
    {ξ C : Ω → Vec m} {Λ : Ω → Vec d →L[ℝ] Vec m} (hξ : Integrable ξ P)
    (hC : StronglyMeasurable[𝓕 a] C) (hCi : Integrable C P) (hΛ : StronglyMeasurable[𝓕 a] Λ)
    (key : (fun ω => M T ω - M a ω) =ᵐ[P] ξ + C + fun ω => Λ ω (W T ω - W a ω))
    {t : ℝ} (hat : a ≤ t) (htT : t < T) :
    P[ξ | 𝓕 t] =ᵐ[P] fun ω => -C ω - Λ ω (W t ω - W a ω) := by
  have haI : a ∈ Set.Icc 0 T := ⟨ha0, haT.le⟩
  have hTI : T ∈ Set.Icc 0 T := ⟨ha0.trans haT.le, le_rfl⟩
  have ht0 : 0 ≤ t := ha0.trans hat
  have hle : 𝓕 a ≤ 𝓕 t := 𝓕.mono hat
  have hMT := hMm.integrable T hTI
  have hMa := hMm.integrable a haI
  have hWT := hWm.integrable T hTI
  have hWa := hWm.integrable a haI
  have hΔW : Integrable (fun ω => W T ω - W a ω) P := hWT.sub hWa
  have hΛi : Integrable (fun ω => Λ ω (W T ω - W a ω)) P := by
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
  have hadd1 := condExp_add (hξ.add hCi) hΛi (𝓕 t)
  have hadd2 := condExp_add hξ hCi (𝓕 t)
  have hCt : P[C | 𝓕 t] = C := condExp_of_stronglyMeasurable (𝓕.le t) (hC.mono hle) hCi
  have hpull : P[fun ω => Λ ω (W T ω - W a ω) | 𝓕 t] =ᵐ[P]
      fun ω => Λ ω (P[fun ω => W T ω - W a ω | 𝓕 t] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (m := 𝓕 t) (μ := P)
      (ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec m)) (f := Λ)
      (g := fun ω => W T ω - W a ω) (hΛ.mono hle) hΛi hΔW
  have hΔ : P[fun ω => W T ω - W a ω | 𝓕 t] =ᵐ[P] fun ω => W t ω - W a ω := by
    have h1 := condExp_sub hWT hWa (𝓕 t)
    have h2 : P[W a | 𝓕 t] = W a :=
      condExp_of_stronglyMeasurable (𝓕.le t) ((hWm.adapted a haI).mono hle) hWa
    filter_upwards [h1, hWm.condExp t T ht0 htT.le le_rfl] with ω e1 e3
    rw [show (fun ω => W T ω - W a ω) = W T - W a from rfl, e1, Pi.sub_apply, e3, h2]
  filter_upwards [hR, hadd1, hadd2, hpull, hΔ] with ω r1 a1 a2 p1 d1
  rw [a1, Pi.add_apply, a2, Pi.add_apply, hCt, p1, d1, Pi.zero_apply] at r1
  calc P[ξ | 𝓕 t] ω = (P[ξ | 𝓕 t] ω + C ω + Λ ω (W t ω - W a ω)) - C ω
        - Λ ω (W t ω - W a ω) := by abel
    _ = -C ω - Λ ω (W t ω - W a ω) := by rw [r1]; abel

/-- On the last cell `[t_{N-1}, T)` of a grid, for an adapted generator with (H.1)(2), the part of
(H.1)(3) on the coefficients, and a terminal function affine in the state,
`g(ω, x, ν) = Γ_ν x + c_ν + g(ω, 0, δ₀)`, a literal solution of (2.3) at any `λ` for the sources
`termSource N o ζ` forces `t ↦ 𝔼[ζ + λ g(·, 0, δ₀)_o | 𝓕_t]` to be an affine function of
`W_t - W_{t_{N-1}}` with coefficients that do not depend on `t`. -/
theorem rep_lastCell_affine {T : ℝ} (hT0 : 0 < T) {N : ℕ} (hN : 1 ≤ N) {W : ℝ → Ω → Vec d}
    (hW : Bridges.IsContinuousDriver P 𝓕 T N W) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n) {gen : Generator Ω n m d} {L : ℝ}
    (had : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L)
    (hint : CoeffIntegrability P 𝓕 T gen)
    (hg : ∀ ν ∈ P2 (Vec n), ∃ (Γ : Vec n →L[ℝ] Vec m) (c : Vec m), ∀ᵐ ω ∂P, ∀ x,
      gen.g ω x ν = Γ x + c + gen.g ω 0 (Measure.dirac 0))
    (o : Fin m) {ζ : Ω → ℝ} (hζ : MemL2At P (𝓕 T) ζ) {X : ℝ → Ω → Vec n}
    {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} {M : ℝ → Ω → Vec m}
    (hlit : Bridges.LiteralInSN P 𝓕 T N W X Y Z M)
    (hs : SolvesLambda P T N G β₁ β₂ lam ξ₀ gen (LiteralZero.termSource N o ζ)
      (Bridges.gridValues T N W) (Bridges.literalTuple T N X Y Z M)) :
    ∃ (c : Ω → ℝ) (ℓ : Ω → Vec d →L[ℝ] ℝ), ∀ t, gridTime T N (N - 1) ≤ t → t < T →
      P[fun ω => ζ ω + lam * gen.g ω 0 (Measure.dirac 0) o | 𝓕 t] =ᵐ[P]
        fun ω => c ω + ℓ ω (W t ω - W (gridTime T N (N - 1)) ω) := by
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
  have hip : gridTime T N ((i : ℕ) + 1) = T := by rw [← hTN]; congr 1; simp only [i]; omega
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
  have hba : MemL2At P (𝓕 a)
      fun ω => gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) :=
    Reliability.coef_memL2 hT0 hN gen.b had.b
      (fun t ht => hlip.ae.mono fun ω h => (h.1 t ht).1) hint.b huA i
  have hσa : MemL2At P (𝓕 a)
      fun ω => gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) :=
    Reliability.coef_memL2 hT0 hN gen.σ had.σ
      (fun t ht => hlip.ae.mono fun ω h => (h.1 t ht).2.1) hint.σ huA i
  have hfa : MemL2At P (𝓕 a)
      fun ω => gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) :=
    Reliability.coef_memL2 hT0 hN gen.f had.f
      (fun t ht => hlip.ae.mono fun ω h => (h.1 t ht).2.2) hint.f huA i
  set ba : Ω → Vec n := fun ω => gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
    with hba_def
  set σa : Ω → Mat n d := fun ω => gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
    with hσa_def
  set fa : Ω → Vec m := fun ω => gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
    with hfa_def
  have hν : law P (u.X (Fin.last N)) ∈ P2 (Vec n) := by
    have : u.X (Fin.last N) = X T := by
      show X (gridTime T N ((Fin.last N : Fin (N + 1)) : ℕ)) = X T
      rw [hlast]
    rw [this]
    exact law_mem_P2 (hlit.X_L2 T ⟨hT0.le, le_rfl⟩).2
  obtain ⟨Γ, c, hΓ⟩ := hg _ hν
  set A : Vec n →L[ℝ] Vec m := (1 - lam) • LiteralZero.matL G + lam • Γ with hA
  set Hm : Ω → Mat n d := fun ω =>
    (1 - lam) • β₁ • -Mat.leftMul G.transpose (Z a ω) + lam • σa ω with hHm_def
  set C : Ω → Vec m := fun ω =>
    A (X a ω + τ • ((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y a ω) + lam • ba ω))
      + lam • c - Y a ω
      + τ • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (X a ω) + lam • fa ω) with hC_def
  set Φ : Mat n d →L[ℝ] Vec d →L[ℝ] Vec m :=
    (ContinuousLinearMap.compL ℝ (Vec d) (Vec n) (Vec m) A).comp Mat.mulVecL with hΦ
  set Λ : Ω → Vec d →L[ℝ] Vec m := fun ω => Φ (Hm ω) - Mat.mulVecL (Z a ω) with hΛ_def
  set ξ : Ω → Vec m := fun ω =>
    ζ ω • EuclideanSpace.single o (1 : ℝ) + lam • gen.g ω 0 (Measure.dirac 0) with hξ_def
  have hHm : MemL2At P (𝓕 a) Hm :=
    (((hZa.leftMul G.transpose).neg.const_smul β₁).const_smul (1 - lam)).add
      (hσa.const_smul lam)
  have hconst : MemL2At P (𝓕 a) fun _ : Ω => lam • c :=
    ⟨stronglyMeasurable_const, memLp_const _⟩
  have hC1 : MemL2At P (𝓕 a) fun ω =>
      (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (Y a ω) + lam • ba ω :=
    (((hYa.toEuclideanLin G.transpose).neg.const_smul β₁).const_smul (1 - lam)).add
      (hba.const_smul lam)
  have hC2 : MemL2At P (𝓕 a) fun ω =>
      (1 - lam) • β₂ • Matrix.toEuclideanLin G (X a ω) + lam • fa ω :=
    (((hXa.toEuclideanLin G).const_smul β₂).const_smul (1 - lam)).add (hfa.const_smul lam)
  have hCm : MemL2At P (𝓕 a) C :=
    ((((hXa.add (hC1.const_smul τ)).clm A).add hconst).sub hYa).add (hC2.const_smul τ)
  have hΛm : StronglyMeasurable[𝓕 a] Λ :=
    (Φ.continuous.comp_stronglyMeasurable hHm.1).sub
      (Mat.mulVecL.continuous.comp_stronglyMeasurable hZa.1)
  have hξi : Integrable ξ P :=
    (((LiteralZero.termSource_admissible (n := n) (d := d) (N := N) (P := P) (𝓕 := 𝓕) o
      hζ).η.2.add (hint.g.2.const_smul lam))).integrable one_le_two
  have key : (fun ω => M T ω - M a ω) =ᵐ[P] ξ + C + fun ω => Λ ω (W T ω - W a ω) := by
    filter_upwards [hs.forward i, hs.backward i, hs.terminal, hΓ] with ω h1 h2 h3 h4
    rw [h4] at h3
    rw [show gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) = ba ω from rfl,
      show gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) = σa ω from rfl] at h1
    rw [show gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) = fa ω from rfl] at h2
    simp only [increment_apply, hu, Bridges.literalTuple, Bridges.gridValues, hsucc, hcast,
      hlast, hi, LiteralZero.termSource, add_zero, ← hτ] at h1 h2 h3
    have hX : X T ω = X a ω + (X T ω - X a ω) := by abel
    have hM : M T ω - M a ω = Y T ω - Y a ω
        + τ • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (X a ω) + lam • fa ω)
        - Mat.mulVec (Z a ω) (W T ω - W a ω) := by rw [h2]; abel
    rw [show (1 - lam) • β₁ • -Mat.leftMul G.transpose (Z a ω) + lam • σa ω = Hm ω from rfl]
      at h1
    have hΛω : Λ ω (W T ω - W a ω) = A (Mat.mulVec (Hm ω) (W T ω - W a ω))
        - Mat.mulVec (Z a ω) (W T ω - W a ω) := rfl
    rw [hM, h3, hX, h1]
    simp only [Pi.add_apply, ξ, C, hΛω, A, add_apply, smul_apply, LiteralZero.matL_apply,
      map_add, map_smul, map_neg]
    module
  have hstep : ∀ t, a ≤ t → t < T → M t = M a := fun t hat htT =>
    hlit.step_M i t ⟨hat, by rw [hip]; exact htT⟩
  refine ⟨fun ω => -C ω o, fun ω => -((EuclideanSpace.proj o).comp (Λ ω)),
    fun t hat htT => ?_⟩
  have hv := rep_of_increment ha0 haT hW.martingale hlit.martingale hstep hξi hCm.1
    (hCm.2.integrable one_le_two) hΛm key hat htT
  have hc := (EuclideanSpace.proj o : Vec m →L[ℝ] ℝ).comp_condExp_comm (m := 𝓕 t) hξi
  have hfun : (⇑(EuclideanSpace.proj o : Vec m →L[ℝ] ℝ) ∘ ξ) =
      fun ω => ζ ω + lam * gen.g ω 0 (Measure.dirac 0) o := by
    funext ω
    simp [ξ]
  rw [hfun] at hc
  filter_upwards [hv, hc] with ω h1 h2
  rw [← h2, Function.comp_apply, h1]
  simp [sub_eq_add_neg]

/-- On a filtration with a driver `V` on `[0, T]` for the grid `π_{(d+2)N}`, not every
`ζ ∈ L²(𝓕_T)` has `t ↦ 𝔼[ζ | 𝓕_t]` on the last cell `[t_{N-1}, T)` of `π_N` affine in
`W_t - W_{t_{N-1}}` with coefficients that do not depend on `t`, for any process `W`: the
coordinates of `d + 1` increments of `V` inside the last cell would be triangular against `d + 1`
functionals on `ℝ^d` (`LiteralZero.exists_eq_zero_of_triangular`), while with positive
probability none of them vanishes (`LiteralZero.pos_all_ne_zero`). -/
theorem false_of_forall_rep {T : ℝ} (hT0 : 0 < T) (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N)
    {W V : ℝ → Ω → Vec d}
    (hV : Bridges.IsContinuousDriver P 𝓕 T ((N - 1) * (d + 2) + (d + 2)) V)
    (hrep : ∀ ζ : Ω → ℝ, MemL2At P (𝓕 T) ζ → ∃ (c : Ω → ℝ) (ℓ : Ω → Vec d →L[ℝ] ℝ),
      ∀ t, gridTime T N (N - 1) ≤ t → t < T →
        P[ζ | 𝓕 t] =ᵐ[P] fun ω => c ω + ℓ ω (W t ω - W (gridTime T N (N - 1)) ω)) :
    False := by
  set K := d + 2 with hK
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
  have hrep' : ∀ j : Fin (d + 1), ∃ (c : Ω → ℝ) (ℓ : Ω → Vec d →L[ℝ] ℝ),
      ∀ t, a ≤ t → t < T → P[ζ j | 𝓕 t] =ᵐ[P] fun ω => c ω + ℓ ω (W t ω - W a ω) :=
    fun j => hrep (ζ j) (hζT j (by omega))
  choose c ℓ hcl using hrep'
  have hrel : ∀ᵐ ω ∂P, ∀ jl : Fin (d + 1) × Fin (d + 2),
      c jl.1 ω + ℓ jl.1 ω (W (s jl.2) ω - W a ω) =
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
  have hall0 : ∀ᵐ ω ∂P, ∃ j : Fin (d + 1), ζ j ω = 0 := by
    filter_upwards [hrel] with ω h
    have hc0 : ∀ j : Fin (d + 1), c j ω = 0 := fun j => by
      have := h (j, 0)
      simpa [hs0] using this
    refine LiteralZero.exists_eq_zero_of_triangular (fun j => ℓ j ω)
      (fun l => W (s (l + 1)) ω - W a ω) (fun j => ζ j ω) fun j l => ?_
    have := h (j, l.succ)
    simp only [Fin.val_succ, hc0 j, zero_add] at this
    rw [this]
    simp only [Nat.add_le_add_iff_right]
  obtain ⟨hpos, -⟩ := LiteralZero.pos_all_ne_zero (P := P) (𝓕 := 𝓕) hs_mono hτpos (d + 1)
    (fun j hj => (hζ_meas j (by omega)).measurable)
    (fun j hj => (hζ_L2 j (by omega)).integrable_sq) (fun j hj => hcv j (by omega))
  rw [ae_iff] at hall0
  refine hpos.ne' (measure_mono_null (fun ω hω => ?_) hall0)
  rintro ⟨j, hj⟩
  exact hω j j.isLt hj

/-- On a filtration with a driver `W` on `[0, T]` for the grid `π_N` and a driver `V` on `[0, T]`
for the grid `π_{(d+2)N}`, for an adapted generator with (H.1)(2), the part of (H.1)(3) on the
coefficients and a terminal function affine in the state, some admissible sources make (2.3) at
`λ` without a solution in the solution space of Definition 2.1 on `[0, T]`, for every `λ`, `G`,
`β₁`, `β₂` and initial value. The sources are terminal sources `ζ e_0`: by
`rep_lastCell_affine` for `ζ` and for `0`, every `ζ ∈ L²(𝓕_T)` would have `𝔼[ζ | 𝓕_t]` affine in
`W_t - W_{t_{N-1}}` on the last cell, which `false_of_forall_rep` excludes. -/
theorem not_forall_literal_solvable_affine {T : ℝ} (hT0 : 0 < T) (hm : 0 < m) (hd : 0 < d)
    {N : ℕ} (hN : 1 ≤ N) {W V : ℝ → Ω → Vec d}
    (hW : Bridges.IsContinuousDriver P 𝓕 T N W)
    (hV : Bridges.IsContinuousDriver P 𝓕 T ((N - 1) * (d + 2) + (d + 2)) V)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n)
    {gen : Generator Ω n m d} {L : ℝ} (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hint : CoeffIntegrability P 𝓕 T gen)
    (hg : ∀ ν ∈ P2 (Vec n), ∃ (Γ : Vec n →L[ℝ] Vec m) (c : Vec m), ∀ᵐ ω ∂P, ∀ x,
      gen.g ω x ν = Γ x + c + gen.g ω 0 (Measure.dirac 0)) :
    ¬ ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M ∧
        SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) := by
  intro hall
  set o : Fin m := ⟨0, hm⟩
  have hhi : Integrable (fun ω => lam * gen.g ω 0 (Measure.dirac 0) o) P := by
    have := ((EuclideanSpace.proj o : Vec m →L[ℝ] ℝ).integrable_comp
      (hint.g.2.integrable one_le_two)).const_mul lam
    simpa using this
  have h0 : MemL2At P (𝓕 T) (fun _ : Ω => (0 : ℝ)) := ⟨stronglyMeasurable_const, memLp_const _⟩
  obtain ⟨X', Y', Z', M', hlit', hsol'⟩ := hall _ (LiteralZero.termSource_admissible o h0)
  obtain ⟨c', ℓ', hcl'⟩ :=
    rep_lastCell_affine hT0 hN hW G β₁ β₂ lam ξ₀ had hlip hint hg o h0 hlit' hsol'
  have hcl0 : ∀ t, gridTime T N (N - 1) ≤ t → t < T →
      P[fun ω => lam * gen.g ω 0 (Measure.dirac 0) o | 𝓕 t] =ᵐ[P]
        fun ω => c' ω + ℓ' ω (W t ω - W (gridTime T N (N - 1)) ω) := fun t h1 h2 => by
    simpa using hcl' t h1 h2
  refine false_of_forall_rep hT0 hd hN hV (W := W) fun ζ hζ => ?_
  obtain ⟨X, Y, Z, M, hlit, hsol⟩ := hall _ (LiteralZero.termSource_admissible o hζ)
  obtain ⟨c, ℓ, hcl⟩ :=
    rep_lastCell_affine hT0 hN hW G β₁ β₂ lam ξ₀ had hlip hint hg o hζ hlit hsol
  refine ⟨fun ω => c ω - c' ω, fun ω => ℓ ω - ℓ' ω, fun t hat htT => ?_⟩
  have hfi : Integrable (fun ω => ζ ω + lam * gen.g ω 0 (Measure.dirac 0) o) P :=
    (hζ.2.integrable one_le_two).add hhi
  have hsub := condExp_sub hfi hhi (𝓕 t)
  have hfun : ((fun ω => ζ ω + lam * gen.g ω 0 (Measure.dirac 0) o) -
      fun ω => lam * gen.g ω 0 (Measure.dirac 0) o) = ζ := by
    funext ω; simp
  rw [hfun] at hsub
  filter_upwards [hsub, hcl t hat htT, hcl0 t hat htT] with ω e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3]
  simp only [sub_apply]
  ring

end LiteralPositive

end MVFBSDE

namespace MVFBSDE.Acceptance

/-- The hypothesis of Proposition 2.4 read literally (`PaperSpec.moc_bwd_imp_literal`) fails at
every `λ` for adapted generators whose terminal function is affine in the state: on every space
and filtration with a family `N ↦ W^N` of driving martingales on `[0, T]`, for every grid `π_N`,
every `G`, `β₁`, `β₂` and initial value, and every generator that is adapted, satisfies (H.1)(2)
and the part of (H.1)(3) on the coefficients, and has `g(ω, x, ν) = Γ_ν x + c_ν + g(ω, 0, δ₀)`
almost surely, some admissible sources make (2.3) on the grid values of `W^N` without a solution
in the solution space of Definition 2.1 on `[0, T]`. -/
theorem moc_bwd_imp_literal_hypothesis_affine :
    ∀ (n m d : ℕ), 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ L : ℝ),
    gen.IsAdapted 𝓕 T → LipschitzH1 P T gen L → CoeffIntegrability P 𝓕 T gen →
    (∀ ν ∈ P2 (Vec n), ∃ (Γ : Vec n →L[ℝ] Vec m) (c : Vec m), ∀ᵐ ω ∂P, ∀ x,
      gen.g ω x ν = Γ x + c + gen.g ω 0 (Measure.dirac 0)) →
    ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
    ∀ N : ℕ, 1 ≤ N → ∀ lam : ℝ,
      ¬ ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
        ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
          (M : ℝ → Ω → Vec m),
          Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
          SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N X Y Z M) := by
  intro n m d hm hd T hT Ω m0 P _ 𝓕 ξ₀ gen G β₁ β₂ L had hlip hint hg W hW N hN lam
  exact LiteralPositive.not_forall_literal_solvable_affine hT hm hd hN (hW N hN)
    (hW _ (by omega)) G β₁ β₂ lam ξ₀ had hlip hint hg

/-- Proposition 2.4 read literally (`PaperSpec.moc_bwd_imp_literal`) for adapted generators whose
terminal function is affine in the state, `g(ω, x, ν) = Γ_ν x + c_ν + g(ω, 0, δ₀)` almost
surely: the statement with these two hypotheses added holds, with `N₀ = 1`, because its
hypothesis on `λ₀` never holds (`moc_bwd_imp_literal_hypothesis_affine`). -/
theorem moc_bwd_imp_literal_of_affine :
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
    gen.IsAdapted 𝓕 T →
    (∀ ν ∈ P2 (Vec n), ∃ (Γ : Vec n →L[ℝ] Vec m) (c : Vec m), ∀ᵐ ω ∂P, ∀ x,
      gen.g ω x ν = Γ x + c + gen.g ω 0 (Measure.dirac 0)) →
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
  intro n m d _ hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had hg W hW
  refine ⟨1, le_rfl, fun N hN _ lam₀ _ hyp => ?_⟩
  exact (moc_bwd_imp_literal_hypothesis_affine n m d hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G β₁ β₂ L
    had hH.lipschitz hH.integrable.coeff hg W hW N hN lam₀ fun s hs => (hyp s hs).1).elim

end MVFBSDE.Acceptance

namespace MVFBSDE.Acceptance

/-- The hypotheses of `moc_bwd_imp_literal_of_affine` before `N₀` hold together on the completed
Wiener space with its augmented filtration: the generator `terminalGenerator S 1`
(`b = -y`, `σ = I - z`, `f = 0`, `g(ω, x, ν) = W_1(ω)`) satisfies (H.1) with the initial value
`0`, `G = I_1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1`, is adapted, and has a terminal function
affine in the state, and for every `N ≥ 1` the Brownian grid extended to `[0, 1]` is a driving
martingale on `[0, 1]` for `π_N`. -/
theorem moc_bwd_imp_literal_of_affine_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      (∀ ν ∈ P2 (Vec 1), ∃ (Γ : Vec 1 →L[ℝ] Vec 1) (c : Vec 1), ∀ᵐ ω ∂P, ∀ x,
        (terminalGenerator S 1).g ω x ν = Γ x + c + (terminalGenerator S 1).g ω 0
          (Measure.dirac 0)) ∧
      ∀ N : ℕ, 1 ≤ N →
        Bridges.IsContinuousDriver P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N)) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨Ω, _, P, _, S, hc, terminalGenerator_assumptionH1 S 1,
    terminalGenerator_isAdapted S 1, fun _ _ => ⟨0, 0, ae_of_all _ fun _ _ => ?_⟩,
    fun N hN =>
      S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N)⟩
  simp [terminalGenerator]

end MVFBSDE.Acceptance
