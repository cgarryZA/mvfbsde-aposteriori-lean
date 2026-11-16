/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.PrintedGaps
import MVFBSDE.Acceptance.NonUniform
import MVFBSDE.Acceptance.Section3
import MVFBSDE.Bridges.Driver
import MVFBSDEContinuous.Examples.SignDriver
import MVFBSDEContinuous.Acceptance.PrintedRefutations

/-!
# Statements as printed: the footnote on non-uniform steps and Proposition 2.4 read literally

Each theorem named after a proposition of `MVFBSDE.PaperSpec` has it, or its negation, as its
type; a theorem named `<name>_hypotheses` is a witness that the hypotheses of `PaperSpec.<name>`
hold together.

* The statements of the footnote on non-uniform steps without adaptedness fail: the uniform
  partition is a partition (`error_efficient_discrete_exp_of_nonuniform`,
  `error_reliable_discrete_exp_of_nonuniform`), so the refutations of Theorems 3.1 and 3.2 as
  printed on spaces of the paper's class (`error_efficient_discrete_exp_admissible` on `N` fair
  coins, `error_reliable_discrete_exp_admissible` on the completed Wiener space) refute them.
* Proposition 2.4 read literally (`PaperSpec.moc_bwd_imp_literal`): its hypothesis never holds
  at `λ₀ = 0` (`moc_bwd_imp_literal_hypothesis_zero`), on any space and filtration with a
  family of drivers on `[0, T]`, for any generator. The finer grid `π_{(d+2)N}` has `d + 1`
  steps inside the last cell `[t_{N-1}, T]` of `π_N`; a literal solution of (2.3) at `λ = 0`
  for the terminal source the increment of the finer driver over one of these steps makes the
  martingale of that source on the last cell affine in `W^N` (`LiteralZero.rep_lastCell`), and
  `d + 1` such representations in `ℝ^d` force one increment to vanish almost surely, which its
  conditional variance excludes (`LiteralZero.not_forall_literal_solvable_zero`). So the
  proposition is equivalent to its restriction to `λ₀ ∈ (0, 1)`
  (`moc_bwd_imp_literal_iff_pos`); `moc_bwd_imp_literal_hypotheses` shows that its hypotheses
  before `N₀` hold together on the completed Wiener space.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- The statement of Theorem 3.1 on partitions without adaptedness implies Theorem 3.1 as
printed on the uniform grid. -/
theorem error_efficient_discrete_exp_of_nonuniform (h : PaperSpec.nonuniform_error_efficient) :
    PaperSpec.error_efficient_discrete_exp := by
  intro T hT L
  obtain ⟨C, hC, hall⟩ := h T hT L
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd Ω m0 P _ 𝓕 ξ₀ gen hmeas hlip N hN W hW û hû u hu
  have := hall n m d hn hm hd Ω P 𝓕 ξ₀ gen hmeas hlip N hN (Partition.uniform hT hN) W
    ((isDrivingMartingaleOn_uniform hT hN W).2 hW) û ((inSNOn_uniform hT hN W û).2 hû) u
    ((isSolutionOn_uniform hT hN ξ₀ gen W u).2 hu)
  rwa [estimatorOn_uniform, errorSqOn_uniform] at this

/-- The statement of Theorem 3.2 on partitions without adaptedness implies Theorem 3.2 as
printed on the uniform grid: `N₀ = ⌈T/δ⌉ + 1` gives `τ_N ≤ δ`. -/
theorem error_reliable_discrete_exp_of_nonuniform (h : PaperSpec.nonuniform_error_reliable) :
    PaperSpec.error_reliable_discrete_exp := by
  intro n m d hn hm hd T hT Ω m0 P _ 𝓕 ξ₀ gen G α β₁ β₂ L hH
  obtain ⟨C, hC, δ, hδ, hall⟩ := h n m d hn hm hd T hT Ω P 𝓕 ξ₀ gen G α β₁ β₂ L hH
  refine ⟨C, hC, ⌈T / δ⌉₊ + 1, fun N hN hNN W hW û hû u hu => ?_⟩
  have hstep : ∀ i : Fin N, (Partition.uniform hT hN).step i ≤ δ := fun i => by
    rw [Partition.uniform_step]
    have h1 : T / δ ≤ ⌈T / δ⌉₊ := Nat.le_ceil _
    have h2 : (⌈T / δ⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hNN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    unfold stepSize
    rw [div_le_iff₀ hN0]
    have := (div_le_iff₀ hδ).1 (show T / δ ≤ N by linarith)
    linarith
  have := hall N hN (Partition.uniform hT hN) hstep W
    ((isDrivingMartingaleOn_uniform hT hN W).2 hW) û ((inSNOn_uniform hT hN W û).2 hû) u
    ((isSolutionOn_uniform hT hN ξ₀ gen W u).2 hu)
  rwa [estimatorOn_uniform, errorSqOn_uniform] at this

/-- The footnote's Theorem 3.1 on partitions, as printed, fails on a space of the paper's class:
on the uniform partition it is Theorem 3.1 as printed, which fails for `N` fair coins with the
non-adapted generator `finPeekGenerator N` (`error_efficient_discrete_exp_admissible`; the facts
on the space and the generator are `error_efficient_discrete_exp_admissible_setting`). -/
theorem nonuniform_error_efficient_admissible : ¬ PaperSpec.nonuniform_error_efficient :=
  fun h => error_efficient_discrete_exp_admissible (error_efficient_discrete_exp_of_nonuniform h)

/-- The footnote's Theorem 3.2 on partitions, as printed, fails on the completed Wiener space
with its augmented filtration: on uniform partitions it is Theorem 3.2 as printed, which fails
for the non-adapted generator `futureGrowth S` (`error_reliable_discrete_exp_admissible`; the
facts on the setting are `printed_refutations_setting`). -/
theorem nonuniform_error_reliable_admissible : ¬ PaperSpec.nonuniform_error_reliable :=
  fun h => error_reliable_discrete_exp_admissible (error_reliable_discrete_exp_of_nonuniform h)

/-- The hypotheses of `nonuniform_error_efficient` hold together on the coin space with `T = 1`
and the linear generator: for every `N ≥ 2`, on the partition `sqPartition N`, whose first two
steps differ, the coin walk is a driving martingale, `walkTupleOn` lies in the solution space
and `linSolOn` solves (2.1). -/
theorem nonuniform_error_efficient_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N,
        (sqPartition N (by omega)).step ⟨0, by omega⟩
          ≠ (sqPartition N (by omega)).step ⟨1, by omega⟩ ∧
        IsDrivingMartingaleOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) ∧
        InSNOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) (walkTupleOn (sqPartition N (by omega))) ∧
        IsSolutionOn coinMeasure coinFiltration (sqPartition N (by omega)) coinInit
          (linearGenerator CoinSpace 1) (coinWalkOn (sqPartition N (by omega)))
          (linSolOn (sqPartition N (by omega)) coinInit) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := nonuniform_error_efficient_adapted_hypotheses
  exact ⟨h1, h2, h4, h5⟩

/-- The hypotheses of `nonuniform_error_reliable` hold together on the coin space with `T = 1`:
the linear generator satisfies (H.1) with `coinInit`, `G = I_1`, `α = β₁ = β₂ = L = 1`, and for
every `N ≥ 2` the partition `sqPartition N` has all steps at most `2 / N` and two different
steps, the coin walk is a driving martingale on it, `walkTupleOn` lies in its solution space and
`linSolOn` solves (2.1) on it. -/
theorem nonuniform_error_reliable_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N,
        (∀ i : Fin N, (sqPartition N (by omega)).step i ≤ 2 / N) ∧
        (sqPartition N (by omega)).step ⟨0, by omega⟩
          ≠ (sqPartition N (by omega)).step ⟨1, by omega⟩ ∧
        IsDrivingMartingaleOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) ∧
        InSNOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) (walkTupleOn (sqPartition N (by omega))) ∧
        IsSolutionOn coinMeasure coinFiltration (sqPartition N (by omega)) coinInit
          (linearGenerator CoinSpace 1) (coinWalkOn (sqPartition N (by omega)))
          (linSolOn (sqPartition N (by omega)) coinInit) := by
  obtain ⟨h1, h2, -, h4⟩ := nonuniform_error_reliable_adapted_hypotheses
  exact ⟨h1, h2, h4⟩

end MVFBSDE.Acceptance

namespace MVFBSDE

namespace LiteralZero

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m0} {n m d : ℕ}

/-- `x ↦ G x` as a continuous linear map. -/
def matL (G : Matrix (Fin m) (Fin n) ℝ) : Vec n →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)

@[simp] lemma matL_apply (G : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matL G x = Matrix.toEuclideanLin G x := rfl

/-- The map `z ↦ (v ↦ G ((β₁ (-G^* z)) v) - z v)`: on the last cell, the part of the increment of
`M` in (2.3) at `λ = 0` that is linear in the increment of the driver. -/
def cellLin (G : Matrix (Fin m) (Fin n) ℝ) (β₁ : ℝ) : Mat m d →L[ℝ] Vec d →L[ℝ] Vec m :=
  (ContinuousLinearMap.compL ℝ (Vec d) (Vec n) (Vec m) (matL G)).comp
      ((Mat.mulVecL (k := n) (l := d)).comp (β₁ • -(Mat.leftMulL (l := d) G.transpose)))
    - Mat.mulVecL

lemma cellLin_apply (G : Matrix (Fin m) (Fin n) ℝ) (β₁ : ℝ) (z : Mat m d) (v : Vec d) :
    cellLin G β₁ z v = Matrix.toEuclideanLin G (Mat.mulVec (β₁ • -Mat.leftMul G.transpose z) v)
      - Mat.mulVec z v :=
  rfl

/-- The sources of (2.3) whose only nonzero one is the terminal source `η = ζ e_o`. -/
def termSource (N : ℕ) (o : Fin m) (ζ : Ω → ℝ) : Sources Ω n m d N :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun ω => ζ ω • EuclideanSpace.single o 1⟩

omit [IsProbabilityMeasure P] in
lemma termSource_admissible {T : ℝ} {N : ℕ} (o : Fin m) {ζ : Ω → ℝ}
    (hζ : MemL2At P (𝓕 T) ζ) : (termSource (n := n) (d := d) N o ζ).Admissible P 𝓕 T N := by
  have h0 : ∀ {E : Type} [NormedAddCommGroup E] {k : ℕ},
      GridAdaptedL2 P 𝓕 T N (fun (_ : Fin k) (_ : Ω) => (0 : E)) :=
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩
  refine ⟨h0, h0, h0, ?_⟩
  let L : ℝ →L[ℝ] Vec m :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single o 1)
  have hL : (fun ω => ζ ω • EuclideanSpace.single o (1 : ℝ)) = L ∘ ζ := by
    funext ω; simp [L]
  refine ⟨?_, ?_⟩
  · rw [show (termSource (n := n) (d := d) N o ζ).η = L ∘ ζ from hL]
    exact L.continuous.comp_stronglyMeasurable hζ.1
  · rw [show (termSource (n := n) (d := d) N o ζ).η = L ∘ ζ from hL]
    exact L.comp_memLp' hζ.2

/-- On the last cell `[t_{N-1}, T)` of a grid, a literal solution of (2.3) at `λ = 0` for the
sources `termSource N o ζ` forces the martingale `t ↦ 𝔼[ζ | 𝓕_t]` to be an affine function of
`W_t - W_{t_{N-1}}` with coefficients that do not depend on `t`, whatever the generator. -/
theorem rep_lastCell {T : ℝ} (hT0 : 0 < T) {N : ℕ} (hN : 1 ≤ N) {W : ℝ → Ω → Vec d}
    (hW : Bridges.IsContinuousDriver P 𝓕 T N W) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (o : Fin m) {ζ : Ω → ℝ}
    (hζ : MemL2At P (𝓕 T) ζ) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    {M : ℝ → Ω → Vec m} (hlit : Bridges.LiteralInSN P 𝓕 T N W X Y Z M)
    (hs : SolvesLambda P T N G β₁ β₂ 0 ξ₀ gen (termSource N o ζ) (Bridges.gridValues T N W)
      (Bridges.literalTuple T N X Y Z M)) :
    ∃ (c : Ω → ℝ) (ℓ : Ω → Vec d →L[ℝ] ℝ), ∀ t, gridTime T N (N - 1) ≤ t → t < T →
      P[ζ | 𝓕 t] =ᵐ[P] fun ω => c ω + ℓ ω (W t ω - W (gridTime T N (N - 1)) ω) := by
  set a := gridTime T N (N - 1) with ha
  set τ := stepSize T N with hτ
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
  have hXa := hlit.X_L2 a ⟨ha0, haT.le⟩
  have hYa := hlit.Y_L2 a ⟨ha0, haT.le⟩
  have hZa := hlit.Z_L2 a ⟨ha0, haT.le⟩
  have hMa := hlit.M_L2 a ⟨ha0, haT.le⟩
  have hMT : Integrable (M T) P := hlit.martingale.integrable T ⟨hT0.le, le_rfl⟩
  have hWT := hW.adaptedL2 T ⟨hT0.le, le_rfl⟩
  have hWa := hW.adaptedL2 a ⟨ha0, haT.le⟩
  set e : Vec m := EuclideanSpace.single o 1 with he
  set Ψx : Vec n →L[ℝ] Vec m := matL G + τ • β₂ • matL G with hΨx
  set Ψy : Vec m →L[ℝ] Vec m :=
    (matL G).comp (τ • β₁ • -(matL G.transpose)) - ContinuousLinearMap.id ℝ (Vec m) with hΨy
  set C : Ω → Vec m := fun ω => Ψx (X a ω) + Ψy (Y a ω) with hC
  set Λ : Mat m d →L[ℝ] Vec d →L[ℝ] Vec m := cellLin G β₁ with hΛ
  have key : (fun ω => M T ω - M a ω) =ᵐ[P]
      ((fun ω => ζ ω • e) + C + fun ω => Λ (Z a ω) (W T ω - W a ω)) := by
    filter_upwards [hs.forward i, hs.backward i, hs.terminal] with ω h1 h2 h3
    simp only [increment_apply, Bridges.literalTuple, Bridges.gridValues, hsucc, hcast, hlast,
      hi, termSource, sub_zero, one_smul, zero_smul, add_zero, ← hτ, ← he] at h1 h2 h3
    have hX : X T ω = X a ω + (X T ω - X a ω) := by abel
    have hM : M T ω - M a ω = Y T ω - Y a ω + τ • β₂ • Matrix.toEuclideanLin G (X a ω)
        - Mat.mulVec (Z a ω) (W T ω - W a ω) := by rw [h2]; abel
    rw [hM, h3, hX, h1]
    simp only [Pi.add_apply, C]
    rw [hΛ, cellLin_apply]
    simp only [Ψx, Ψy, add_apply, sub_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, matL_apply, map_add,
      map_smul, map_neg]
    module
  -- integrability and measurability of the pieces
  have hζe_L2 : MemLp (fun ω => ζ ω • e) 2 P :=
    (termSource_admissible (n := n) (d := d) (N := N) (P := P) (𝓕 := 𝓕) o hζ).η.2
  have hζe_int := hζe_L2.integrable one_le_two
  have hC_meas : StronglyMeasurable[𝓕 a] C :=
    (Ψx.continuous.comp_stronglyMeasurable hXa.1).add (Ψy.continuous.comp_stronglyMeasurable hYa.1)
  have hC_int : Integrable C P := ((Ψx.comp_memLp' hXa.2).add (Ψy.comp_memLp' hYa.2)).integrable
    one_le_two
  have hMa_int : Integrable (M a) P := hMa.2.integrable one_le_two
  have hWa_int : Integrable (W a) P := hWa.2.integrable one_le_two
  have hWT_int : Integrable (W T) P := hWT.2.integrable one_le_two
  have hΔW_int : Integrable (fun ω => W T ω - W a ω) P := hWT_int.sub hWa_int
  have hΛ_int : Integrable (fun ω => Λ (Z a ω) (W T ω - W a ω)) P := by
    refine (((hMT.sub hMa_int).sub hζe_int).sub hC_int).congr ?_
    filter_upwards [key] with ω hω
    simp only [Pi.sub_apply, Pi.add_apply] at hω ⊢
    rw [hω]
    abel
  refine ⟨fun ω => -(C ω o), fun ω => -((EuclideanSpace.proj o).comp (Λ (Z a ω))),
    fun t hat htT => ?_⟩
  have ht0 : 0 ≤ t := ha0.trans hat
  have hle : 𝓕 a ≤ 𝓕 t := 𝓕.mono hat
  -- the increment of `M` has conditional mean zero
  have hMt : P[M T | 𝓕 t] =ᵐ[P] M t := hlit.martingale.condExp t T ht0 htT.le le_rfl
  have hstep : M t = M a := hlit.step_M i t ⟨hat, by rw [hip]; exact htT⟩
  have hF : P[fun ω => M T ω - M a ω | 𝓕 t] =ᵐ[P] 0 := by
    have h1 := condExp_sub hMT hMa_int (𝓕 t)
    have h2 : P[M a | 𝓕 t] = M a :=
      condExp_of_stronglyMeasurable (𝓕.le t) (hMa.1.mono hle) hMa_int
    filter_upwards [h1, hMt] with ω e1 e2
    rw [show (fun ω => M T ω - M a ω) = M T - M a from rfl, e1, Pi.sub_apply, e2, h2, hstep,
      sub_self, Pi.zero_apply]
  have hR := (condExp_congr_ae (m := 𝓕 t) key).symm.trans hF
  have hadd1 := condExp_add (hζe_int.add hC_int) hΛ_int (𝓕 t)
  have hadd2 := condExp_add hζe_int hC_int (𝓕 t)
  have hCt : P[C | 𝓕 t] = C := condExp_of_stronglyMeasurable (𝓕.le t) (hC_meas.mono hle) hC_int
  have hpull := condExp_bilin_of_stronglyMeasurable_left (m := 𝓕 t) (μ := P) Λ (f := Z a)
    (g := fun ω => W T ω - W a ω) (hZa.1.mono hle) hΛ_int hΔW_int
  have hΔ : P[fun ω => W T ω - W a ω | 𝓕 t] =ᵐ[P] fun ω => W t ω - W a ω := by
    have h1 := condExp_sub hWT_int hWa_int (𝓕 t)
    have h2 : P[W a | 𝓕 t] = W a :=
      condExp_of_stronglyMeasurable (𝓕.le t) (hWa.1.mono hle) hWa_int
    have h3 := hW.martingale.condExp t T ht0 htT.le le_rfl
    filter_upwards [h1, h3] with ω e1 e3
    rw [show (fun ω => W T ω - W a ω) = W T - W a from rfl, e1, Pi.sub_apply, e3, h2]
  have hcoord := (EuclideanSpace.proj o : Vec m →L[ℝ] ℝ).comp_condExp_comm (m := 𝓕 t) hζe_int
  have hfun : (⇑(EuclideanSpace.proj o : Vec m →L[ℝ] ℝ) ∘ fun ω => ζ ω • e) = ζ := by
    funext ω; simp [e]
  rw [hfun] at hcoord
  filter_upwards [hR, hadd1, hadd2, hpull, hΔ, hcoord] with ω r1 a1 a2 p1 d1 c1
  rw [a1, Pi.add_apply, a2, Pi.add_apply, hCt, p1, d1, Pi.zero_apply] at r1
  rw [← c1]
  have r2 := congrArg (fun v : Vec m => v o) r1
  simp only [PiLp.add_apply, PiLp.zero_apply] at r2
  simp only [Function.comp_apply, neg_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply]
  linarith

omit [IsProbabilityMeasure P] in
/-- No `d + 1` vectors `w_l` of `ℝ^d` and functionals `ℓ_j` satisfy `ℓ_j(w_l) = ζ_j` for `j ≤ l`
and `ℓ_j(w_l) = 0` for `l < j` with every `ζ_j ≠ 0`: the matrix `(ℓ_j(w_l))` would be
triangular with a nonzero diagonal and have rank at most `d`. -/
theorem exists_eq_zero_of_triangular (ℓ : Fin (d + 1) → Vec d →L[ℝ] ℝ)
    (w : Fin (d + 1) → Vec d) (ζ : Fin (d + 1) → ℝ)
    (h : ∀ j l : Fin (d + 1), ℓ j (w l) = if (j : ℕ) ≤ l then ζ j else 0) :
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

/-- On a filtration `𝓕` and times `r_0 ≤ r_1 ≤ ⋯`, if each `ζ_j` is measurable for `𝓕_{r_{j+1}}`
with `𝔼[ζ_j² | 𝓕_{r_j}] = c > 0`, then with positive probability `ζ_0, …, ζ_{k-1}` all differ
from zero. -/
theorem pos_all_ne_zero {r : ℕ → ℝ} (hr : Monotone r) {ζ : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (k : ℕ) (hmeas : ∀ j < k, Measurable[𝓕 (r (j + 1))] (ζ j))
    (hint : ∀ j < k, Integrable (fun ω => ζ j ω ^ 2) P)
    (hcv : ∀ j < k, P[fun ω => ζ j ω ^ 2 | 𝓕 (r j)] =ᵐ[P] fun _ => c) :
    0 < P {ω | ∀ j < k, ζ j ω ≠ 0} ∧ MeasurableSet[𝓕 (r k)] {ω | ∀ j < k, ζ j ω ≠ 0} := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hpos, hA⟩ := ih (fun j hj => hmeas j (by omega)) (fun j hj => hint j (by omega))
      (fun j hj => hcv j (by omega))
    set A := {ω | ∀ j < k, ζ j ω ≠ 0}
    have hset : {ω | ∀ j < k + 1, ζ j ω ≠ 0} = A ∩ {ω | ζ k ω ≠ 0} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, A]
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact h1 j hj
        · rw [hj]; exact h2
    have hk : MeasurableSet[𝓕 (r (k + 1))] {ω | ζ k ω ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (hmeas k (by omega))
    refine ⟨?_, ?_⟩
    swap
    · rw [hset]
      exact (𝓕.mono (hr (Nat.le_succ k)) _ hA).inter hk
    rw [hset, pos_iff_ne_zero]
    intro h0
    have hA0 : MeasurableSet A := 𝓕.le _ _ hA
    have hzero : ∫ ω in A, ζ k ω ^ 2 ∂P = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hωA
      by_contra hne
      exact hω ⟨hωA, fun h => hne (by rw [h]; ring)⟩
    have hval : ∫ ω in A, ζ k ω ^ 2 ∂P = P.real A * c := by
      rw [← setIntegral_condExp (𝓕.le (r k)) (hint k (by omega)) hA,
        setIntegral_congr_ae hA0 ((hcv k (by omega)).mono fun ω h _ => h), setIntegral_const,
        smul_eq_mul]
    have hreal : 0 < P.real A := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hpos.ne' (measure_ne_top P A)
    rw [hval] at hzero
    exact (mul_pos hreal hc).ne' hzero

omit [IsProbabilityMeasure P] in
/-- A coordinate of a grid increment of a driver on `[0, T]` has conditional variance `τ_N` given
`𝓕_{t_i}`. -/
theorem condExp_sq_coord {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {V : ℝ → Ω → Vec d}
    (hV : Bridges.IsContinuousDriver P 𝓕 T N V) (i : Fin N) (k : Fin d) :
    P[fun ω => (V (gridTime T N ((i : ℕ) + 1)) ω k - V (gridTime T N i) ω k) ^ 2
      | 𝓕 (gridTime T N i)] =ᵐ[P] fun _ => stepSize T N := by
  have hD := hV.isDrivingMartingale hT hN
  set inc := increment (Bridges.gridValues T N V) i
  have h2 : MemLp inc 2 P := ((hD.adaptedL2 i.succ).2).sub ((hD.adaptedL2 i.castSucc).2)
  have hint := integrable_outer_of_memLp h2 h2
  let L : Mat d d →L[ℝ] ℝ := EuclideanSpace.proj (k, k)
  have hc := L.comp_condExp_comm (m := 𝓕 (gridTime T N i)) hint
  have hfun : (⇑L ∘ fun ω => Mat.outer (inc ω) (inc ω)) =
      fun ω => (V (gridTime T N ((i : ℕ) + 1)) ω k - V (gridTime T N i) ω k) ^ 2 := by
    funext ω
    simp [L, inc, Mat.outer, Mat.ofMatrix, Matrix.vecMulVec_apply, Bridges.gridValues, sq]
  rw [hfun] at hc
  filter_upwards [hV.condCov i, hc] with ω h1 h2'
  rw [← h2', Function.comp_apply, h1]
  simp [L, Mat.identity, Mat.ofMatrix]

/-- On a filtration with a driver `W` on `[0, T]` for the grid `π_N` and a driver `V` on `[0, T]`
for the grid `π_{(d+2)N}`, some admissible sources make (2.3) at `λ = 0` without a solution in the
solution space of Definition 2.1 on `[0, T]`, whatever `G`, `β₁`, `β₂`, the initial value and the
generator. The sources are `η = (V_{s_{j+1}} - V_{s_j})_0 e_0` for one of the `d + 1` first steps
`[s_j, s_{j+1}]` of the finer grid inside the last cell `[t_{N-1}, T]`: if all had solutions, the
martingales `𝔼[η | 𝓕_t]` on the last cell would be affine in `W_t - W_{t_{N-1}}`
(`rep_lastCell`), which forces one of the `d + 1` increments of `V` to vanish almost surely
(`exists_eq_zero_of_triangular`), while with positive probability none does
(`pos_all_ne_zero`). -/
theorem not_forall_literal_solvable_zero {T : ℝ} (hT0 : 0 < T) (hm : 0 < m) (hd : 0 < d)
    {N : ℕ} (hN : 1 ≤ N) {W V : ℝ → Ω → Vec d}
    (hW : Bridges.IsContinuousDriver P 𝓕 T N W)
    (hV : Bridges.IsContinuousDriver P 𝓕 T ((N - 1) * (d + 2) + (d + 2)) V)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) :
    ¬ ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m),
        Bridges.LiteralInSN P 𝓕 T N W X Y Z M ∧
        SolvesLambda P T N G β₁ β₂ 0 ξ₀ gen s (Bridges.gridValues T N W)
          (Bridges.literalTuple T N X Y Z M) := by
  intro hall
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
  set o : Fin m := ⟨0, hm⟩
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
    fun j hj => condExp_sq_coord hT0.le hN'1 hV ⟨Q + j, by omega⟩ o'
  have hrep : ∀ j : Fin (d + 1), ∃ (c : Ω → ℝ) (ℓ : Ω → Vec d →L[ℝ] ℝ), ∀ t, a ≤ t → t < T →
      P[ζ j | 𝓕 t] =ᵐ[P] fun ω => c ω + ℓ ω (W t ω - W a ω) := by
    intro j
    have hj : (j : ℕ) < K := by omega
    obtain ⟨X, Y, Z, M, hlit, hsol⟩ :=
      hall (termSource N o (ζ j)) (termSource_admissible o (hζT j hj))
    exact rep_lastCell hT0 hN hW G β₁ β₂ ξ₀ gen o (hζT j hj) hlit hsol
  choose c ℓ hcl using hrep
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
    refine exists_eq_zero_of_triangular (fun j => ℓ j ω) (fun l => W (s (l + 1)) ω - W a ω)
      (fun j => ζ j ω) fun j l => ?_
    have := h (j, l.succ)
    simp only [Fin.val_succ, hc0 j, zero_add] at this
    rw [this]
    simp only [Nat.add_le_add_iff_right]
  obtain ⟨hpos, -⟩ := pos_all_ne_zero (P := P) (𝓕 := 𝓕) hs_mono hτpos (d + 1)
    (fun j hj => (hζ_meas j (by omega)).measurable)
    (fun j hj => (hζ_L2 j (by omega)).integrable_sq) (fun j hj => hcv j (by omega))
  rw [ae_iff] at hall0
  refine hpos.ne' (measure_mono_null (fun ω hω => ?_) hall0)
  rintro ⟨j, hj⟩
  exact hω j j.isLt hj

end LiteralZero

end MVFBSDE

namespace MVFBSDE.Acceptance

/-- The hypothesis of Proposition 2.4 read literally (`PaperSpec.moc_bwd_imp_literal`) never holds
at `λ₀ = 0`: on every space and filtration with a family `N ↦ W^N` of driving martingales on
`[0, T]`, for every grid `π_N`, every `G`, `β₁`, `β₂`, initial value and generator, some
admissible sources make (2.3) at `λ = 0` on the grid values of `W^N` without a solution in the
solution space of Definition 2.1 on `[0, T]`. So Lemma 2.3 read literally fails in every such
setting, and the continuation of Theorem 2.5's proof cannot start from `λ₀ = 0` under this
reading. -/
theorem moc_bwd_imp_literal_hypothesis_zero :
    ∀ (n m d : ℕ), 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ),
    ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
    ∀ N : ℕ, 1 ≤ N →
      ¬ ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
        ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
          (M : ℝ → Ω → Vec m),
          Bridges.LiteralInSN P 𝓕 T N (W N) X Y Z M ∧
          SolvesLambda P T N G β₁ β₂ 0 ξ₀ gen s (Bridges.gridValues T N (W N))
            (Bridges.literalTuple T N X Y Z M) := by
  intro n m d hm hd T hT Ω m0 P _ 𝓕 ξ₀ gen G β₁ β₂ W hW N hN
  exact LiteralZero.not_forall_literal_solvable_zero hT hm hd hN (hW N hN)
    (hW _ (by omega)) G β₁ β₂ ξ₀ gen

/-- Proposition 2.4 read literally, `PaperSpec.moc_bwd_imp_literal`, is equivalent to its
restriction to `λ₀ ∈ (0, 1)`: at `λ₀ = 0` its hypothesis never holds
(`moc_bwd_imp_literal_hypothesis_zero`). -/
theorem moc_bwd_imp_literal_iff_pos : PaperSpec.moc_bwd_imp_literal ↔ (
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
  ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
  ∀ W : ℕ → ℝ → Ω → Vec d, (∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
  ∀ lam₀ ∈ Set.Ioo (0 : ℝ) 1,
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
      (Bridges.literalTuple T N X Y Z M).AEEq P (Bridges.literalTuple T N X' Y' Z' M')) := by
  constructor
  · intro h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH W hW
    obtain ⟨N₀, hN₀, hall⟩ := h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH W hW
    exact ⟨N₀, hN₀, fun N hN hNN lam₀ hlam => hall N hN hNN lam₀ ⟨hlam.1.le, hlam.2⟩⟩
  · intro h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH W hW
    obtain ⟨N₀, hN₀, hall⟩ := h n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH W hW
    refine ⟨N₀, hN₀, fun N hN hNN lam₀ hlam hyp => ?_⟩
    obtain rfl | hpos := hlam.1.eq_or_lt
    · exact (moc_bwd_imp_literal_hypothesis_zero n m d hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G β₁ β₂
        W hW N hN fun s hs => (hyp s hs).1).elim
    · exact hall N hN hNN lam₀ ⟨hpos, hlam.2⟩ hyp

/-- The hypotheses of `PaperSpec.moc_bwd_imp_literal` that come before `N₀` hold together on the
completed Wiener space with its augmented filtration: the generator `futureDrift S` of
`moc_bwd_imp_admissible` satisfies (H.1) with the initial value `1`, `G = I_1`, `α = 1`,
`β₁ = β₂ = 1/2`, `L = 2`, and for every `N ≥ 1` the Brownian grid extended to `[0, 1]`
(`S.continuousDriver 1 N (S.gridW 1 N)`) is a driving martingale on `[0, 1]` for `π_N`. The
hypothesis on `λ₀` then fails at `λ₀ = 0` for every `N` (`moc_bwd_imp_literal_hypothesis_zero`). -/
theorem moc_bwd_imp_literal_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 ∧
      ∀ N : ℕ, 1 ≤ N →
        Bridges.IsContinuousDriver P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N)) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, S.futureDrift_assumptionH1, fun N hN =>
    S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N)⟩

end MVFBSDE.Acceptance
