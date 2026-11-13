/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PartitionStabilityEstimate
import MVFBSDE.StabilityTheorem

/-!
# The stability estimate of Proposition 2.1 on a partition

Proposition 2.1 (arXiv v3; Proposition 2.4 of the journal version) with adapted coefficients on
a partition of `[0, T]` whose steps are small: there are `τ₀ > 0` and `C > 0`, functions of `T`
and the constants of (H.1) only, such that on every partition with all steps at most `τ₀` the
error between two solutions of the family (2.3) is at most `C` times the data terms, the sums
weighted by the steps `Δ_i`.

* `StabOn.errorSqOn_le_of_real` passes from a bound in real numbers in the setting
  `StabOn.Setting` to the estimate in `[0, ∞]`.
* `StabOn.exists_step_const` gives the step and the constant of the real bound.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

namespace StabOn

open Stab hiding Setting db dσ df coef_sm coef_diff

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {π : Partition T N} {W : Fin (N + 1) → Ω → Vec d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ} {gen gen' : Generator Ω n m d}
  {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N}

set_option maxHeartbeats 1600000 in
-- The passage between `[0, ∞]` and `ℝ` runs over many terms.
/-- **From the real bound to the estimate.** If, in the setting `Setting` (finite data terms),
`𝔼|δX_k|² + 𝔼|δY_k|² ≤ C₀ D` for every `k` and `∑ 𝔼|δZ_i|² Δ_i + 𝔼|δM_N|² ≤ C₀ D`, then the error
is at most `2 C₀` times the right-hand side of Proposition 2.1, finite or not. -/
theorem errorSqOn_le_of_real (hT : 0 < T) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (had' : gen'.IsAdapted 𝓕 T) (hN : 1 ≤ N)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hs : s.AdmissibleOn P 𝓕 π) (hs' : s'.AdmissibleOn P 𝓕 π)
    (hξ : MemL2At P (𝓕 0) ξ₀) (hξ' : MemL2At P (𝓕 0) ξ₀') (hW : IsDrivingMartingaleOn P 𝓕 π W)
    (hu : InSNOn P 𝓕 π W u) (husol : SolvesLambdaOn P π G β₁ β₂ lam ξ₀ gen s W u)
    (hv : InSNOn P 𝓕 π W v) (hvsol : SolvesLambdaOn P π G β₁ β₂ lam ξ₀' gen' s' W v)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hreal : Setting P 𝓕 π G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v →
      (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i)) ∧
      ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * π.step i
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i)) :
    errorSqOn P π u v ≤ ENNReal.ofReal (2 * C₀) *
      (meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
        + meanSq P (fun ω => lam • (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
            - gen'.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))) + s.η ω - s'.η ω)
        + ∑ i : Fin N,
            (meanSq P (fun ω => lam • (gen.f ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
                - gen'.f ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))) + s.γ i ω - s'.γ i ω)
                * ENNReal.ofReal (π.step i)
              + meanSq P (fun ω => lam • (gen.b ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
                - gen'.b ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))) + s.φ i ω - s'.φ i ω)
                * ENNReal.ofReal (π.step i)
              + meanSq P (fun ω => lam • (gen.σ ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
                - gen'.σ ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))) + s.ψ i ω - s'.ψ i ω)
                * ENNReal.ofReal (π.step i))) := by
  -- the data terms as `db`, `dσ`, `df`, `dg`
  have eg : (fun ω => lam • (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
      - gen'.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))) + s.η ω - s'.η ω)
      = Stab.dg P N lam gen gen' s s' v := by funext ω; simp only [Stab.dg, add_sub_assoc]
  have ef : ∀ i : Fin N, (fun ω => lam • (gen.f ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
      - gen'.f ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))) + s.γ i ω - s'.γ i ω)
      = df P π lam gen gen' s s' v i := fun i => by funext ω; simp only [df, add_sub_assoc]
  have eb : ∀ i : Fin N, (fun ω => lam • (gen.b ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
      - gen'.b ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))) + s.φ i ω - s'.φ i ω)
      = db P π lam gen gen' s s' v i := fun i => by funext ω; simp only [db, add_sub_assoc]
  have eσ : ∀ i : Fin N, (fun ω => lam • (gen.σ ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
      - gen'.σ ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))) + s.ψ i ω - s'.ψ i ω)
      = dσ P π lam gen gen' s s' v i := fun i => by funext ω; simp only [dσ, add_sub_assoc]
  rw [eg]
  simp only [ef, eb, eσ]
  have hC2 : ENNReal.ofReal (2 * C₀) ≠ 0 := by simp; linarith
  by_cases hR : meanSq P (fun ω => ξ₀ ω - ξ₀' ω) + meanSq P (Stab.dg P N lam gen gen' s s' v)
      + ∑ i : Fin N, (meanSq P (df P π lam gen gen' s s' v i) * ENNReal.ofReal (π.step i)
        + meanSq P (db P π lam gen gen' s s' v i) * ENNReal.ofReal (π.step i)
        + meanSq P (dσ P π lam gen gen' s s' v i) * ENNReal.ofReal (π.step i)) = ∞
  · rw [hR, ENNReal.mul_top hC2]; exact le_top
  have hR' := lt_top_iff_ne_top.2 hR
  simp only [ENNReal.add_lt_top] at hR'
  obtain ⟨⟨-, hgfin⟩, hsum⟩ := hR'
  rw [ENNReal.sum_lt_top] at hsum
  have hdf : ∀ i, meanSq P (df P π lam gen gen' s s' v i) < ∞ := fun i =>
    lt_top_of_mul_ofReal_lt_top (π.step_pos i) ((ENNReal.add_lt_top.1
      (ENNReal.add_lt_top.1 (hsum i (mem_univ i))).1).1)
  have hdb : ∀ i, meanSq P (db P π lam gen gen' s s' v i) < ∞ := fun i =>
    lt_top_of_mul_ofReal_lt_top (π.step_pos i) ((ENNReal.add_lt_top.1
      (ENNReal.add_lt_top.1 (hsum i (mem_univ i))).1).2)
  have hdσ : ∀ i, meanSq P (dσ P π lam gen gen' s s' v i) < ∞ := fun i =>
    lt_top_of_mul_ofReal_lt_top (π.step_pos i) (ENNReal.add_lt_top.1 (hsum i (mem_univ i))).2
  -- measurability of the data terms
  have hb : ∀ i : Fin N, StronglyMeasurable (db P π lam gen gen' s s' v i) := fun i =>
    ((((coef_sm gen.b had.b hv i).sub (coef_sm gen'.b had'.b hv i)).const_smul
      lam).add ((hs.φ i).1.sub (hs'.φ i).1)).mono (𝓕.le _)
  have hσ : ∀ i : Fin N, StronglyMeasurable (dσ P π lam gen gen' s s' v i) := fun i =>
    ((((coef_sm gen.σ had.σ hv i).sub (coef_sm gen'.σ had'.σ hv i)).const_smul
      lam).add ((hs.ψ i).1.sub (hs'.ψ i).1)).mono (𝓕.le _)
  have hf : ∀ i : Fin N, StronglyMeasurable (df P π lam gen gen' s s' v i) := fun i =>
    ((((coef_sm gen.f had.f hv i).sub (coef_sm gen'.f had'.f hv i)).const_smul
      lam).add ((hs.γ i).1.sub (hs'.γ i).1)).mono (𝓕.le _)
  have hg : AEStronglyMeasurable (Stab.dg P N lam gen gen' s s' v) P := by
    set XN' := v.X (Fin.last N)
    have hXN' := (hv.X (Fin.last N)).2
    have hTN : π.t (Fin.last N) ≤ T := π.t_last.le
    have h1 : Measurable[𝓕 T] fun ω => gen.g ω (XN' ω) (law P XN') :=
      measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN'))
        (had.g _ (law_mem_P2 hXN')) ((hv.X _).1.mono (𝓕.mono hTN)).measurable
    have h2 : Measurable[𝓕 T] fun ω => gen'.g ω (XN' ω) (law P XN') :=
      measurable_comp_prodMk (φ := fun ω x => gen'.g ω x (law P XN'))
        (had'.g _ (law_mem_P2 hXN')) ((hv.X _).1.mono (𝓕.mono hTN)).measurable
    exact ((((h1.sub h2).const_smul lam).add ((hs.η.1.sub hs'.η.1).measurable)).mono
      (𝓕.le T) le_rfl).aestronglyMeasurable
  have S : Setting P 𝓕 π G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v :=
    { T_pos := hT, H1 := hH, adapted := had, adapted' := had', N_pos := hN, lam_mem := hlam,
      src := hs, src' := hs', init := hξ, init' := hξ', drv := hW, u_mem := hu,
      u_sol := husol, v_mem := hv, v_sol := hvsol,
      db_L2 := fun i => memLp_of_meanSq_lt_top (hb i).aestronglyMeasurable (hdb i),
      dσ_L2 := fun i => memLp_of_meanSq_lt_top (hσ i).aestronglyMeasurable (hdσ i),
      df_L2 := fun i => memLp_of_meanSq_lt_top (hf i).aestronglyMeasurable (hdf i),
      dg_L2 := memLp_of_meanSq_lt_top hg hgfin }
  obtain ⟨hk, hz⟩ := hreal S
  -- the right-hand side as a real number
  have nn : ∀ {E : Type _} [NormedAddCommGroup E] (U : Ω → E), 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P :=
    fun U => integral_nonneg fun _ => by positivity
  set ξ := ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
  set Dg := ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
  set fs : Fin N → ℝ := fun i => ∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set bs : Fin N → ℝ := fun i => ∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set σs : Fin N → ℝ := fun i => ∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
  have hfs : ∀ i, 0 ≤ fs i := fun i => nn _
  have hbs : ∀ i, 0 ≤ bs i := fun i => nn _
  have hσs : ∀ i, 0 ≤ σs i := fun i => nn _
  set D := ξ + Dg + ∑ i : Fin N, fs i * π.step i + ∑ i : Fin N, bs i * π.step i
    + ∑ i : Fin N, σs i * π.step i with hD
  have hS1 : 0 ≤ ∑ i : Fin N, fs i * π.step i :=
    sum_nonneg fun i _ => mul_nonneg (hfs i) (π.step_pos i).le
  have hS2 : 0 ≤ ∑ i : Fin N, bs i * π.step i :=
    sum_nonneg fun i _ => mul_nonneg (hbs i) (π.step_pos i).le
  have hS3 : 0 ≤ ∑ i : Fin N, σs i * π.step i :=
    sum_nonneg fun i _ => mul_nonneg (hσs i) (π.step_pos i).le
  have hξ0 : 0 ≤ ξ := nn _
  have hDg0 : 0 ≤ Dg := nn _
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hRD : meanSq P (fun ω => ξ₀ ω - ξ₀' ω) + meanSq P (Stab.dg P N lam gen gen' s s' v)
      + ∑ i : Fin N, (meanSq P (df P π lam gen gen' s s' v i) * ENNReal.ofReal (π.step i)
        + meanSq P (db P π lam gen gen' s s' v i) * ENNReal.ofReal (π.step i)
        + meanSq P (dσ P π lam gen gen' s s' v i) * ENNReal.ofReal (π.step i))
      = ENNReal.ofReal D := by
    rw [meanSq_eq_ofReal_integral (X := fun ω => ξ₀ ω - ξ₀' ω) (hξ.2.sub hξ'.2),
      meanSq_eq_ofReal_integral S.dg_L2]
    simp only [fun i => meanSq_eq_ofReal_integral (S.df_L2 i),
      fun i => meanSq_eq_ofReal_integral (S.db_L2 i),
      fun i => meanSq_eq_ofReal_integral (S.dσ_L2 i)]
    rw [hD, ENNReal.ofReal_add (by linarith) hS3, ENNReal.ofReal_add (by linarith) hS2,
      ENNReal.ofReal_add (by linarith) hS1, ENNReal.ofReal_add hξ0 hDg0,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hfs i) (π.step_pos i).le,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hbs i) (π.step_pos i).le,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hσs i) (π.step_pos i).le,
      sum_add_distrib, sum_add_distrib]
    simp only [ENNReal.ofReal_mul (hfs _), ENNReal.ofReal_mul (hbs _), ENNReal.ofReal_mul (hσs _)]
    ring
  rw [hRD, ← ENNReal.ofReal_mul (by linarith)]
  -- the error as a real number
  have h1 : (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
      + meanSq P (fun ω => u.Y i ω - v.Y i ω)) ≤ ENNReal.ofReal (C₀ * D) := by
    refine iSup_le fun i => ?_
    rw [meanSq_eq_ofReal_integral (S.dX_mem i).2, meanSq_eq_ofReal_integral (S.dY_mem i).2,
      ← ENNReal.ofReal_add (nn _) (nn _)]
    exact ENNReal.ofReal_le_ofReal (hk i)
  have h2 : ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (π.step i)
      + meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω)
      ≤ ENNReal.ofReal (C₀ * D) := by
    have e : ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (π.step i)
        + meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω)
        = ENNReal.ofReal (∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * π.step i
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P) := by
      rw [ENNReal.ofReal_add (sum_nonneg fun i _ => mul_nonneg (nn _) (π.step_pos i).le) (nn _),
        ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (nn _) (π.step_pos i).le,
        meanSq_eq_ofReal_integral (S.dM_mem (Fin.last N)).2]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [meanSq_eq_ofReal_integral (S.dZ_mem i).2, ENNReal.ofReal_mul (nn _)]
    rw [e]
    exact ENNReal.ofReal_le_ofReal hz
  unfold errorSqOn
  calc _ ≤ ENNReal.ofReal (C₀ * D) + ENNReal.ofReal (C₀ * D) := by
        rw [add_assoc]; exact add_le_add h1 h2
    _ = ENNReal.ofReal (2 * C₀ * D) := by
        have hCD : 0 ≤ C₀ * D := mul_nonneg hC₀.le hD0
        rw [← ENNReal.ofReal_add hCD hCD]; congr 1; ring

/-- **The constants of Proposition 2.1 on a partition.** For `G, α, β₁, β₂` satisfying the
conditions of (H.1)(1), `L` and `T > 0` there are a step `τ₀ > 0` and a constant `C₀ > 0`,
functions of `T, G, α, β₁, β₂, L` only, such that in every setting `StabOn.Setting` on a
partition with all steps at most `τ₀` the real bound holds with `C₀`. -/
theorem exists_step_const {T : ℝ} (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ}
    (L : ℝ) (hcst : MonotonicityConstants G α β₁ β₂) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ m0} {d N : ℕ} {π : Partition T N} {W : Fin (N + 1) → Ω → Vec d}
      {lam : ℝ} {gen gen' : Generator Ω n m d} {s s' : Sources Ω n m d N}
      {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N},
      Setting P 𝓕 π G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v → (∀ i, π.step i ≤ τ₀) →
      (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i)) ∧
      ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * π.step i
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i) := by
  by_cases h1 : 0 < β₁ ∧ m ≤ n
  · obtain ⟨c, hc, hcy, -⟩ := exists_lower_bound_Gt G hcst.rank h1.2 0
    refine ⟨c1Step T β₁ β₂ G L c, c1Step_pos hT.le h1.1 hc, c1Const T β₁ β₂ G L c,
      c1Const_pos hT.le h1.1 hc, fun S hτ => ?_⟩
    exact S.bound_case_one h1.1 hc hcy (Mat.lower_bound_leftMul G.transpose hc.le hcy) hτ le_rfl
  · have hnm : n ≤ m := by
      by_contra h
      rw [not_le] at h
      exact h1 ⟨hcst.beta₁_pos_of_lt h, h.le⟩
    have hαβ : 0 < α ∧ 0 < β₂ := by
      rcases lt_or_eq_of_le hnm with h | h
      · exact ⟨hcst.alpha_pos_of_gt h, hcst.beta₂_pos_of_gt h⟩
      · have hb : β₁ ≤ 0 := by
          by_contra hb
          exact h1 ⟨lt_of_not_ge hb, h.ge⟩
        have := hcst.alpha_add_beta₁_pos
        have := hcst.beta₁_add_beta₂_pos
        constructor <;> linarith
    obtain ⟨c, hc, hcx⟩ := exists_lower_bound_G G hcst.rank hnm
    refine ⟨c2Step T α β₁ β₂ G L c, c2Step_pos hT.le hαβ.1 hαβ.2 hc, c2Const T α β₁ β₂ G L c,
      c2Const_pos hT.le hαβ.1 hαβ.2 hc, fun S hτ => ?_⟩
    exact S.bound_case_two hαβ.1 hαβ.2 hc hcx hτ le_rfl

end StabOn

end MVFBSDE
