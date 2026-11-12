/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.StabilityEstimate

/-!
# The stability estimate of Proposition 2.1 with adapted coefficients

Proposition 2.1 of the paper (arXiv v3; Proposition 2.4 of the journal version) for adapted
generators: there are `N₀` and `C > 0` such that for `N ≥ N₀` the error between two solutions in
`𝒮_N` of the family (2.3) is at most `C` times the data terms.

* `Stab.errorSq_le_of_real` passes from a bound in real numbers in the setting `Stab.Setting`
  to the estimate in `[0, ∞]`, by a case split on the finiteness of the right-hand side.
* `Stab.stability_of_adapted` is the estimate, with `N₀` and `C` from the two cases of the proof.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

namespace Stab

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

lemma lt_top_of_mul_ofReal_lt_top {a : ℝ≥0∞} {τ : ℝ} (hτ : 0 < τ)
    (h : a * ENNReal.ofReal τ < ∞) : a < ∞ := by
  by_contra ha
  rw [not_lt, top_le_iff] at ha
  rw [ha, ENNReal.top_mul (by simpa using hτ)] at h
  exact lt_irrefl _ h

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ} {gen gen' : Generator Ω n m d}
  {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N}

set_option maxHeartbeats 1600000 in
-- The passage between `[0, ∞]` and `ℝ` runs over many terms.
/-- **From the real bound to the estimate.** If, in the setting `Setting` (finite data terms),
`𝔼|δX_k|² + 𝔼|δY_k|² ≤ C₀ D` for every `k` and `∑ 𝔼|δZ_i|² τ_N + 𝔼|δM_N|² ≤ C₀ D`, then the error
is at most `2 C₀` times the right-hand side of Proposition 2.1, finite or not. -/
theorem errorSq_le_of_real (hT : 0 < T) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (had' : gen'.IsAdapted 𝓕 T) (hN : 1 ≤ N)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hs : s.Admissible P 𝓕 T N) (hs' : s'.Admissible P 𝓕 T N)
    (hξ : MemL2At P (𝓕 0) ξ₀) (hξ' : MemL2At P (𝓕 0) ξ₀') (hW : IsDrivingMartingale P 𝓕 T N W)
    (hu : InSN P 𝓕 T N W u) (husol : SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u)
    (hv : InSN P 𝓕 T N W v) (hvsol : SolvesLambda P T N G β₁ β₂ lam ξ₀' gen' s' W v)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hreal : Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v →
      (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) ∧
      ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) :
    errorSq P T N u v ≤ ENNReal.ofReal (2 * C₀) *
      (meanSq P (fun ω => ξ₀ ω - ξ₀' ω)
        + meanSq P (fun ω => lam • (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
            - gen'.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))) + s.η ω - s'.η ω)
        + ∑ i : Fin N,
            (meanSq P (fun ω => lam • (gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
                - gen'.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + s.γ i ω - s'.γ i ω)
                * ENNReal.ofReal (stepSize T N)
              + meanSq P (fun ω => lam • (gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
                - gen'.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + s.φ i ω - s'.φ i ω)
                * ENNReal.ofReal (stepSize T N)
              + meanSq P (fun ω => lam • (gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
                - gen'.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + s.ψ i ω - s'.ψ i ω)
                * ENNReal.ofReal (stepSize T N))) := by
  set τ := stepSize T N with hτdef
  have hτ : 0 < τ := div_pos hT (by exact_mod_cast hN)
  -- the data terms as `db`, `dσ`, `df`, `dg`
  have eg : (fun ω => lam • (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
      - gen'.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))) + s.η ω - s'.η ω)
      = dg P N lam gen gen' s s' v := by funext ω; simp only [dg, add_sub_assoc]
  have ef : ∀ i : Fin N, (fun ω => lam • (gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - gen'.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + s.γ i ω - s'.γ i ω)
      = df P T N lam gen gen' s s' v i := fun i => by funext ω; simp only [df, add_sub_assoc]
  have eb : ∀ i : Fin N, (fun ω => lam • (gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - gen'.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + s.φ i ω - s'.φ i ω)
      = db P T N lam gen gen' s s' v i := fun i => by funext ω; simp only [db, add_sub_assoc]
  have eσ : ∀ i : Fin N, (fun ω => lam • (gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
      - gen'.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))) + s.ψ i ω - s'.ψ i ω)
      = dσ P T N lam gen gen' s s' v i := fun i => by funext ω; simp only [dσ, add_sub_assoc]
  rw [eg]
  simp only [ef, eb, eσ]
  have hC2 : ENNReal.ofReal (2 * C₀) ≠ 0 := by simp; linarith
  by_cases hR : meanSq P (fun ω => ξ₀ ω - ξ₀' ω) + meanSq P (dg P N lam gen gen' s s' v)
      + ∑ i : Fin N, (meanSq P (df P T N lam gen gen' s s' v i) * ENNReal.ofReal τ
        + meanSq P (db P T N lam gen gen' s s' v i) * ENNReal.ofReal τ
        + meanSq P (dσ P T N lam gen gen' s s' v i) * ENNReal.ofReal τ) = ∞
  · rw [hR, ENNReal.mul_top hC2]; exact le_top
  have hR' := lt_top_iff_ne_top.2 hR
  simp only [ENNReal.add_lt_top] at hR'
  obtain ⟨⟨-, hgfin⟩, hsum⟩ := hR'
  rw [ENNReal.sum_lt_top] at hsum
  have hdf : ∀ i, meanSq P (df P T N lam gen gen' s s' v i) < ∞ := fun i =>
    lt_top_of_mul_ofReal_lt_top hτ ((ENNReal.add_lt_top.1
      (ENNReal.add_lt_top.1 (hsum i (mem_univ i))).1).1)
  have hdb : ∀ i, meanSq P (db P T N lam gen gen' s s' v i) < ∞ := fun i =>
    lt_top_of_mul_ofReal_lt_top hτ ((ENNReal.add_lt_top.1
      (ENNReal.add_lt_top.1 (hsum i (mem_univ i))).1).2)
  have hdσ : ∀ i, meanSq P (dσ P T N lam gen gen' s s' v i) < ∞ := fun i =>
    lt_top_of_mul_ofReal_lt_top hτ (ENNReal.add_lt_top.1 (hsum i (mem_univ i))).2
  -- measurability of the data terms
  have hb : ∀ i : Fin N, StronglyMeasurable (db P T N lam gen gen' s s' v i) := fun i =>
    ((((coef_sm hT.le hN gen.b had.b hv i).sub (coef_sm hT.le hN gen'.b had'.b hv i)).const_smul
      lam).add ((hs.φ i).1.sub (hs'.φ i).1)).mono (𝓕.le _)
  have hσ : ∀ i : Fin N, StronglyMeasurable (dσ P T N lam gen gen' s s' v i) := fun i =>
    ((((coef_sm hT.le hN gen.σ had.σ hv i).sub (coef_sm hT.le hN gen'.σ had'.σ hv i)).const_smul
      lam).add ((hs.ψ i).1.sub (hs'.ψ i).1)).mono (𝓕.le _)
  have hf : ∀ i : Fin N, StronglyMeasurable (df P T N lam gen gen' s s' v i) := fun i =>
    ((((coef_sm hT.le hN gen.f had.f hv i).sub (coef_sm hT.le hN gen'.f had'.f hv i)).const_smul
      lam).add ((hs.γ i).1.sub (hs'.γ i).1)).mono (𝓕.le _)
  have hg : AEStronglyMeasurable (dg P N lam gen gen' s s' v) P := by
    set XN' := v.X (Fin.last N)
    have hXN' := (hv.X (Fin.last N)).2
    have hTN : gridTime T N (Fin.last N : ℕ) ≤ T := (gridTime_mem_Icc hT.le hN le_rfl).2
    have h1 : Measurable[𝓕 T] fun ω => gen.g ω (XN' ω) (law P XN') :=
      measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN'))
        (had.g _ (law_mem_P2 hXN')) ((hv.X _).1.mono (𝓕.mono hTN)).measurable
    have h2 : Measurable[𝓕 T] fun ω => gen'.g ω (XN' ω) (law P XN') :=
      measurable_comp_prodMk (φ := fun ω x => gen'.g ω x (law P XN'))
        (had'.g _ (law_mem_P2 hXN')) ((hv.X _).1.mono (𝓕.mono hTN)).measurable
    exact ((((h1.sub h2).const_smul lam).add ((hs.η.1.sub hs'.η.1).measurable)).mono
      (𝓕.le T) le_rfl).aestronglyMeasurable
  have S : Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v :=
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
  set Dg := ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
  set fs : Fin N → ℝ := fun i => ∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set bs : Fin N → ℝ := fun i => ∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set σs : Fin N → ℝ := fun i => ∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
  have hfs : ∀ i, 0 ≤ fs i := fun i => nn _
  have hbs : ∀ i, 0 ≤ bs i := fun i => nn _
  have hσs : ∀ i, 0 ≤ σs i := fun i => nn _
  set D := ξ + Dg + ∑ i : Fin N, fs i * τ + ∑ i : Fin N, bs i * τ + ∑ i : Fin N, σs i * τ
    with hD
  have hS1 : 0 ≤ ∑ i : Fin N, fs i * τ := sum_nonneg fun i _ => mul_nonneg (hfs i) hτ.le
  have hS2 : 0 ≤ ∑ i : Fin N, bs i * τ := sum_nonneg fun i _ => mul_nonneg (hbs i) hτ.le
  have hS3 : 0 ≤ ∑ i : Fin N, σs i * τ := sum_nonneg fun i _ => mul_nonneg (hσs i) hτ.le
  have hξ0 : 0 ≤ ξ := nn _
  have hDg0 : 0 ≤ Dg := nn _
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hRD : meanSq P (fun ω => ξ₀ ω - ξ₀' ω) + meanSq P (dg P N lam gen gen' s s' v)
      + ∑ i : Fin N, (meanSq P (df P T N lam gen gen' s s' v i) * ENNReal.ofReal τ
        + meanSq P (db P T N lam gen gen' s s' v i) * ENNReal.ofReal τ
        + meanSq P (dσ P T N lam gen gen' s s' v i) * ENNReal.ofReal τ) = ENNReal.ofReal D := by
    rw [meanSq_eq_ofReal_integral (X := fun ω => ξ₀ ω - ξ₀' ω) (hξ.2.sub hξ'.2),
      meanSq_eq_ofReal_integral S.dg_L2]
    simp only [fun i => meanSq_eq_ofReal_integral (S.df_L2 i),
      fun i => meanSq_eq_ofReal_integral (S.db_L2 i),
      fun i => meanSq_eq_ofReal_integral (S.dσ_L2 i)]
    rw [hD, ENNReal.ofReal_add (by linarith) hS3, ENNReal.ofReal_add (by linarith) hS2,
      ENNReal.ofReal_add (by linarith) hS1, ENNReal.ofReal_add hξ0 hDg0,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hfs i) hτ.le,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hbs i) hτ.le,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hσs i) hτ.le,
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
  have h2 : ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal τ
      + meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω)
      ≤ ENNReal.ofReal (C₀ * D) := by
    have e : ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal τ
        + meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω)
        = ENNReal.ofReal (∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * τ
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P) := by
      rw [ENNReal.ofReal_add (sum_nonneg fun i _ => mul_nonneg (nn _) hτ.le) (nn _),
        ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (nn _) hτ.le,
        meanSq_eq_ofReal_integral (S.dM_mem (Fin.last N)).2]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [meanSq_eq_ofReal_integral (S.dZ_mem i).2, ENNReal.ofReal_mul (nn _)]
    rw [e]
    exact ENNReal.ofReal_le_ofReal hz
  unfold errorSq
  calc _ ≤ ENNReal.ofReal (C₀ * D) + ENNReal.ofReal (C₀ * D) := by
        rw [add_assoc]; exact add_le_add h1 h2
    _ = ENNReal.ofReal (2 * C₀ * D) := by
        have hCD : 0 ≤ C₀ * D := mul_nonneg hC₀.le hD0
        rw [← ENNReal.ofReal_add hCD hCD]; congr 1; ring

section Constants

variable {T α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {L c : ℝ}

lemma pos_div_add_one {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a / (b + 1) :=
  div_pos ha (by linarith)

lemma c1Step_pos (hT : 0 ≤ T) (hβ₁ : 0 < β₁) (hc : 0 < c) : 0 < c1Step T β₁ β₂ G L c := by
  have := (fwdConst_pos T β₁ G L).le
  have := (aprioriConstant_pos G β₁ β₂ L).le
  refine lt_min (bwdStep_pos β₂ G L) (pos_div_add_one (by positivity) ?_)
  have : 0 ≤ (1 + T) * fwdConst T β₁ G L := mul_nonneg (by linarith) (by assumption)
  positivity

lemma c1Const_pos (hT : 0 ≤ T) (hβ₁ : 0 < β₁) (hc : 0 < c) : 0 < c1Const T β₁ β₂ G L c := by
  have hF := fwdConst_pos T β₁ G L
  have hB := (bwdConst_pos T β₂ G L).le
  have h1 : 0 < c1ε₁ T β₁ β₂ G L c := pos_div_add_one (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by linarith) hF.le))
  have h2 : 0 < c1ε₂ T β₁ G L c := pos_div_add_one (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by linarith) hF.le))
  have hW : 0 ≤ c1KW T β₁ β₂ G L c := by unfold c1KW; positivity
  have h3 : 0 ≤ (1 + T) * (fwdConst T β₁ G L * (1 + c1KW T β₁ β₂ G L c)) :=
    mul_nonneg (by linarith) (by positivity)
  unfold c1Const
  positivity

lemma c2Step_pos (hT : 0 ≤ T) (hα : 0 < α) (hβ₂ : 0 < β₂) (hc : 0 < c) :
    0 < c2Step T α β₁ β₂ G L c := by
  have hm : 0 < c2m₀ α β₂ := lt_min (lt_min one_pos hα) hβ₂
  have := (bwdConst_pos T β₂ G L).le
  have := (aprioriConstant_pos G β₁ β₂ L).le
  refine lt_min (bwdStep_pos β₂ G L) (pos_div_add_one (by positivity) ?_)
  have : 0 ≤ (1 + T) * bwdConst T β₂ G L := mul_nonneg (by linarith) (by assumption)
  positivity

lemma c2Const_pos (hT : 0 ≤ T) (hα : 0 < α) (hβ₂ : 0 < β₂) (hc : 0 < c) :
    0 < c2Const T α β₁ β₂ G L c := by
  have hm : 0 < c2m₀ α β₂ := lt_min (lt_min one_pos hα) hβ₂
  have hF := fwdConst_pos T β₁ G L
  have hB := (bwdConst_pos T β₂ G L).le
  have h1 : 0 < c2ε₁ T α β₂ G L c := pos_div_add_one (by positivity) (by positivity)
  have h3 : 0 < c2ε₃ T α β₂ G L c := pos_div_add_one (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by linarith) hB))
  have hQ : 0 ≤ c2KQ T α β₂ G L c := by unfold c2KQ; positivity
  have h4 : 0 ≤ (1 + T) * (bwdConst T β₂ G L * (c2KQ T α β₂ G L c + 1)) :=
    mul_nonneg (by linarith) (by positivity)
  unfold c2Const
  positivity

end Constants

/-- **The constants of Proposition 2.1.** For `G, α, β₁, β₂` satisfying the conditions of
(H.1)(1), `L` and `T > 0` there are a step `τ₀ > 0` and a constant `C₀ > 0`, functions of
`T, G, α, β₁, β₂, L` only, such that in every setting `Setting` with `τ_N ≤ τ₀` the real bound
holds with `C₀`, whatever the dimension `d` and the probability space. -/
theorem exists_step_const {T : ℝ} (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ}
    (L : ℝ) (hcst : MonotonicityConstants G α β₁ β₂) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ m0} {d N : ℕ} {W : Fin (N + 1) → Ω → Vec d} {lam : ℝ}
      {gen gen' : Generator Ω n m d} {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n}
      {u v : Tuple Ω n m d N},
      Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v → stepSize T N ≤ τ₀ →
      (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) ∧
      ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N
          + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
        ≤ C₀ * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
          + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N) := by
  by_cases h1 : 0 < β₁ ∧ m ≤ n
  · obtain ⟨c, hc, hcy, -⟩ := exists_lower_bound_Gt G hcst.rank h1.2 0
    refine ⟨c1Step T β₁ β₂ G L c, c1Step_pos hT.le h1.1 hc, c1Const T β₁ β₂ G L c,
      c1Const_pos hT.le h1.1 hc, fun S hτ => ?_⟩
    exact S.bound_case_one h1.1 hc hcy (Mat.lower_bound_leftMul G.transpose hc.le hcy) hτ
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
    exact S.bound_case_two hαβ.1 hαβ.2 hc hcx hτ

/-- For `τ₀ > 0`, `N₀ = ⌈T/τ₀⌉ + 1` gives `τ_N ≤ τ₀` for every `N ≥ N₀`. -/
lemma stepSize_le_of_ge {T τ₀ : ℝ} (hτ₀ : 0 < τ₀) {N : ℕ}
    (hN : ⌈T / τ₀⌉₊ + 1 ≤ N) : stepSize T N ≤ τ₀ := by
  have h1 : T / τ₀ ≤ ⌈T / τ₀⌉₊ := Nat.le_ceil _
  have h2 : (⌈T / τ₀⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg ⌈T / τ₀⌉₊ : (0 : ℝ) ≤ _)]
  unfold stepSize
  rw [div_le_iff₀ hN0]
  have := (div_le_iff₀ hτ₀).1 (show T / τ₀ ≤ N by linarith)
  linarith

end Stab

end MVFBSDE
