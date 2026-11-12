/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.Examples.Solutions
import MVFBSDE.Acceptance.Section2Stability

/-!
# Uniqueness and well-posedness of Section 2

Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) with adapted coefficients, from
Proposition 2.1 with adapted coefficients; the sentence after (2.3) on `λ = 1`; and Theorem 2.5
of arXiv v3 (Theorem 2.8 of the journal version) with adapted coefficients, from Lemma 2.3 at
`λ = 0`, Corollary 2.2 and the continuation step of Proposition 2.4 applied finitely many times
with one step length `c₀`.

The witnesses of the sentence on `λ = 1` and of Proposition 2.4 are on the coin space of
`MVFBSDE.Acceptance.Section2`, where (2.3) is uniquely solvable at every `λ ∈ [0, 1]` for all
large `N` (`uniquelySolvable_of_assumptionH1`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d N : ℕ}

/-- Two grid martingales that agree almost surely at the last index agree almost surely at every
index. -/
lemma ae_eq_of_isGridMartingale_last {𝓕 : Filtration ℝ m0} {T : ℝ}
    {M M' : Fin (N + 1) → Ω → Vec m} (hM : IsGridMartingale P 𝓕 T N M)
    (hM' : IsGridMartingale P 𝓕 T N M') (h : M (Fin.last N) =ᵐ[P] M' (Fin.last N)) :
    ∀ i, M i =ᵐ[P] M' i := by
  intro i
  induction i using Fin.reverseInduction with
  | last => exact h
  | cast i ih =>
    exact (hM.condExp_succ i).symm.trans ((condExp_congr_ae ih).trans (hM'.condExp_succ i))

/-- Under the stability of (2.3) at `λ` for a change of the sources, two solutions in `𝒮_N`
with the same sources agree. -/
lemma aeEq_of_sourceStable {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 < T) (hN : 1 ≤ N)
    {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ lam C : ℝ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d}
    (hst : SourceStable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W C) {s : Sources Ω n m d N}
    (hs : s.Admissible P 𝓕 T N) {u v : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u)
    (hsu : SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u) (hv : InSN P 𝓕 T N W v)
    (hsv : SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v) : u.AEEq P v := by
  have hg : sourceGap P T N s s = 0 := by simp [sourceGap, meanSq]
  have h0 : errorSq P T N u v = 0 := by
    have h := hst u s hu hs hsu v s hv hs hsv
    rw [hg, mul_zero] at h
    exact le_antisymm h zero_le
  have ht : tripleErrorSq P T N u v = 0 :=
    le_antisymm ((tripleErrorSq_le_errorSq T u v).trans h0.le) zero_le
  obtain ⟨hX, hY, hZ⟩ := ae_eq_of_tripleErrorSq_eq_zero hT hN hu.isAdaptedL2 hv.isAdaptedL2 ht
  have hMN : meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← h0]
    exact le_add_self
  have hMN' : u.M (Fin.last N) =ᵐ[P] v.M (Fin.last N) := by
    filter_upwards [(meanSq_eq_zero_iff ((hu.M _).2.sub (hv.M _).2).1).1 hMN] with ω hω
    exact sub_eq_zero.1 hω
  exact ⟨hX, hY, hZ, ae_eq_of_isGridMartingale_last hu.martingale hv.martingale hMN'⟩

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) with adapted
coefficients. -/
theorem uniqueness_bwd_imp_adapted : PaperSpec.uniqueness_bwd_imp_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 gen G α β₁ β₂ L hmeas hmono hlip hci had
  obtain ⟨N₀, hN₀, C, hC, hst⟩ :=
    sourceStable_of_stab_exp_adapted stab_exp_adapted hn hm hd hT hmeas hmono hlip hci had
  exact ⟨N₀, hN₀, fun N hN hNN W hW lam hlam s hs ξ₀ hξ₀ u v hu hsu hv hsv =>
    aeEq_of_sourceStable hT hN (hst N hN hNN W hW lam hlam ξ₀ hξ₀) hs hu hsu hv hsv⟩

/-- The zero sources are admissible. -/
lemma zero_sources_admissible [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) :
    (0 : Sources Ω n m d N).Admissible P 𝓕 T N := by
  have hL2 : ∀ {E : Type} [NormedAddCommGroup E] {k : ℕ},
      GridAdaptedL2 P 𝓕 T N (fun (_ : Fin k) (_ : Ω) => (0 : E)) :=
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩
  exact ⟨hL2, hL2, hL2, ⟨stronglyMeasurable_const, MemLp.zero'⟩⟩

/-- With `λ = 1` and zero sources, (2.3) is the scheme (2.1). -/
lemma solvesLambda_one_zero_iff {T : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ : ℝ}
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d}
    (u : Tuple Ω n m d N) :
    SolvesLambda P T N G β₁ β₂ 1 ξ₀ gen 0 W u ↔ SolvesScheme P T N ξ₀ gen W u := by
  have hφ : ∀ i ω, (0 : Sources Ω n m d N).φ i ω = 0 := fun _ _ => rfl
  have hψ : ∀ i ω, (0 : Sources Ω n m d N).ψ i ω = 0 := fun _ _ => rfl
  have hγ : ∀ i ω, (0 : Sources Ω n m d N).γ i ω = 0 := fun _ _ => rfl
  have hη : ∀ ω, (0 : Sources Ω n m d N).η ω = 0 := fun _ => rfl
  constructor
  · rintro ⟨hf, hb, hi, ht⟩
    refine ⟨fun i => (hf i).mono fun ω h => ?_, fun i => (hb i).mono fun ω h => ?_, hi,
      ht.mono fun ω h => ?_⟩ <;> simpa [hφ, hψ, hγ, hη] using h
  · rintro ⟨hf, hb, hi, ht⟩
    refine ⟨fun i => (hf i).mono fun ω h => ?_, fun i => (hb i).mono fun ω h => ?_, hi,
      ht.mono fun ω h => ?_⟩ <;> simpa [hφ, hψ, hγ, hη] using h

/-- The sentence after (2.3) (arXiv v3, l. 1163–1164): unique solvability of (2.3) at `λ = 1`
for all sources gives unique solvability of (2.1). -/
theorem lambda_one_implies : PaperSpec.lambda_one_implies := by
  intro n m d _ _ _ T _ Ω m0 P _ 𝓕 ξ₀ gen G α β₁ β₂ L _ N _ W _ hwp
  obtain ⟨⟨u, hu, hsu⟩, huniq⟩ := hwp 0 (zero_sources_admissible 𝓕 T N)
  exact ⟨⟨u, hu, (solvesLambda_one_zero_iff u).1 hsu⟩, fun u v hu hv =>
    huniq u v hu.1 ((solvesLambda_one_zero_iff u).2 hu.2) hv.1
      ((solvesLambda_one_zero_iff v).2 hv.2)⟩

/-- For an adapted generator satisfying (H.1), for all large `N` the system (2.3) is uniquely
solvable for all sources at every `λ ∈ [0, 1]`. -/
theorem uniquelySolvable_of_assumptionH1 (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) {T : ℝ}
    (hT : 0 < T) [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted 𝓕 T) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, UniquelySolvable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W := by
  obtain ⟨N₀, hN₀, C, hC, hst⟩ := sourceStable_of_stab_exp_adapted stab_exp_adapted hn hm hd hT
    hH.measurable hH.monotone hH.lipschitz hH.integrable.coeff had
  refine ⟨N₀, hN₀, fun N hN hNN W hW => ?_⟩
  have hK := contConstant_nonneg hT.le G β₁ β₂ L
  set c₀ := contLength C (contConstant T G β₁ β₂ L) with hc₀_def
  have hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1 := contLength_mem_Ioo hC.le hK
  have hstab : ∀ lam ∈ Set.Icc (0 : ℝ) 1, SourceStable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W C :=
    fun lam hlam => hst N hN hNN W hW lam hlam ξ₀ hH.integrable.init
  -- `λ = 0`: Lemma 2.3 and Corollary 2.2
  have hbase : UniquelySolvable P 𝓕 T N G β₁ β₂ 0 ξ₀ gen W := fun s hs =>
    ⟨⟨LinearScheme.sol P 𝓕 T N G β₁ β₂ ξ₀ s W,
      LinearScheme.sol_inSN hT hN hW hs hH.integrable.init,
      LinearScheme.sol_solvesLambda hT.le hH.monotone.constants.beta₁_nonneg
        hH.monotone.constants.beta₂_nonneg gen⟩,
      fun u v hu hsu hv hsv =>
        aeEq_of_sourceStable hT hN (hstab 0 ⟨le_rfl, zero_le_one⟩) hs hu hsu hv hsv⟩
  -- the continuation step, `k` times
  have hk : ∀ k : ℕ, ∀ lam ∈ Set.Icc (0 : ℝ) 1, lam ≤ k * c₀ →
      UniquelySolvable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W := by
    intro k
    induction k with
    | zero =>
      intro lam hlam hle
      have h0 : lam = 0 := le_antisymm (by simpa using hle) hlam.1
      exact h0 ▸ hbase
    | succ k ih =>
      intro lam hlam hle
      by_cases hlk : lam ≤ k * c₀
      · exact ih lam hlam hlk
      · replace hlk := not_le.1 hlk
        have hkc : (0 : ℝ) ≤ k * c₀ := mul_nonneg (Nat.cast_nonneg k) hc₀.1.le
        set lam₀ := max (lam - c₀) 0 with hlam₀
        have h0 : 0 ≤ lam₀ := le_max_right _ _
        have h1 : lam₀ ≤ lam := max_le (by linarith [hc₀.1]) hlam.1
        have h2 : lam₀ ≤ k * c₀ := by
          refine max_le ?_ hkc
          push_cast at hle
          linarith
        have h3 : lam - lam₀ ≤ c₀ := by linarith [le_max_left (lam - c₀) 0]
        have hl₀ : lam₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h1.trans hlam.2⟩
        have hstep := uniquelySolvable_add hT hN had hH.lipschitz hH.integrable.coeff hC.le
          (mul_sq_contLength_le hC.le hK (sub_nonneg.2 h1) h3) (hstab lam₀ hl₀)
          (ih lam₀ hl₀ h2)
        rwa [add_sub_cancel] at hstep
  intro lam hlam
  refine hk ⌈1 / c₀⌉₊ lam hlam ?_
  have h1 : 1 / c₀ ≤ ⌈1 / c₀⌉₊ := Nat.le_ceil _
  have h2 : 1 ≤ ⌈1 / c₀⌉₊ * c₀ := by rwa [div_le_iff₀ hc₀.1] at h1
  linarith [hlam.2]

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) with adapted coefficients. -/
theorem wp_bwd_imp_adapted : PaperSpec.wp_bwd_imp_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had
  obtain ⟨N₀, hN₀, h⟩ := uniquelySolvable_of_assumptionH1 hn hm hd hT hH had
  exact ⟨N₀, hN₀, fun N hN hNN W hW => lambda_one_implies n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀
    gen G α β₁ β₂ L hH N hN W hW (h N hN hNN W hW 1 ⟨zero_le_one, le_rfl⟩)⟩

/-- On the coin space, for all large `N`, (2.3) with the linear generator, `G = I_1`,
`β₁ = β₂ = 1` and initial value `coinInit` is uniquely solvable for all sources at every
`λ ∈ [0, 1]`. -/
lemma coin_uniquelySolvable :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      UniquelySolvable coinMeasure coinFiltration 1 N 1 1 1 lam coinInit
        (linearGenerator CoinSpace 1) (coinWalk 1 N) := by
  obtain ⟨N₀, hN₀, h⟩ := uniquelySolvable_of_assumptionH1 one_pos one_pos one_pos one_pos
    coin_assumptionH1 (linearGenerator_isAdapted coinFiltration 1)
  exact ⟨N₀, hN₀, fun N hNN => h N (hN₀.trans hNN) hNN _
    (isDrivingMartingale_coinWalk one_pos (hN₀.trans hNN))⟩

/-- The hypotheses of the sentence after (2.3), `lambda_one_implies`, hold together on the coin
space with `T = 1`: the linear generator satisfies (H.1) with the initial value `coinInit`,
`G = I_1`, `α = β₁ = β₂ = L = 1`, and for every large `N` the coin walk is a driving martingale
and (2.3) at `λ = 1` is uniquely solvable for all admissible sources. -/
theorem lambda_one_implies_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ s : Sources CoinSpace 1 1 1 N, s.Admissible coinMeasure coinFiltration 1 N →
          (∃ u : Tuple CoinSpace 1 1 1 N,
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) u ∧
            SolvesLambda coinMeasure 1 N 1 1 1 1 coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) u) ∧
          ∀ u v : Tuple CoinSpace 1 1 1 N,
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) u →
            SolvesLambda coinMeasure 1 N 1 1 1 1 coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) u →
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) v →
            SolvesLambda coinMeasure 1 N 1 1 1 1 coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) v → u.AEEq coinMeasure v := by
  obtain ⟨N₀, hN₀, h⟩ := coin_uniquelySolvable
  exact ⟨inferInstance, coin_assumptionH1, N₀, fun N hNN => ⟨hN₀.trans hNN,
    isDrivingMartingale_coinWalk one_pos (hN₀.trans hNN), h N hNN 1 ⟨zero_le_one, le_rfl⟩⟩⟩

/-- The hypotheses of Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version),
`moc_bwd_imp` and `moc_bwd_imp_dependence`, hold together on the coin space with `T = 1`: the
linear generator satisfies (H.1) with the initial value `coinInit`, `G = I_1`,
`α = β₁ = β₂ = L = 1`, and for every large `N` the coin walk is a driving martingale and (2.3)
is uniquely solvable for all admissible sources at every `λ₀ ∈ [0, 1)`. -/
theorem moc_bwd_imp_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
        ∀ s : Sources CoinSpace 1 1 1 N, s.Admissible coinMeasure coinFiltration 1 N →
          (∃ u : Tuple CoinSpace 1 1 1 N,
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) u ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam₀ coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) u) ∧
          ∀ u v : Tuple CoinSpace 1 1 1 N,
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) u →
            SolvesLambda coinMeasure 1 N 1 1 1 lam₀ coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) u →
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) v →
            SolvesLambda coinMeasure 1 N 1 1 1 lam₀ coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) v → u.AEEq coinMeasure v := by
  obtain ⟨N₀, hN₀, h⟩ := coin_uniquelySolvable
  exact ⟨inferInstance, coin_assumptionH1, N₀, fun N hNN => ⟨hN₀.trans hNN,
    isDrivingMartingale_coinWalk one_pos (hN₀.trans hNN),
    fun lam₀ hlam₀ => h N hNN lam₀ ⟨hlam₀.1, hlam₀.2.le⟩⟩⟩

/-- The hypotheses of Proposition 2.4 with adapted coefficients, `moc_bwd_imp_adapted` and
`moc_bwd_imp_dependence_adapted`, hold together at the instance of `moc_bwd_imp_hypotheses`,
the linear generator being adapted. -/
theorem moc_bwd_imp_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
        ∀ s : Sources CoinSpace 1 1 1 N, s.Admissible coinMeasure coinFiltration 1 N →
          (∃ u : Tuple CoinSpace 1 1 1 N,
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) u ∧
            SolvesLambda coinMeasure 1 N 1 1 1 lam₀ coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) u) ∧
          ∀ u v : Tuple CoinSpace 1 1 1 N,
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) u →
            SolvesLambda coinMeasure 1 N 1 1 1 lam₀ coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) u →
            InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) v →
            SolvesLambda coinMeasure 1 N 1 1 1 lam₀ coinInit (linearGenerator CoinSpace 1) s
              (coinWalk 1 N) v → u.AEEq coinMeasure v := by
  obtain ⟨hP, hH, h⟩ := moc_bwd_imp_hypotheses
  exact ⟨hP, hH, linearGenerator_isAdapted coinFiltration 1, h⟩

end MVFBSDE.Acceptance
