/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Inherited
import MVFBSDEContinuous.Acceptance.PrintedRefutationsInherited

/-!
# Where the threshold of Proposition 2.1 exists

`PaperSpec.StabilityFrom` is the estimate of Proposition 2.1 of arXiv v3 (Proposition 2.4 of the
journal version) from a threshold `N₀` with a constant `C`, taken against a second generator that
is only measurable and satisfies (H.1)(3). The clauses `PaperSpec.moc_bwd_imp_inherited` and
`PaperSpec.moc_bwd_imp_dependence_inherited` assume it.

* `CheapUnitIncrements P T N W K`: for every step there are random `β`, `κ` with
  `τ_N β + κ · ΔW_i = 1` almost surely and `τ_N (𝔼β² + 𝔼|κ|²) ≤ K / √τ_N`; `HasCheapDrivers`
  asks for such driving martingales on arbitrarily fine grids, with one `K`.
* `not_stabilityFrom_of_hasCheapDrivers`: on such a space, for every generator with (H.1)(2)
  and the part of (H.1)(3) on the coefficients, in all dimensions, `StabilityFrom` holds from no
  threshold with no constant. The comparison is at `λ = 1` between the zero tuple and a
  deterministic tuple `bumpTuple` whose forward component rises like `(1 + q)^i` and falls back,
  driven by the second generator `pumpGen`, whose coefficients read `β` and `κ`.
* `cheapUnitIncrements_of_le_norm_sq`: increments with `|ΔW_i|² ≥ c τ_N` are cheap; so are the
  sign walks of the Wiener space (`BrownianSetting.not_stabilityFrom`).
* `moc_bwd_imp_inherited_of_adapted_or_cheap`, `moc_bwd_imp_dependence_inherited_of_cheap`: the
  two clauses on the instances that are adapted, or whose space has cheap drivers.
* `stabilityFrom_of_no_driver`: where no grid from `N₀` on carries a driving martingale, the
  estimate holds with every constant; `exists_stabilityFrom` is such an instance with (H.1), on
  the one-point space, so `StabilityFrom` is not false for every instance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type} {m0 : MeasurableSpace Ω} {n m d : ℕ}

/-- Cheap unit increments on `π_N`: for every `i < N` there are random variables `β` and `κ`
with `τ_N β + ⟪κ, ΔW_i⟫ = 1` almost surely and `𝔼β² + 𝔼|κ|² ≤ K / (τ_N √τ_N)`. -/
def CheapUnitIncrements (P : Measure Ω) (T : ℝ) (N : ℕ) (W : Fin (N + 1) → Ω → Vec d) (K : ℝ) :
    Prop :=
  ∀ i : Fin N, ∃ (β : Ω → ℝ) (κ : Ω → Vec d), Measurable β ∧ Measurable κ ∧
    (∀ᵐ ω ∂P, stepSize T N * β ω + ⟪κ ω, increment W i ω⟫_ℝ = 1) ∧
    meanSq P β + meanSq P κ ≤ ENNReal.ofReal (K / (stepSize T N * √(stepSize T N)))

/-- Driving martingales with cheap unit increments, with one constant `K`, on grids `π_N` with
`N` arbitrarily large. -/
def HasCheapDrivers (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (d : ℕ) (K : ℝ) : Prop :=
  ∀ N₁ : ℕ, ∃ N, N₁ ≤ N ∧ ∃ W : Fin (N + 1) → Ω → Vec d,
    IsDrivingMartingale P 𝓕 T N W ∧ CheapUnitIncrements P T N W K

section Helpers

/-- The value at the grid index `⌊t / τ_N⌋` of a family indexed by the steps of `π_N`, and `0`
past the last step. -/
def atGrid {α : Type*} [Zero α] (T : ℝ) (N : ℕ) (F : Fin N → α) (t : ℝ) : α :=
  if h : ⌊t / stepSize T N⌋₊ < N then F ⟨_, h⟩ else 0

lemma atGrid_gridTime {α : Type*} [Zero α] {T : ℝ} {N : ℕ} (hτ : 0 < stepSize T N)
    (F : Fin N → α) (i : Fin N) : atGrid T N F (gridTime T N i) = F i := by
  have h : ⌊gridTime T N i / stepSize T N⌋₊ = i := by
    rw [gridTime, mul_div_assoc, div_self hτ.ne', mul_one, Nat.floor_natCast]
  unfold atGrid
  split_ifs with h'
  · congr 1
    exact Fin.ext h
  · exact absurd (by rw [h]; exact i.2) h'

lemma measurable_atGrid {E : Type*} [Zero E] [MeasurableSpace E] {T : ℝ} {N : ℕ}
    {F : Fin N → Ω → E} (hF : ∀ i, Measurable (F i)) (t : ℝ) :
    Measurable fun ω => atGrid T N (fun i => F i ω) t := by
  by_cases h : ⌊t / stepSize T N⌋₊ < N
  · simp only [atGrid, dif_pos h]; exact hF _
  · simp only [atGrid, dif_neg h]; exact measurable_const

lemma law_const_dirac {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : E) : law P (fun _ : Ω => c) = Measure.dirac c := by
  simp [law, Measure.map_const]

lemma mulVec_outer {k l : ℕ} (u : Vec k) (w v : Vec l) :
    Mat.mulVec (Mat.outer u w) v = ⟪w, v⟫_ℝ • u := by
  ext a
  simp only [Mat.mulVec_apply, Mat.outer_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma meanSq_sub_le_of_right {E : Type*} [NormedAddCommGroup E] {P : Measure Ω} {U V : Ω → E}
    (hV : AEStronglyMeasurable V P) :
    meanSq P (fun ω => U ω - V ω) ≤ 2 * meanSq P U + 2 * meanSq P V := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_right' _ ((hV.enorm.pow_const 2).const_mul 2)]
  exact lintegral_mono fun ω => by simpa [sub_eq_add_neg] using enorm_add_sq_le (U ω) (-V ω)

/-- For a coefficient Lipschitz in the state and the law for almost every `ω`, the deviation
`φ(θ, δ_θ) - φ(0, δ₀)` at a fixed state has `𝔼|·|² ≤ 4 L² |θ|²`. -/
lemma meanSq_lip_const_le {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℝ} {φ : Ω → E → Measure E → F}
    (hφ : ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω)) (θ : E) :
    meanSq P (fun ω => φ ω θ (law P fun _ => θ) - φ ω 0 (Measure.dirac 0))
      ≤ ENNReal.ofReal (4 * L ^ 2 * ‖θ‖ ^ 2) := by
  have h := meanSq_sub_le_of_isLipschitzW2 hφ (memLp_const θ) (memLp_const (0 : E)) (P := P)
  rw [law_const_dirac (0 : E)] at h
  refine h.trans_eq ?_
  rw [show (fun _ : Ω => θ - (0 : E)) = fun _ => θ by simp, meanSq_const, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_mul (by positivity)]

end Helpers

section Construction

variable {P : Measure Ω}

/-- The generator with `b(ω, t, θ) = β(ω, t) x`, `σ(ω, t, θ) = x κ(ω, t)^*`, `f = 0`, `g = 0`,
where `β(·, t_i) = β_i` and `κ(·, t_i) = κ_i` on the grid `π_N`. -/
def pumpGen (T : ℝ) (N : ℕ) (β : Fin N → Ω → ℝ) (κ : Fin N → Ω → Vec d) : Generator Ω n m d where
  b ω t θ _ := atGrid T N (fun i => β i ω) t • θ.x
  σ ω t θ _ := Mat.outer θ.x (atGrid T N (fun i => κ i ω) t)
  f _ _ _ _ := 0
  g _ _ _ := 0

lemma pumpGen_isMeasurable {T : ℝ} {N : ℕ} {β : Fin N → Ω → ℝ} {κ : Fin N → Ω → Vec d}
    (hβ : ∀ i, Measurable (β i)) (hκ : ∀ i, Measurable (κ i)) :
    (pumpGen (n := n) (m := m) T N β κ).IsMeasurable (m0 := m0) T where
  b t _ _ _ := ((measurable_atGrid hβ t).comp measurable_fst).smul
    (Triple.continuous_x.measurable.comp measurable_snd)
  σ t _ _ _ := Mat.outerL.continuous₂.measurable.comp
    ((Triple.continuous_x.measurable.comp measurable_snd).prodMk
      ((measurable_atGrid hκ t).comp measurable_fst))
  f _ _ _ _ := measurable_const
  g _ _ := measurable_const

lemma triple_zero_x : (0 : Triple n m d).x = 0 := by
  rw [← Triple.mk_zero, Triple.x_mk]

lemma pumpGen_coeffIntegrability [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0) {T : ℝ} {N : ℕ}
    (β : Fin N → Ω → ℝ) (κ : Fin N → Ω → Vec d) :
    CoeffIntegrability P 𝓕 T (pumpGen (n := n) (m := m) T N β κ) where
  b _ _ := by simpa [pumpGen, triple_zero_x] using memL2At_const (P := P) (0 : Vec n)
  σ _ _ := by simpa [pumpGen, triple_zero_x] using memL2At_const (P := P) (0 : Mat n d)
  f _ _ := memL2At_const _
  g := memL2At_const _

/-- The profile `x_i = r^{min(i, N - i)}`: it rises from `1` to `r^{⌊N/2⌋}` and falls back
to `1`. -/
def bumpProfile (r : ℝ) (N i : ℕ) : ℝ := r ^ min i (N - i)

/-- The deterministic 4-tuple with `X_i = x_i e₀` for the profile `x = bumpProfile r N` and
`Y = 0`, `Z = 0`, `M = 0`. -/
def bumpTuple (hn : 0 < n) (r : ℝ) (N : ℕ) : Tuple Ω n m d N where
  X i _ := bumpProfile r N i • EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1
  Y _ _ := 0
  Z _ _ := 0
  M _ _ := 0

lemma bumpTuple_inSN [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0) (T : ℝ) (hn : 0 < n) (r : ℝ)
    (N : ℕ) (W : Fin (N + 1) → Ω → Vec d) :
    InSN P 𝓕 T N W (bumpTuple (m := m) hn r N) := by
  have h0 := zero_inSN (n := n) (m := m) (d := d) P 𝓕 T N W
  exact ⟨fun _ => memL2At_const _, h0.Y, h0.Z, h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩

/-- The ratio coefficients `c_i = x_{i+1} / x_i - 1` of the profile. -/
def bumpRate (r : ℝ) (N : ℕ) (i : ℕ) : ℝ := bumpProfile r N (i + 1) / bumpProfile r N i - 1

/-- `bumpTuple` solves (2.1) for `pumpGen` with `β_i = c_i β'_i`, `κ_i = c_i κ'_i`, whenever
`τ_N β'_i + ⟪κ'_i, ΔW_i⟫ = 1` almost surely. -/
lemma bumpTuple_solvesScheme {T : ℝ} {N : ℕ} (hτ : 0 < stepSize T N) (hn : 0 < n) {r : ℝ}
    (hr : 0 < r) {W : Fin (N + 1) → Ω → Vec d} {β : Fin N → Ω → ℝ} {κ : Fin N → Ω → Vec d}
    (hβκ : ∀ i : Fin N, ∀ᵐ ω ∂P, stepSize T N * β i ω + ⟪κ i ω, increment W i ω⟫_ℝ = 1) :
    SolvesScheme P T N (fun _ => EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1)
      (pumpGen (m := m) T N (fun i ω => bumpRate r N i * β i ω)
        (fun i ω => bumpRate r N i • κ i ω)) W (bumpTuple hn r N) where
  forward i := (hβκ i).mono fun ω hω => by
    have hx : bumpProfile r N i ≠ 0 := (pow_pos hr _).ne'
    simp only [increment_apply, pumpGen, Tuple.Θ, bumpTuple, Triple.x_mk,
      atGrid_gridTime hτ, mulVec_outer, Fin.val_succ, Fin.val_castSucc, inner_smul_left,
      conj_trivial, smul_smul, ← add_smul]
    rw [← sub_smul]
    congr 1
    simp only [increment_apply] at hω
    have hc : bumpRate r N i * bumpProfile r N i =
        bumpProfile r N (i + 1) - bumpProfile r N i := by
      rw [bumpRate]; field_simp
    linear_combination (-1 : ℝ) * hc - (bumpRate r N i * bumpProfile r N i) * hω
  backward i := ae_of_all _ fun ω => by simp [bumpTuple, pumpGen]
  initial := ae_of_all _ fun ω => by simp [bumpTuple, bumpProfile]
  terminal := ae_of_all _ fun ω => by simp [bumpTuple, pumpGen]

/-- The sources `-b(t_i, 0, δ₀)`, `-σ(t_i, 0, δ₀)`, `-f(t_i, 0, δ₀)`, `-g(0, δ₀)`, for which
the zero tuple solves (2.3) at `λ = 1`. -/
def zeroSources (T : ℝ) (N : ℕ) (gen : Generator Ω n m d) : Sources Ω n m d N where
  φ i ω := -gen.b ω (gridTime T N i) 0 (Measure.dirac 0)
  ψ i ω := -gen.σ ω (gridTime T N i) 0 (Measure.dirac 0)
  γ i ω := -gen.f ω (gridTime T N i) 0 (Measure.dirac 0)
  η ω := -gen.g ω 0 (Measure.dirac 0)

lemma zeroSources_admissible {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    {gen : Generator Ω n m d} (hci : CoeffIntegrability P 𝓕 T gen) :
    (zeroSources T N gen).Admissible P 𝓕 T N where
  φ i := let h := hci.b _ (gridTime_mem_Icc hT hN i.2.le); ⟨h.1.neg, h.2.neg⟩
  ψ i := let h := hci.σ _ (gridTime_mem_Icc hT hN i.2.le); ⟨h.1.neg, h.2.neg⟩
  γ i := let h := hci.f _ (gridTime_mem_Icc hT hN i.2.le); ⟨h.1.neg, h.2.neg⟩
  η := ⟨hci.g.1.neg, hci.g.2.neg⟩

lemma zero_Θ {N : ℕ} (i : Fin N) : (0 : Tuple Ω n m d N).Θ i = fun _ => 0 := by
  funext ω
  exact Triple.mk_zero

lemma zero_solvesLambda_zeroSources [IsProbabilityMeasure P] {T : ℝ} {N : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) :
    SolvesLambda P T N G β₁ β₂ 1 0 gen (zeroSources T N gen) W 0 where
  forward i := ae_of_all _ fun ω => by
    simp [zero_Θ, law_const_dirac, zeroSources]
  backward i := ae_of_all _ fun ω => by
    simp [zero_Θ, law_const_dirac, zeroSources]
  initial := ae_of_all _ fun _ => rfl
  terminal := ae_of_all _ fun ω => by
    have h0 : (0 : Tuple Ω n m d N).X (Fin.last N) = fun _ => 0 := rfl
    simp [h0, law_const_dirac, zeroSources]

end Construction

section RealBounds

lemma sum_pow_min_le {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ρ ^ min i (N - i) ≤ 2 * ∑ j ∈ Finset.range (N / 2 + 1), ρ ^ j := by
  set g : ℕ → ℝ := fun j => if j ≤ N / 2 then ρ ^ j else 0 with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [hg]; split_ifs <;> positivity
  have hsum : ∀ M, ∑ j ∈ Finset.range M, g j ≤ ∑ j ∈ Finset.range (N / 2 + 1), ρ ^ j := by
    intro M
    rw [hg, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => by positivity
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  have hpt : ∀ i ∈ Finset.range N, ρ ^ min i (N - i) ≤ g i + g (N + 1 - 1 - i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    by_cases h : i ≤ N - i
    · have h1 : i ≤ N / 2 := by omega
      rw [min_eq_left h]
      have := hg0 (N + 1 - 1 - i)
      simp only [hg, if_pos h1]
      linarith
    · have h1 : N + 1 - 1 - i ≤ N / 2 := by omega
      rw [min_eq_right (by omega), show N - i = N + 1 - 1 - i by omega]
      have := hg0 i
      simp only [hg, if_pos h1]
      linarith
  have hrefl : ∑ i ∈ Finset.range N, g (N + 1 - 1 - i)
      ≤ ∑ i ∈ Finset.range (N + 1), g (N + 1 - 1 - i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ N))
      fun j _ _ => hg0 _
  rw [Finset.sum_range_reflect g (N + 1)] at hrefl
  calc _ ≤ ∑ i ∈ Finset.range N, (g i + g (N + 1 - 1 - i)) := Finset.sum_le_sum hpt
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := by linarith [hsum N, hsum (N + 1)]

lemma bumpProfile_pos {r : ℝ} (hr : 0 < r) (N i : ℕ) : 0 < bumpProfile r N i := pow_pos hr _

lemma abs_bumpRate_le {r : ℝ} (hr : 1 ≤ r) (N i : ℕ) : |bumpRate r N i| ≤ r - 1 := by
  have hr0 : 0 < r := by linarith
  have h : min (i + 1) (N - (i + 1)) = min i (N - i) + 1 ∨
      min (i + 1) (N - (i + 1)) = min i (N - i) ∨
      min (i + 1) (N - (i + 1)) + 1 = min i (N - i) := by omega
  have hp := bumpProfile_pos hr0 N i
  unfold bumpRate
  rcases h with h | h | h
  · rw [bumpProfile, h, pow_succ, ← bumpProfile, mul_div_cancel_left₀ _ hp.ne']
    rw [abs_of_nonneg (by linarith)]
  · rw [bumpProfile, h, ← bumpProfile, div_self hp.ne', sub_self, abs_zero]; linarith
  · have hx : bumpProfile r N i = bumpProfile r N (i + 1) * r := by
      rw [bumpProfile, bumpProfile, ← h, pow_succ]
    have hq := bumpProfile_pos hr0 N (i + 1)
    rw [hx, div_mul_cancel_left₀ hq.ne', abs_le]
    constructor
    · rw [← sub_nonneg]
      have : r - 1 + (r⁻¹ - 1) = (r - 1) ^ 2 / r := by field_simp; ring
      rw [show r⁻¹ - 1 - -(r - 1) = r - 1 + (r⁻¹ - 1) by ring, this]; positivity
    · have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
      linarith

/-- The real inequality behind `not_stabilityFrom_of_hasCheapDrivers`: with `q = s / (32 K C)`,
`N s² = T` and `s` small against `L, K, C, T`, the data of `bumpTuple` against the zero tuple,
times `C`, stay below its squared error at the peak `⌊N/2⌋`. -/
lemma bump_real {N : ℕ} (hN : 2 ≤ N) {T s L K C : ℝ} (hs : 0 < s)
    (hNs : (N : ℝ) * s ^ 2 = T) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hs1 : 10240 * (L ^ 2 + 1) * K * C ^ 2 * s ≤ 1)
    (hs2 : 128 * K * C ^ 2 * (1 + 4 * L ^ 2) * s ≤ T) :
    C * (1 + 4 * L ^ 2 + (20 * L ^ 2 * s ^ 2 + 2 * (s / (32 * K * C)) ^ 2 * K / s)
        * ∑ i ∈ Finset.range N, bumpProfile (1 + s / (32 * K * C)) N i ^ 2)
      < bumpProfile (1 + s / (32 * K * C)) N (N / 2) ^ 2 := by
  set q := s / (32 * K * C) with hq
  set r := 1 + q with hr
  set k := N / 2 with hk
  have hKC : 0 < 32 * K * C := by positivity
  have hq0 : 0 < q := div_pos hs hKC
  have hqs : q * (32 * K * C) = s := div_mul_cancel₀ _ hKC.ne'
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hM : 1 ≤ 10240 * (L ^ 2 + 1) * K * C ^ 2 := by
    have h1 : 1 ≤ L ^ 2 + 1 := by linarith
    have h2 : 1 ≤ C ^ 2 := by nlinarith
    have h3 : 1 ≤ (L ^ 2 + 1) * K := by nlinarith
    nlinarith
  have hs1' : s ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM hs.le]
  have hq1 : q ≤ s := by
    have : 1 ≤ 32 * K * C := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hq0.le]
  have hpeak : bumpProfile r N k = r ^ k := by
    rw [bumpProfile, min_eq_left (by omega)]
  set R := r ^ k with hR
  set ρ := r ^ 2 with hρ
  have hρ1 : 2 * q ≤ ρ - 1 := by rw [hρ, hr]; nlinarith
  have hρ4 : ρ ≤ 4 := by rw [hρ, hr]; nlinarith
  have hρ0 : 0 ≤ ρ := by positivity
  set S := ∑ j ∈ Finset.range (k + 1), ρ ^ j with hS
  have hgeom : S * (ρ - 1) = ρ ^ (k + 1) - 1 := by rw [hS, geom_sum_mul]
  have hR2 : R ^ 2 = ρ ^ k := by rw [hR, hρ, ← pow_mul, ← pow_mul, mul_comm]
  have hsq : ∑ i ∈ Finset.range N, bumpProfile r N i ^ 2
      = ∑ i ∈ Finset.range N, ρ ^ min i (N - i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bumpProfile, hρ, ← pow_mul, ← pow_mul, mul_comm]
  have hSg2 := sum_pow_min_le hρ0 N
  rw [← hk, ← hS] at hSg2
  rw [hsq, hpeak]
  set Sg := ∑ i ∈ Finset.range N, ρ ^ min i (N - i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  -- `Sg q ≤ ρ R²`
  have hSgq : Sg * q ≤ ρ * R ^ 2 := by
    have : S * (2 * q) ≤ ρ * R ^ 2 := by
      calc S * (2 * q) ≤ S * (ρ - 1) := mul_le_mul_of_nonneg_left hρ1 hS0
        _ = ρ ^ (k + 1) - 1 := hgeom
        _ ≤ ρ * R ^ 2 := by rw [hR2, pow_succ, mul_comm]; linarith
    nlinarith
  set A := 20 * L ^ 2 * s ^ 2 + 2 * q ^ 2 * K / s with hA
  have hA0 : 0 ≤ A := by positivity
  clear_value A Sg S ρ R k r q
  have hAq : A = q * (640 * L ^ 2 * s * K * C + 1 / (16 * C)) := by
    rw [hA]
    have hs' : s = q * (32 * K * C) := hqs.symm
    rw [hs']; field_simp; ring
  have hsmall : 640 * L ^ 2 * s * K * C ^ 2 ≤ 1 / 16 := by nlinarith
  have hpart1 : C * (A * Sg) ≤ R ^ 2 / 2 := by
    have hR0 : 0 ≤ R ^ 2 := sq_nonneg R
    have h1 : C * (A * Sg) = (640 * L ^ 2 * s * K * C ^ 2 + 1 / 16) * (Sg * q) := by
      rw [hAq]; field_simp
    rw [h1]
    calc _ ≤ (640 * L ^ 2 * s * K * C ^ 2 + 1 / 16) * (ρ * R ^ 2) :=
          mul_le_mul_of_nonneg_left hSgq (by positivity)
      _ ≤ (1 / 8) * (4 * R ^ 2) := by
          exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hρ4 hR0) (by positivity)
            (by norm_num)
      _ = R ^ 2 / 2 := by ring
  -- `C (1 + 4 L²) < R² / 2`
  have hk4 : (N : ℝ) ≤ 4 * k := by
    have : N ≤ 4 * k := by omega
    exact_mod_cast this
  have hkq : C * (1 + 4 * L ^ 2) ≤ k * q := by
    have hNq : (N : ℝ) * q * (128 * K * C * s) = T * 4 := by
      rw [show (N : ℝ) * q * (128 * K * C * s) = 4 * ((N : ℝ) * s ^ 2) * (q * (32 * K * C)) / s
        by field_simp; ring, hNs, hqs]
      field_simp
    have h1 : C * (1 + 4 * L ^ 2) * (128 * K * C * s) ≤ T := by
      calc _ = 128 * K * C ^ 2 * (1 + 4 * L ^ 2) * s := by ring
        _ ≤ T := hs2
    have h3 := mul_le_mul_of_nonneg_right hk4 (by positivity : (0 : ℝ) ≤ q * (128 * K * C * s))
    have h2 : C * (1 + 4 * L ^ 2) * (128 * K * C * s) ≤ k * q * (128 * K * C * s) := by
      have e1 : (N : ℝ) * (q * (128 * K * C * s)) = T * 4 := by rw [← hNq]; ring
      have e2 : 4 * (k : ℝ) * (q * (128 * K * C * s)) = 4 * (k * q * (128 * K * C * s)) := by
        ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hBern : 1 + k * q ≤ R := by
    rw [hR, hr]; exact one_add_mul_le_pow (by linarith) k
  have hkq0 : 0 ≤ (k : ℝ) * q := by positivity
  have hsq2 : (1 + k * q) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hBern 2
  have hpart2 : C * (1 + 4 * L ^ 2) < R ^ 2 / 2 := by
    have e : (1 + k * q) ^ 2 = 1 + 2 * (k * q) + (k * q) ^ 2 := by ring
    linarith [sq_nonneg ((k : ℝ) * q)]
  have e : C * (1 + 4 * L ^ 2 + A * Sg) = C * (1 + 4 * L ^ 2) + C * (A * Sg) := by ring
  rw [e]
  linarith

end RealBounds

section Main

variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma two_ofReal_add_le {a e k : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hk : 0 ≤ k) {M : ℝ≥0∞}
    (hM : M ≤ ENNReal.ofReal k) :
    2 * ENNReal.ofReal a + 2 * (ENNReal.ofReal e * M) ≤ ENNReal.ofReal (2 * a + 2 * (e * k)) := by
  calc _ ≤ 2 * ENNReal.ofReal a + 2 * (ENNReal.ofReal e * ENNReal.ofReal k) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul he, ENNReal.ofReal_ofNat]

lemma norm_smul_single (hn : 0 < n) (x : ℝ) :
    ‖x • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = |x| := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

lemma norm_sq_mk_single (hn : 0 < n) (x : ℝ) :
    ‖Triple.mk (x • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) (0 : Vec m) (0 : Mat m d)‖ ^ 2
      = x ^ 2 := by
  rw [Triple.norm_sq_mk, norm_smul_single, norm_zero, norm_zero, sq_abs]; ring

set_option maxHeartbeats 800000 in
/-- **Proposition 2.1 as printed fails on every space with cheap drivers.** On a probability space
whose filtration carries, on arbitrarily fine grids, driving martingales with cheap unit
increments (one constant `K`), every generator with (H.1)(2) and the part of (H.1)(3) on the
coefficients, in any dimensions and for any `G, β₁, β₂`, satisfies the estimate of
Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version) from no threshold `N₀` with
no constant `C`. -/
theorem not_stabilityFrom_of_hasCheapDrivers {𝓕 : Filtration ℝ m0} {T : ℝ} (hn : 0 < n)
    (hT : 0 < T) {gen : Generator Ω n m d} {L : ℝ} (hlip : LipschitzH1 P T gen L)
    (hci : CoeffIntegrability P 𝓕 T gen) {K : ℝ} (hK : HasCheapDrivers P 𝓕 T d K)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (N₀ : ℕ) (C : ℝ) :
    ¬ PaperSpec.StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C := by
  intro h
  set C₁ := |C| + 1 with hC₁def
  set K' := |K| + 1 with hK'def
  set K₁ := 2 * K' with hK₁def
  have hC₁ : 1 ≤ C₁ := by simp [C₁]
  have hK' : 1 ≤ K' := by simp [K']
  have hK₁ : 1 ≤ K₁ := by simp only [K₁]; linarith
  have hCC : C ≤ C₁ := by simp only [C₁]; linarith [le_abs_self C]
  have hKK : K ≤ K' := by simp only [K']; linarith [le_abs_self K]
  have hL0 := hlip.nonneg
  set a₁ := 1 / (10240 * (L ^ 2 + 1) * K₁ * C₁ ^ 2) with ha₁
  set a₂ := T / (128 * K₁ * C₁ ^ 2 * (1 + 4 * L ^ 2)) with ha₂
  have ha₁0 : 0 < a₁ := by positivity
  have ha₂0 : 0 < a₂ := by positivity
  set σ₀ := min a₁ a₂ with hσ₀
  have hσ₀0 : 0 < σ₀ := lt_min ha₁0 ha₂0
  obtain ⟨N, hN₁, W, hW, hcheap⟩ := hK (N₀ + ⌈T / σ₀ ^ 2⌉₊ + 2)
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNN : N₀ ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set τ := stepSize T N with hτdef
  have hτ : 0 < τ := div_pos hT hNpos
  set s := √τ with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hτ
  have hss : s ^ 2 = τ := Real.sq_sqrt hτ.le
  have hNs : (N : ℝ) * s ^ 2 = T := by
    rw [hss, hτdef, stepSize]; field_simp
  have hτσ : τ ≤ σ₀ ^ 2 := by
    have hc : T / σ₀ ^ 2 ≤ N := by
      have := Nat.le_ceil (T / σ₀ ^ 2)
      have h' : ((⌈T / σ₀ ^ 2⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈T / σ₀ ^ 2⌉₊ ≤ N)
      linarith
    rw [hτdef, stepSize, div_le_iff₀ hNpos]
    rw [div_le_iff₀ (by positivity)] at hc
    linarith
  have hsσ : s ≤ σ₀ := by
    rw [hsdef, ← Real.sqrt_sq hσ₀0.le]; exact Real.sqrt_le_sqrt hτσ
  have hs1 : 10240 * (L ^ 2 + 1) * K₁ * C₁ ^ 2 * s ≤ 1 := by
    have : s ≤ a₁ := hsσ.trans (min_le_left _ _)
    rw [ha₁, le_div_iff₀ (by positivity)] at this
    linarith
  have hs2 : 128 * K₁ * C₁ ^ 2 * (1 + 4 * L ^ 2) * s ≤ T := by
    have : s ≤ a₂ := hsσ.trans (min_le_right _ _)
    rw [ha₂, le_div_iff₀ (by positivity)] at this
    linarith
  set q := s / (32 * K₁ * C₁) with hqdef
  set r := 1 + q with hrdef
  have hq0 : 0 < q := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  choose β κ hβ hκ hβκ hcost using hcheap
  set Kc := K' / (τ * s) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hcost' : ∀ i, meanSq P (β i) + meanSq P (κ i) ≤ ENNReal.ofReal Kc := fun i =>
    (hcost i).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hKK (by positivity)))
  have hcβ : ∀ i, meanSq P (β i) ≤ ENNReal.ofReal Kc := fun i => le_self_add.trans (hcost' i)
  have hcκ : ∀ i, meanSq P (κ i) ≤ ENNReal.ofReal Kc := fun i => le_add_self.trans (hcost' i)
  set e₀ : Vec n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) with he₀
  set x : ℕ → ℝ := bumpProfile r N with hx
  set c : ℕ → ℝ := bumpRate r N with hc
  have hc2 : ∀ i, c i ^ 2 ≤ q ^ 2 := fun i => by
    have := abs_bumpRate_le hr1 N i
    rw [show r - 1 = q by simp [r]] at this
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  have key := h N hN1 hNN W hW 1 ⟨zero_le_one, le_rfl⟩ 0 (zeroSources T N gen) 0
    (zero_inSN _ _ _ _ _) (zeroSources_admissible hT.le hN1 hci) (memL2At_const _)
    (zero_solvesLambda_zeroSources G β₁ β₂ gen W) (bumpTuple (m := m) hn r N)
    (pumpGen T N (fun i ω => c i * β i ω) (fun i ω => c i • κ i ω)) 0 (fun _ => e₀)
    (bumpTuple_inSN _ _ hn r N W)
    (pumpGen_isMeasurable (fun i => (hβ i).const_mul _) (fun i => (hκ i).const_smul (c i)))
    (pumpGen_coeffIntegrability _ _ _) (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (solvesLambda_one_of_solvesScheme G β₁ β₂ (bumpTuple_solvesScheme hτ hn hr0 hβκ))
  have hxN : x N = 1 := by simp [x, bumpProfile]
  have hk : N / 2 < N + 1 := by omega
  have hlow : ENNReal.ofReal (x (N / 2) ^ 2)
      ≤ errorSq P T N 0 (bumpTuple (m := m) (d := d) hn r N) := by
    have hX : meanSq P (fun ω => (0 : Tuple Ω n m d N).X ⟨N / 2, hk⟩ ω
        - (bumpTuple (m := m) (d := d) hn r N).X ⟨N / 2, hk⟩ ω)
        = ENNReal.ofReal (x (N / 2) ^ 2) := by
      show meanSq P (fun _ => (0 : Vec n) - x (N / 2) • e₀) = _
      rw [meanSq_const, enorm_sq_eq_ofReal, zero_sub, norm_neg, norm_smul_single, sq_abs]
    rw [← hX]
    unfold errorSq
    refine le_trans ?_ le_self_add
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (le_iSup _ (⟨N / 2, hk⟩ : Fin (N + 1)))
    exact le_self_add
  have ht : ∀ i : Fin N, gridTime T N i ∈ Set.Icc 0 T := fun i =>
    gridTime_mem_Icc hT.le hN1 i.2.le
  have hLg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hlip.ae.mono fun ω hω => hω.2
  have hLb : ∀ i : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω (gridTime T N i)) := fun i =>
    hlip.ae.mono fun ω hω => (hω.1 _ (ht i)).1
  have hLσ : ∀ i : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω (gridTime T N i)) := fun i =>
    hlip.ae.mono fun ω hω => (hω.1 _ (ht i)).2.1
  have hLf : ∀ i : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω (gridTime T N i)) := fun i =>
    hlip.ae.mono fun ω hω => (hω.1 _ (ht i)).2.2
  set θ : ℕ → Triple n m d := fun i => Triple.mk (x i • e₀) 0 0 with hθ
  have hΘ : ∀ i : Fin N, (bumpTuple (Ω := Ω) (m := m) (d := d) hn r N).Θ i = fun _ => θ i :=
    fun i => rfl
  have hup : errorSq P T N 0 (bumpTuple (m := m) (d := d) hn r N) ≤ ENNReal.ofReal C₁ *
      (ENNReal.ofReal 1 + ENNReal.ofReal (4 * L ^ 2) + ∑ i : Fin N,
        (ENNReal.ofReal (4 * L ^ 2 * x i ^ 2) * ENNReal.ofReal τ
          + ENNReal.ofReal (2 * (4 * L ^ 2 * x i ^ 2) + 2 * (c i ^ 2 * x i ^ 2 * Kc))
            * ENNReal.ofReal τ
          + ENNReal.ofReal (2 * (4 * L ^ 2 * x i ^ 2) + 2 * (c i ^ 2 * x i ^ 2 * Kc))
            * ENNReal.ofReal τ)) := by
    refine key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC) ?_)
    gcongr with i
    · show meanSq P (fun _ => (0 : Vec n) - e₀) ≤ _
      rw [meanSq_const, enorm_sq_eq_ofReal, zero_sub, norm_neg, he₀, PiLp.norm_single, norm_one]
      norm_num
    · calc _ = meanSq P (fun ω => gen.g ω (x N • e₀) (law P fun _ => x N • e₀)
            - gen.g ω 0 (Measure.dirac 0)) := by
            congr 1; funext ω; simp [pumpGen, zeroSources, bumpTuple, x, e₀, sub_eq_add_neg]
        _ ≤ _ := meanSq_lip_const_le hLg _
        _ = _ := by rw [norm_smul_single, hxN]; simp
    · calc _ = meanSq P (fun ω => gen.f ω (gridTime T N i) (θ i) (law P fun _ => θ i)
            - gen.f ω (gridTime T N i) 0 (Measure.dirac 0)) := by
            congr 1; funext ω
            rw [hΘ i]
            simp [pumpGen, zeroSources, sub_eq_add_neg]
        _ ≤ _ := meanSq_lip_const_le (hLf i) _
        _ = _ := by rw [hθ, norm_sq_mk_single, mul_assoc]
    · have hV : AEStronglyMeasurable (fun ω => (c i * β i ω) • (x i • e₀)) P :=
        ((measurable_const.mul (hβ i)).smul_const _).aestronglyMeasurable
      calc _ = meanSq P (fun ω => (gen.b ω (gridTime T N i) (θ i) (law P fun _ => θ i)
            - gen.b ω (gridTime T N i) 0 (Measure.dirac 0)) - (c i * β i ω) • (x i • e₀)) := by
            congr 1; funext ω
            rw [hΘ i]
            simp only [pumpGen, zeroSources, θ, one_smul, atGrid_gridTime hτ, Triple.x_mk]
            rw [show (0 : Sources Ω n m d N).φ i ω = 0 from rfl]
            abel
        _ ≤ 2 * meanSq P (fun ω => gen.b ω (gridTime T N i) (θ i) (law P fun _ => θ i)
            - gen.b ω (gridTime T N i) 0 (Measure.dirac 0))
            + 2 * meanSq P (fun ω => (c i * β i ω) • (x i • e₀)) := meanSq_sub_le_of_right hV
        _ ≤ 2 * ENNReal.ofReal (4 * L ^ 2 * x i ^ 2)
            + 2 * (ENNReal.ofReal (c i ^ 2 * x i ^ 2) * meanSq P (β i)) := by
            gcongr
            · refine (meanSq_lip_const_le (hLb i) _).trans_eq ?_
              rw [hθ, norm_sq_mk_single, mul_assoc]
            · refine le_of_eq ?_
              unfold meanSq
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun ω => ?_
              rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
                norm_smul, norm_smul_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
              congr 1
              rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
              ring
        _ ≤ _ := two_ofReal_add_le (by positivity) (by positivity) hKc0 (hcβ i)
    · have hV : AEStronglyMeasurable (fun ω => Mat.outer (x i • e₀) (c i • κ i ω)) P :=
        (Mat.outerL (x i • e₀)).continuous.comp_aestronglyMeasurable
          ((hκ i).const_smul (c i)).aestronglyMeasurable
      calc _ = meanSq P (fun ω => (gen.σ ω (gridTime T N i) (θ i) (law P fun _ => θ i)
            - gen.σ ω (gridTime T N i) 0 (Measure.dirac 0))
            - Mat.outer (x i • e₀) (c i • κ i ω)) := by
            congr 1; funext ω
            rw [hΘ i]
            simp only [pumpGen, zeroSources, θ, one_smul, atGrid_gridTime hτ, Triple.x_mk]
            rw [show (0 : Sources Ω n m d N).ψ i ω = 0 from rfl]
            abel
        _ ≤ 2 * meanSq P (fun ω => gen.σ ω (gridTime T N i) (θ i) (law P fun _ => θ i)
            - gen.σ ω (gridTime T N i) 0 (Measure.dirac 0))
            + 2 * meanSq P (fun ω => Mat.outer (x i • e₀) (c i • κ i ω)) :=
            meanSq_sub_le_of_right hV
        _ ≤ 2 * ENNReal.ofReal (4 * L ^ 2 * x i ^ 2)
            + 2 * (ENNReal.ofReal (c i ^ 2 * x i ^ 2) * meanSq P (κ i)) := by
            gcongr
            · refine (meanSq_lip_const_le (hLσ i) _).trans_eq ?_
              rw [hθ, norm_sq_mk_single, mul_assoc]
            · unfold meanSq
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono fun ω => ?_
              rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := norm_outer_le (x i • e₀) (c i • κ i ω)
              rw [norm_smul_single, norm_smul, Real.norm_eq_abs] at h1
              have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              calc _ ≤ _ := h2
                _ = _ := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
        _ ≤ _ := two_ofReal_add_le (by positivity) (by positivity) hKc0 (hcκ i)
  have hterm : ∀ i : Fin N,
      ENNReal.ofReal (4 * L ^ 2 * x i ^ 2) * ENNReal.ofReal τ
        + ENNReal.ofReal (2 * (4 * L ^ 2 * x i ^ 2) + 2 * (c i ^ 2 * x i ^ 2 * Kc))
          * ENNReal.ofReal τ
        + ENNReal.ofReal (2 * (4 * L ^ 2 * x i ^ 2) + 2 * (c i ^ 2 * x i ^ 2 * Kc))
          * ENNReal.ofReal τ
      ≤ ENNReal.ofReal ((20 * L ^ 2 * s ^ 2 + 2 * q ^ 2 * K₁ / s) * x i ^ 2) := by
    intro i
    have h0 : 0 ≤ 4 * L ^ 2 * x i ^ 2 := by positivity
    have h1 : 0 ≤ 2 * (4 * L ^ 2 * x i ^ 2) + 2 * (c i ^ 2 * x i ^ 2 * Kc) := by positivity
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hKτ : Kc * τ = K' / s := by rw [hKc]; field_simp
    have hc2i := hc2 i
    calc _ = 20 * L ^ 2 * x i ^ 2 * τ + 4 * c i ^ 2 * x i ^ 2 * (Kc * τ) := by ring
      _ = 20 * L ^ 2 * s ^ 2 * x i ^ 2 + 4 * c i ^ 2 * x i ^ 2 * K' / s := by
          rw [hKτ, ← hss]; ring
      _ ≤ 20 * L ^ 2 * s ^ 2 * x i ^ 2 + 4 * q ^ 2 * x i ^ 2 * K' / s := by gcongr
      _ = _ := by rw [hK₁def]; ring
  have hsum := (Finset.sum_le_sum fun (i : Fin N) _ => hterm i).trans_eq
    ((Fin.sum_univ_eq_sum_range
      (fun i => ENNReal.ofReal ((20 * L ^ 2 * s ^ 2 + 2 * q ^ 2 * K₁ / s) * x i ^ 2)) N).trans
      (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm)
  have heq : ENNReal.ofReal 1 + ENNReal.ofReal (4 * L ^ 2)
      + ENNReal.ofReal (∑ i ∈ Finset.range N, (20 * L ^ 2 * s ^ 2 + 2 * q ^ 2 * K₁ / s) * x i ^ 2)
      = ENNReal.ofReal (1 + 4 * L ^ 2 + (20 * L ^ 2 * s ^ 2 + 2 * q ^ 2 * K₁ / s)
          * ∑ i ∈ Finset.range N, x i ^ 2) := by
    rw [← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => by positivity),
      Finset.mul_sum]
  have hfin := hlow.trans (hup.trans (mul_le_mul' le_rfl ((add_le_add le_rfl hsum).trans_eq heq)))
  rw [← ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith)
      (by positivity))] at hfin
  exact absurd hfin (not_le.2 (bump_real hN2 hs hNs hK₁ hC₁ hs1 hs2))

end Main

section Corollaries

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Increments with `|ΔW_i|² ≥ c τ_N` almost surely are cheap, with `K = √T / c`: take `β = 0`
and `κ = ΔW_i / |ΔW_i|²`. -/
lemma cheapUnitIncrements_of_le_norm_sq {𝓕 : Filtration ℝ m0} {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) {c : ℝ}
    (hc : 0 < c) (h : ∀ i : Fin N, ∀ᵐ ω ∂P, c * stepSize T N ≤ ‖increment W i ω‖ ^ 2) :
    CheapUnitIncrements P T N W (√T / c) := by
  have hτ : 0 < stepSize T N := div_pos hT (by exact_mod_cast hN)
  have hτT : stepSize T N ≤ T := div_le_self hT.le (by exact_mod_cast hN)
  intro i
  have hmW : ∀ j, Measurable (W j) := fun j =>
    ((hW.adaptedL2 j).1.mono (𝓕.le _)).measurable
  have hmΔ : Measurable (increment W i) := (hmW _).sub (hmW _)
  refine ⟨fun _ => 0, fun ω => (‖increment W i ω‖ ^ 2)⁻¹ • increment W i ω, measurable_const,
    (hmΔ.norm.pow_const 2).inv.smul hmΔ, ?_, ?_⟩
  · filter_upwards [h i] with ω hω
    have hpos : 0 < ‖increment W i ω‖ ^ 2 := lt_of_lt_of_le (by positivity) hω
    rw [mul_zero, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial,
      inv_mul_cancel₀ hpos.ne']
  · have hb : meanSq P (fun _ : Ω => (0 : ℝ)) = 0 := by simp [meanSq]
    rw [hb, zero_add]
    have hκ : ∀ᵐ ω ∂P, ‖(‖increment W i ω‖ ^ 2)⁻¹ • increment W i ω‖ₑ ^ 2
        ≤ ENNReal.ofReal (1 / (c * stepSize T N)) := by
      filter_upwards [h i] with ω hω
      have hpos : 0 < ‖increment W i ω‖ ^ 2 := lt_of_lt_of_le (by positivity) hω
      rw [enorm_sq_eq_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, mul_pow]
      have : ((‖increment W i ω‖ ^ 2)⁻¹) ^ 2 * ‖increment W i ω‖ ^ 2
          = (‖increment W i ω‖ ^ 2)⁻¹ := by field_simp
      rw [this]
      exact (inv_eq_one_div _).trans_le (one_div_le_one_div_of_le (by positivity) hω)
    refine (lintegral_mono_ae hκ).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs : 0 < √(stepSize T N) := Real.sqrt_pos.2 hτ
    have hsT : √(stepSize T N) ≤ √T := Real.sqrt_le_sqrt hτT
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hsT (by positivity : (0 : ℝ) ≤ c * stepSize T N)]

omit [IsProbabilityMeasure P] in
/-- Where no grid `π_N` with `N ≥ N₀` carries a driving martingale, the estimate of
Proposition 2.1 holds from `N₀` with every constant. -/
lemma stabilityFrom_of_no_driver {𝓕 : Filtration ℝ m0} {T : ℝ} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ : ℝ} {N₀ : ℕ}
    (h : ∀ N, 1 ≤ N → N₀ ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, ¬ IsDrivingMartingale P 𝓕 T N W)
    (C : ℝ) : PaperSpec.StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C :=
  fun N hN hNN W hW => absurd hW (h N hN hNN W)

/-- A one-point space carries no driving martingale on any grid. -/
lemma not_isDrivingMartingale_unit (𝓕 : Filtration ℝ (inferInstance : MeasurableSpace Unit))
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (hd : 0 < d) (W : Fin (N + 1) → Unit → Vec d) :
    ¬ IsDrivingMartingale (Measure.dirac ()) 𝓕 T N W := by
  intro hW
  set i : Fin N := ⟨0, hN⟩
  have hconst : ∀ {E : Type} [NormedAddCommGroup E] (f : Unit → E) (m : MeasurableSpace Unit),
      StronglyMeasurable[m] f := by
    intro E _ f m
    rw [show f = fun _ => f () from funext fun u => by cases u; rfl]
    exact stronglyMeasurable_const
  have hae : ∀ {p : Unit → Prop}, (∀ᵐ u ∂(Measure.dirac ()), p u) → p () := fun h =>
    (ae_dirac_iff (MeasurableSpace.measurableSet_top)).1 h
  have h1 := hW.martingale.condExp_succ i
  rw [condExp_of_stronglyMeasurable (𝓕.le _) (hconst _ _) (hW.martingale.integrable _)] at h1
  have h0 : increment W i = fun _ => 0 := by
    funext u; cases u; rw [increment_apply, hae h1, sub_self]
  have h2 := hW.condCov i
  have hz : (fun u => Mat.outer (increment W i u) (increment W i u)) = fun _ => (0 : Mat d d) := by
    rw [h0]; funext u; exact Mat.outer_zero_left _
  rw [hz, condExp_const (𝓕.le _)] at h2
  have h3 := congrArg (fun z : Mat d d => z (⟨0, hd⟩, ⟨0, hd⟩)) (hae h2)
  have hτ : 0 < stepSize T N := div_pos hT (by exact_mod_cast hN)
  simp [Mat.identity] at h3
  exact hτ.ne' h3.symm

/-- The hypothesis `StabilityFrom` is not void: on the one-point space, which carries no driving
martingale, the linear generator satisfies (H.1) and the estimate of Proposition 2.1 holds from
every threshold with every constant. -/
theorem exists_stabilityFrom (T : ℝ) (hT : 0 < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (ξ₀ : Ω → Vec 1),
      AssumptionH1 P 𝓕 T ξ₀ (linearGenerator Ω 1) 1 1 1 1 1 ∧
      ∀ (N₀ : ℕ) (C : ℝ),
        PaperSpec.StabilityFrom P 𝓕 T (linearGenerator Ω 1) 1 1 1 N₀ C := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, ⊥, 0,
    linearGenerator_assumptionH1 _ _ T (memL2At_const _), fun N₀ C => ?_⟩
  exact stabilityFrom_of_no_driver (fun N hN _ W => not_isDrivingMartingale_unit ⊥ hT hN
    one_pos W) C

end Corollaries

namespace BrownianSetting

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The sign walks of the Wiener space are cheap drivers: `|ΔW_i|² = τ_N`. -/
lemma hasCheapDrivers_signWalk : HasCheapDrivers P S.filtration 1 1 (√1 / 1) := by
  intro N₁
  refine ⟨N₁ + 1, Nat.le_succ _, S.signWalk (N₁ + 1),
    S.isDrivingMartingale_signWalk (Nat.succ_pos _), ?_⟩
  refine cheapUnitIncrements_of_le_norm_sq one_pos (Nat.succ_pos _)
    (S.isDrivingMartingale_signWalk (Nat.succ_pos _)) one_pos fun i => ae_of_all _ fun ω => ?_
  rw [S.increment_signWalk, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), S.abs_incSign, mul_one,
    Real.sq_sqrt (stepSize_nonneg zero_le_one _), one_mul]

/-- On the Wiener space, every generator with (H.1)(2) and the part of (H.1)(3) on the
coefficients, in any dimensions `n ≥ 1`, `m`, with `T = 1`, satisfies the estimate of
Proposition 2.1 from no threshold with no constant. -/
theorem not_stabilityFrom (hn : 0 < n) {gen : Generator Ω n m 1} {L : ℝ}
    (hlip : LipschitzH1 P 1 gen L) (hci : CoeffIntegrability P S.filtration 1 gen)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (N₀ : ℕ) (C : ℝ) :
    ¬ PaperSpec.StabilityFrom P S.filtration 1 gen G β₁ β₂ N₀ C :=
  not_stabilityFrom_of_hasCheapDrivers hn one_pos hlip hci S.hasCheapDrivers_signWalk G β₁ β₂
    N₀ C

end BrownianSetting

namespace Acceptance

/-- **Proposition 2.4 with the threshold of Proposition 2.1, on two classes of instances**: the
continuation step of `PaperSpec.moc_bwd_imp_inherited` holds for every instance whose generator
is adapted, or whose space carries cheap drivers on arbitrarily fine grids. In the second case
the hypothesis `StabilityFrom` is unsatisfiable (`not_stabilityFrom_of_hasCheapDrivers`). -/
theorem moc_bwd_imp_inherited_of_adapted_or_cheap :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L →
      (gen.IsAdapted 𝓕 T ∨ ∃ K : ℝ, HasCheapDrivers P 𝓕 T d K) →
    ∀ N₀ : ℕ, 1 ≤ N₀ → ∀ C : ℝ, 0 < C → PaperSpec.StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C →
    ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
    ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
    ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
      (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
        (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧
          SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u) ∧
        ∀ u v : Tuple Ω n m d N,
          InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u →
          InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W v → u.AEEq P v) →
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
    ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u) ∧
      ∀ u v : Tuple Ω n m d N,
        InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
        InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v → u.AEEq P v := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH hcase N₀ hN₀ C hC hst
  rcases hcase with had | ⟨K, hK⟩
  · exact moc_bwd_imp_inherited_adapted n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH
      had N₀ hN₀ C hC hst.adapted
  · exact absurd hst (not_stabilityFrom_of_hasCheapDrivers hn hT hH.lipschitz
      hH.integrable.coeff hK G β₁ β₂ N₀ C)

/-- **The dependence clause of Proposition 2.4 with the threshold of Proposition 2.1, on spaces
with cheap drivers**: `PaperSpec.moc_bwd_imp_dependence_inherited` with the space restricted to
those carrying cheap drivers on arbitrarily fine grids holds with `c₀ = 1/2`, because there its
hypothesis `StabilityFrom` is unsatisfiable. -/
theorem moc_bwd_imp_dependence_inherited_of_cheap :
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ d : ℕ, 0 < d →
    ∀ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L → (∃ K : ℝ, HasCheapDrivers P 𝓕 T d K) →
    ∀ N₀ : ℕ, 1 ≤ N₀ → ∀ C : ℝ, 0 < C → PaperSpec.StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C →
    ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
    ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
    ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
      (∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
        (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧
          SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u) ∧
        ∀ u v : Tuple Ω n m d N,
          InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W u →
          InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam₀ ξ₀ gen s W v → u.AEEq P v) →
    ∀ lam ∈ Set.Icc lam₀ (lam₀ + c₀) ∩ Set.Icc 0 1,
    ∀ s : Sources Ω n m d N, s.Admissible P 𝓕 T N →
      (∃ u : Tuple Ω n m d N, InSN P 𝓕 T N W u ∧ SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u) ∧
      ∀ u v : Tuple Ω n m d N,
        InSN P 𝓕 T N W u → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W u →
        InSN P 𝓕 T N W v → SolvesLambda P T N G β₁ β₂ lam ξ₀ gen s W v → u.AEEq P v := by
  intro n m hn _ T hT G α β₁ β₂ L
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro d _ Ω m0 P _ 𝓕 ξ₀ gen hH ⟨K, hK⟩ N₀ _ C _ hst
  exact absurd hst (not_stabilityFrom_of_hasCheapDrivers hn hT hH.lipschitz hH.integrable.coeff
    hK G β₁ β₂ N₀ C)

end Acceptance

end MVFBSDE
