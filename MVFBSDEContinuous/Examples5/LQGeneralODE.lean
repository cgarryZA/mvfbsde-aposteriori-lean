/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQ
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear two-point problems and the Riccati functions of (5.1)

Deterministic facts behind the explicit solution of (5.1) (arXiv v3, lines 3308–3338).

* `continuousOn_primitive_left'`, `hasDerivAt_primitive_left'` and their `right` versions:
  a function equal on `[a, b]` to a constant plus `∫_a^s g` (or `∫_s^b g`) is continuous there,
  and differentiable inside when `g` is continuous.
* `linear_decouple`: if `x' = -y/c`, `y' = -(c_x x + k)`, `y_T = c_g x_T` on `[t, T]` (in integral
  form) and `η' = η²/c - c_x`, `η_T = c_g`, then `y_t = η_t x_t + ∫_t^T k_u e^{-(1/c)∫_t^u η} du`.
* `linear_mean`: if `p' = -m/c`, `m' = -(c_x p + (h̄/c) m)`, `p_0 = x_0`, `m_T = c_g p_T` and
  `η̄' = η̄²/c - (h̄/c) η̄ - c_x`, `η̄_T = c_g`, then `m_t = x_0 η̄_t e^{-(1/c)∫_0^t η̄}`.
* `lqEta_hasDerivAt_of_den`, `lqEtaBar_hasDerivAt_of_den`: where their denominators `lqEtaDen`,
  `lqEtaBarDen` do not vanish, the functions `η`, `η̄` of (5.2) and of the mean of `Y` solve their
  Riccati equations, with terminal value `c_g`; `lqEta_hasDerivAt`, `lqEtaBar_hasDerivAt`: so on
  `(-∞, T]` for `c_g ≥ 0`.
* `lqEta_noPole_iff`, `lqEtaBar_noPole_iff`: with `r = √(c_x/c_α)` and
  `ρ = √((h̄/(2c_α))² + c_x/c_α)`, `η` has no pole on `[0, T]` exactly when
  `0 < c_α r cosh(rT) + c_g sinh(rT)`, and `η̄` exactly when
  `0 < c_α ρ cosh(ρT) + (c_g - h̄/2) sinh(ρT)`.
* `lqEta_noPole_forall_iff`, `lqEtaBar_noPole_forall_iff`: `η` has no pole on any horizon exactly
  when `c_g ≥ -c_α r`, and `η̄` exactly when `c_g ≥ h̄/2 - c_α ρ`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real

namespace MVFBSDE

/-! ### Primitives -/

lemma continuousOn_primitive_left' {g F : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hF : ∀ s ∈ Icc a b, F s = C + ∫ u in a..s, g u) :
    ContinuousOn F (Icc a b) := by
  have hc : ContinuousOn (fun s => ∫ u in a..s, g u) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := g) (by
        rw [uIcc_of_le hab]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hg)
    rwa [uIcc_of_le hab] at this
  exact (continuousOn_const.add hc).congr hF

lemma continuousOn_primitive_right' {g F : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hF : ∀ s ∈ Icc a b, F s = C + ∫ u in s..b, g u) :
    ContinuousOn F (Icc a b) := by
  refine continuousOn_primitive_left' (C := C + ∫ u in a..b, g u) (g := fun u => -g u) hab hg.neg
    fun s hs => ?_
  have hs' : IntervalIntegrable g volume a s := hg.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)
  rw [hF s hs, intervalIntegral.integral_neg, ← intervalIntegral.integral_add_adjacent_intervals
    hs' (hg.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl))]
  ring

lemma hasDerivAt_primitive_left' {g F : ℝ → ℝ} {a b C : ℝ} (hg : ContinuousOn g (Icc a b))
    (hF : ∀ s ∈ Icc a b, F s = C + ∫ u in a..s, g u) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt F (g s) s := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2.le
  have hint : IntervalIntegrable g volume a s :=
    (hg.mono hsub).intervalIntegrable_of_Icc hs.1.le
  have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
    (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hcont : ContinuousAt g s := hg.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hd := (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_add C
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
  exact hF r hr

lemma hasDerivAt_primitive_right' {g F : ℝ → ℝ} {a b C : ℝ} (hg : ContinuousOn g (Icc a b))
    (hF : ∀ s ∈ Icc a b, F s = C + ∫ u in s..b, g u) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt F (-g s) s := by
  have hab : a ≤ b := hs.1.le.trans hs.2.le
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  refine hasDerivAt_primitive_left' (C := C + ∫ u in a..b, g u) (g := fun u => -g u) hg.neg
    (fun r hr => ?_) hs
  have hr' : IntervalIntegrable g volume a r := hgi.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)
  rw [hF r hr, intervalIntegral.integral_neg, ← intervalIntegral.integral_add_adjacent_intervals
    hr' (hgi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hr.2]; exact Icc_subset_Icc hr.1 le_rfl))]
  ring

/-- The integrating factor `s ↦ e^{K ∫_t^s η}` has derivative `K η_s e^{K ∫_t^s η}` inside
`[t, T]` when `η` is continuous on `[t, T]`. -/
lemma hasDerivAt_exp_primitive {η : ℝ → ℝ} {t T K : ℝ} (hη : ContinuousOn η (Icc t T)) {s : ℝ}
    (hs : s ∈ Ioo t T) :
    HasDerivAt (fun r => exp (K * ∫ v in t..r, η v)) (exp (K * ∫ v in t..s, η v) * (K * η s))
      s := by
  have h := hasDerivAt_primitive_left' (C := 0) (F := fun r => ∫ v in t..r, η v) hη
    (fun r _ => by ring) hs
  exact (h.const_mul K).exp

lemma continuousOn_exp_primitive {η : ℝ → ℝ} {t T K : ℝ} (htT : t ≤ T)
    (hη : ContinuousOn η (Icc t T)) :
    ContinuousOn (fun r => exp (K * ∫ v in t..r, η v)) (Icc t T) := by
  have h := continuousOn_primitive_left' (C := 0) (F := fun r => ∫ v in t..r, η v) htT
    (hη.intervalIntegrable_of_Icc htT) (fun r _ => by ring)
  exact (continuous_exp.comp_continuousOn (h.const_smul K))

/-- A function continuous on `[a, b]` with derivative zero inside takes the same value at the
two ends. -/
lemma eq_of_hasDerivAt_zero {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt G 0 s) : G a = G b := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG hd
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at this
  linarith

/-! ### The decoupling of a linear two-point problem -/

/-- The affine decoupling of a linear two-point problem: if on `[t, T]`
`x_s = x_t - (1/c) ∫_t^s y`, `y_s = c_g x_T + ∫_s^T (c_x x + k)`, with `y` integrable and `k`
continuous, and `η` solves `η' = η²/c - c_x` with `η_T = c_g`, then
`y_t = η_t x_t + ∫_t^T k_u e^{-(1/c)∫_t^u η} du`. -/
theorem linear_decouple {c cx cg t T : ℝ} {η x y k : ℝ → ℝ} (htT : t ≤ T)
    (hη : ∀ s ∈ Ioo t T, HasDerivAt η (η s ^ 2 / c - cx) s) (hηc : ContinuousOn η (Icc t T))
    (hηT : η T = cg) (hk : ContinuousOn k (Icc t T)) (hy : IntervalIntegrable y volume t T)
    (hF : ∀ s ∈ Icc t T, x s = x t - (1 / c) * ∫ u in t..s, y u)
    (hB : ∀ s ∈ Icc t T, y s = cg * x T + ∫ u in s..T, (cx * x u + k u)) :
    y t = η t * x t + ∫ u in t..T, k u * exp (-(1 / c) * ∫ v in t..u, η v) := by
  have hF' : ∀ s ∈ Icc t T, x s = x t + ∫ u in t..s, (-(1 / c) * y u) := fun s hs => by
    rw [hF s hs, intervalIntegral.integral_const_mul]; ring
  have hxc : ContinuousOn x (Icc t T) := continuousOn_primitive_left' htT (hy.const_mul _) hF'
  have hgc : ContinuousOn (fun u => cx * x u + k u) (Icc t T) := (hxc.const_smul cx).add hk
  have hyc : ContinuousOn y (Icc t T) :=
    continuousOn_primitive_right' htT (hgc.intervalIntegrable_of_Icc htT) hB
  have hx' : ∀ s ∈ Ioo t T, HasDerivAt x (-(1 / c) * y s) s := fun s hs =>
    hasDerivAt_primitive_left' (hyc.const_smul (-(1 / c))) hF' hs
  have hy' : ∀ s ∈ Ioo t T, HasDerivAt y (-(cx * x s + k s)) s := fun s hs =>
    hasDerivAt_primitive_right' hgc hB hs
  set φ : ℝ → ℝ := fun r => exp (-(1 / c) * ∫ v in t..r, η v) with hφ
  have hφc : ContinuousOn φ (Icc t T) := continuousOn_exp_primitive htT hηc
  set G : ℝ → ℝ := fun r => φ r * (y r - η r * x r) with hG
  have hGc : ContinuousOn G (Icc t T) := hφc.mul (hyc.sub (hηc.mul hxc))
  have hGd : ∀ s ∈ Ioo t T, HasDerivAt G (-(k s * φ s)) s := fun s hs => by
    have h := (hasDerivAt_exp_primitive (K := -(1 / c)) hηc hs).mul
      ((hy' s hs).sub ((hη s hs).mul (hx' s hs)))
    refine h.congr_deriv ?_
    simp only [φ, Pi.sub_apply, Pi.mul_apply]
    ring
  have hint : IntervalIntegrable (fun s => -(k s * φ s)) volume t T :=
    ((hk.mul hφc).neg).intervalIntegrable_of_Icc htT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htT hGc hGd hint
  have hGT : G T = 0 := by
    change φ T * (y T - η T * x T) = 0
    rw [hB T ⟨htT, le_rfl⟩, intervalIntegral.integral_same, add_zero, hηT, sub_self, mul_zero]
  have hGt : G t = y t - η t * x t := by simp [G, φ]
  rw [intervalIntegral.integral_neg, hGT, hGt] at hftc
  linarith

/-- The mean of a linear two-point problem: if on `[0, T]` `p_s = x_0 - (1/c) ∫_0^s m`,
`m_s = c_g p_T + ∫_s^T (c_x p + (h/c) m)`, with `m` integrable, and `e` solves
`e' = e²/c - (h/c) e - c_x` with `e_T = c_g`, then `m_t = x_0 e_t e^{-(1/c) ∫_0^t e}`. -/
theorem linear_mean {c cx h cg x0 T : ℝ} {e p m : ℝ → ℝ} (hT : 0 ≤ T)
    (he : ∀ s ∈ Ioo 0 T, HasDerivAt e (e s ^ 2 / c - h / c * e s - cx) s)
    (hec : ContinuousOn e (Icc 0 T)) (heT : e T = cg) (hm : IntervalIntegrable m volume 0 T)
    (hF : ∀ s ∈ Icc 0 T, p s = x0 - (1 / c) * ∫ u in (0 : ℝ)..s, m u)
    (hB : ∀ s ∈ Icc 0 T, m s = cg * p T + ∫ u in s..T, (cx * p u + h / c * m u)) :
    ∀ t ∈ Icc 0 T, m t = x0 * e t * exp (-(1 / c) * ∫ u in (0 : ℝ)..t, e u) := by
  have hF' : ∀ s ∈ Icc 0 T, p s = x0 + ∫ u in (0 : ℝ)..s, (-(1 / c) * m u) := fun s hs => by
    rw [hF s hs, intervalIntegral.integral_const_mul]; ring
  have hpc : ContinuousOn p (Icc 0 T) := continuousOn_primitive_left' hT (hm.const_mul _) hF'
  have hmc : ContinuousOn m (Icc 0 T) := continuousOn_primitive_right' hT
    (((hpc.intervalIntegrable_of_Icc hT).const_mul cx).add (hm.const_mul (h / c))) hB
  have hgc : ContinuousOn (fun u => cx * p u + h / c * m u) (Icc 0 T) :=
    (hpc.const_smul cx).add (hmc.const_smul (h / c))
  have hp' : ∀ s ∈ Ioo 0 T, HasDerivAt p (-(1 / c) * m s) s := fun s hs =>
    hasDerivAt_primitive_left' (hmc.const_smul (-(1 / c))) hF' hs
  have hm' : ∀ s ∈ Ioo 0 T, HasDerivAt m (-(cx * p s + h / c * m s)) s := fun s hs =>
    hasDerivAt_primitive_right' hgc hB hs
  -- `m = e p`
  have hmp : ∀ t ∈ Icc 0 T, m t = e t * p t := by
    intro t ht
    have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
    have hsubo : Ioo t T ⊆ Ioo 0 T := Ioo_subset_Ioo ht.1 le_rfl
    have hec' : ContinuousOn (fun u => e u - h) (Icc t T) := (hec.mono hsub).sub continuousOn_const
    set G : ℝ → ℝ := fun r => exp (-(1 / c) * ∫ v in t..r, (e v - h)) * (m r - e r * p r)
    have hGc : ContinuousOn G (Icc t T) := (continuousOn_exp_primitive ht.2 hec').mul
      ((hmc.mono hsub).sub ((hec.mono hsub).mul (hpc.mono hsub)))
    have hGd : ∀ s ∈ Ioo t T, HasDerivAt G 0 s := fun s hs => by
      have h1 := (hasDerivAt_exp_primitive (K := -(1 / c)) hec' hs).mul
        ((hm' s (hsubo hs)).sub ((he s (hsubo hs)).mul (hp' s (hsubo hs))))
      refine h1.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have := eq_of_hasDerivAt_zero ht.2 hGc hGd
    simp only [G, hB T ⟨hT, le_rfl⟩, intervalIntegral.integral_same, add_zero, heT, sub_self,
      mul_zero] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (exp_pos _).ne'
    · linarith
  -- `p_t = x_0 e^{-(1/c) ∫_0^t e}`
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsubo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  set H : ℝ → ℝ := fun r => exp ((1 / c) * ∫ v in (0 : ℝ)..r, e v) * p r
  have hHc : ContinuousOn H (Icc 0 t) :=
    (continuousOn_exp_primitive ht.1 (hec.mono hsub)).mul (hpc.mono hsub)
  have hHd : ∀ s ∈ Ioo 0 t, HasDerivAt H 0 s := fun s hs => by
    have h1 := (hasDerivAt_exp_primitive (K := 1 / c) (hec.mono hsub) hs).mul (hp' s (hsubo hs))
    refine h1.congr_deriv ?_
    rw [hmp s (Ioo_subset_Icc_self (hsubo hs))]
    ring
  have h0 := eq_of_hasDerivAt_zero ht.1 hHc hHd
  have hp0 : p 0 = x0 := by
    rw [hF 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, mul_zero, sub_zero]
  simp only [H, intervalIntegral.integral_same, mul_zero, exp_zero, one_mul, hp0] at h0
  have hpt : p t = x0 * exp (-(1 / c) * ∫ u in (0 : ℝ)..t, e u) := by
    have he1 : exp ((1 / c) * ∫ v in (0 : ℝ)..t, e v)
        * exp (-(1 / c) * ∫ u in (0 : ℝ)..t, e u) = 1 := by
      rw [← exp_add, show (1 / c) * (∫ v in (0 : ℝ)..t, e v)
        + -(1 / c) * (∫ u in (0 : ℝ)..t, e u) = 0 by ring, exp_zero]
    calc p t = (exp ((1 / c) * ∫ v in (0 : ℝ)..t, e v) * p t)
          * exp (-(1 / c) * ∫ u in (0 : ℝ)..t, e u) := by
            rw [mul_comm (exp _) (p t), mul_assoc, he1, mul_one]
      _ = _ := by rw [← h0]
  rw [hmp t ht, hpt]
  ring

/-- A solution of the linear equation `D' = λ D` on `[t, T]` with `D_T = 0` vanishes at `t`. -/
theorem linear_zero {lam D : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T) (hlam : ContinuousOn lam (Icc t T))
    (hD : ContinuousOn D (Icc t T)) (hd : ∀ s ∈ Ioo t T, HasDerivAt D (lam s * D s) s)
    (hT : D T = 0) : D t = 0 := by
  set G : ℝ → ℝ := fun r => exp (-1 * ∫ v in t..r, lam v) * D r
  have hGc : ContinuousOn G (Icc t T) := (continuousOn_exp_primitive htT hlam).mul hD
  have hGd : ∀ s ∈ Ioo t T, HasDerivAt G 0 s := fun s hs => by
    refine ((hasDerivAt_exp_primitive (K := -1) hlam hs).mul (hd s hs)).congr_deriv ?_
    ring
  have := eq_of_hasDerivAt_zero htT hGc hGd
  simp only [G, hT, mul_zero, intervalIntegral.integral_same, exp_zero, one_mul] at this
  exact this

/-- The decoupling of the reduced linear two-point problem of (5.8): if on `[t, T]`
`u_s = u_t + ∫_t^s (-u - y/(2γ))` and `y_s = 2 u_T + ∫_s^T (-y + 2u)`, with `y` integrable, and
`a' = 2a + a²/(2γ) - 2`, `a_T = 2`, then `y_t = a_t u_t`. -/
theorem cs_linear_decouple {γ t T : ℝ} {a u y : ℝ → ℝ} (htT : t ≤ T)
    (ha : ∀ s ∈ Ioo t T, HasDerivAt a (2 * a s + a s ^ 2 / (2 * γ) - 2) s)
    (hac : ContinuousOn a (Icc t T)) (haT : a T = 2) (hy : IntervalIntegrable y volume t T)
    (hu : IntervalIntegrable u volume t T)
    (hF : ∀ s ∈ Icc t T, u s = u t + ∫ v in t..s, (-u v - y v / (2 * γ)))
    (hB : ∀ s ∈ Icc t T, y s = 2 * u T + ∫ v in s..T, (-y v + 2 * u v)) :
    y t = a t * u t := by
  have huc : ContinuousOn u (Icc t T) :=
    continuousOn_primitive_left' htT (hu.neg.sub (hy.div_const _)) hF
  have hyc : ContinuousOn y (Icc t T) :=
    continuousOn_primitive_right' htT (hy.neg.add (hu.const_mul 2)) hB
  have hu' : ∀ s ∈ Ioo t T, HasDerivAt u (-u s - y s / (2 * γ)) s := fun s hs =>
    hasDerivAt_primitive_left' (huc.neg.sub (hyc.div_const _)) hF hs
  have hy' : ∀ s ∈ Ioo t T, HasDerivAt y (-(-y s + 2 * u s)) s := fun s hs =>
    hasDerivAt_primitive_right' (hyc.neg.add (huc.const_smul (2 : ℝ))) hB hs
  have h0 := linear_zero (lam := fun s => 1 + a s / (2 * γ)) (D := fun s => y s - a s * u s) htT
    (continuousOn_const.add (hac.div_const _)) (hyc.sub (hac.mul huc))
    (fun s hs => by
      refine ((hy' s hs).sub ((ha s hs).mul (hu' s hs))).congr_deriv ?_
      ring)
    (by simp only [hB T ⟨htT, le_rfl⟩, intervalIntegral.integral_same, haT]; ring)
  linarith

/-! ### The Riccati functions of (5.1) -/

section Riccati

variable {cα cx h cg T : ℝ}

/-- The denominator of `η` of (5.2):
`c_α √(c_x/c_α) - c_g + (c_α √(c_x/c_α) + c_g) e^{2√(c_x/c_α)(T-t)}`. -/
def lqEtaDen (cα cx cg T t : ℝ) : ℝ :=
  cα * √(cx / cα) - cg + (cα * √(cx / cα) + cg) * exp (2 * √(cx / cα) * (T - t))

lemma lqEta_den_pos (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ≤ T) :
    0 < lqEtaDen cα cx cg T t := by
  have hr : 0 < √(cx / cα) := Real.sqrt_pos.2 (div_pos hcx hcα)
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα hr
  have hE : 1 ≤ exp (2 * √(cx / cα) * (T - t)) :=
    one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 ht))
  unfold lqEtaDen
  nlinarith

/-- Where the denominator of (5.2) does not vanish, `η` solves `η' = η²/c_α - c_x`. -/
theorem lqEta_hasDerivAt_of_den (hcα : 0 < cα) (hcx : 0 < cx) {t : ℝ}
    (hD : lqEtaDen cα cx cg T t ≠ 0) :
    HasDerivAt (lqEta cα cx cg T) (lqEta cα cx cg T t ^ 2 / cα - cx) t := by
  set r := √(cx / cα) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hcx hcα)
  have hr2 : r ^ 2 = cx / cα := Real.sq_sqrt (div_pos hcx hcα).le
  have hr2' : cα * r ^ 2 = cx := by rw [hr2]; field_simp
  set a := cα * r
  have hE : HasDerivAt (fun t => exp (2 * r * (T - t))) (exp (2 * r * (T - t)) * (2 * r * (-1)))
      t := by
    have := ((hasDerivAt_id t).const_sub T).const_mul (2 * r)
    simpa using this.exp
  set E := exp (2 * r * (T - t))
  have hnum : HasDerivAt (fun t => a - cg - (a + cg) * exp (2 * r * (T - t)))
      (-((a + cg) * (E * (2 * r * (-1))))) t := (hE.const_mul (a + cg)).const_sub (a - cg)
  have hden : HasDerivAt (fun t => a - cg + (a + cg) * exp (2 * r * (T - t)))
      ((a + cg) * (E * (2 * r * (-1)))) t := (hE.const_mul (a + cg)).const_add (a - cg)
  have hq := (hnum.div hden hD).const_mul (-a)
  have e : lqEta cα cx cg T = fun y => -a * ((a - cg - (a + cg) * exp (2 * r * (T - y)))
      / (a - cg + (a + cg) * exp (2 * r * (T - y)))) := by
    funext y; simp only [lqEta, ← hr_def, a]; ring
  rw [e]
  refine hq.congr_deriv ?_
  have hD' : a - cg + (a + cg) * E ≠ 0 := hD
  have hEe : rexp (2 * r * (T - t)) = E := rfl
  simp only [hEe]
  simp only [← hr2', a]
  simp only [a] at hD'
  field_simp
  ring

/-- For `c_g ≥ 0`, `η` of (5.2) solves `η' = η²/c_α - c_x` at every `t ≤ T`. -/
theorem lqEta_hasDerivAt (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ≤ T) :
    HasDerivAt (lqEta cα cx cg T) (lqEta cα cx cg T t ^ 2 / cα - cx) t :=
  lqEta_hasDerivAt_of_den hcα hcx (lqEta_den_pos hcα hcx hcg ht).ne'

lemma lqEta_terminal (hcα : 0 < cα) (hcx : 0 < cx) : lqEta cα cx cg T T = cg := by
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  simp only [lqEta, sub_self, mul_zero, exp_zero, mul_one]
  field_simp
  ring

lemma continuousOn_lqEta (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) (a : ℝ) :
    ContinuousOn (lqEta cα cx cg T) (Icc a T) := fun _ ht =>
  (lqEta_hasDerivAt hcα hcx hcg ht.2).continuousAt.continuousWithinAt

/-- The denominator of `η̄`: `(δ⁻ E - δ⁺) - c_g B (E - 1)` with `E = e^{(δ⁺-δ⁻)(T-t)}`, in the
notation of `lqEtaBar`. -/
def lqEtaBarDen (cα cx h cg T t : ℝ) : ℝ :=
  let B := 1 / cα
  let C := cx
  let D := -h / (2 * cα)
  let δp := -D + √(D ^ 2 + B * C)
  let δm := -D - √(D ^ 2 + B * C)
  let E := Real.exp ((δp - δm) * (T - t))
  (δm * E - δp) - cg * B * (E - 1)

/-- For `c_g ≥ 0` the denominator of `η̄` is negative at every `t ≤ T`. -/
lemma lqEtaBar_den_neg (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ} (ht : t ≤ T) :
    lqEtaBarDen cα cx h cg T t < 0 := by
  set D := -h / (2 * cα) with hD
  set ρ := √(D ^ 2 + 1 / cα * cx) with hρ_def
  have hBC : 0 < 1 / cα * cx := by positivity
  have hρD : |D| < ρ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hδp : 0 < -D + ρ := by have := le_abs_self D; linarith
  have hδm : -D - ρ < 0 := by have := neg_le_abs D; linarith
  have hE1 : 1 ≤ exp (((-D + ρ) - (-D - ρ)) * (T - t)) :=
    one_le_exp (mul_nonneg (by linarith) (sub_nonneg.2 ht))
  have : 0 ≤ cg * (1 / cα) * (exp (((-D + ρ) - (-D - ρ)) * (T - t)) - 1) := by
    have : 0 ≤ exp (((-D + ρ) - (-D - ρ)) * (T - t)) - 1 := by linarith
    positivity
  change ((-D - ρ) * exp (((-D + ρ) - (-D - ρ)) * (T - t)) - (-D + ρ))
    - cg * (1 / cα) * (exp (((-D + ρ) - (-D - ρ)) * (T - t)) - 1) < 0
  nlinarith

/-- Where its denominator does not vanish, `η̄` solves `η̄' = η̄²/c_α - (h̄/c_α) η̄ - c_x`. -/
theorem lqEtaBar_hasDerivAt_of_den (hcα : 0 < cα) (hcx : 0 < cx) {t : ℝ}
    (hD0 : lqEtaBarDen cα cx h cg T t ≠ 0) :
    HasDerivAt (lqEtaBar cα cx h cg T)
      (lqEtaBar cα cx h cg T t ^ 2 / cα - h / cα * lqEtaBar cα cx h cg T t - cx) t := by
  set D := -h / (2 * cα) with hD
  set ρ := √(D ^ 2 + 1 / cα * cx) with hρ_def
  have hBC : 0 < 1 / cα * cx := by positivity
  have hρ2 : ρ ^ 2 = D ^ 2 + 1 / cα * cx := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρD : |D| < ρ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  set δp := -D + ρ with hδp_def
  set δm := -D - ρ with hδm_def
  have hδp : 0 < δp := by have := le_abs_self D; linarith
  have hδm : δm < 0 := by have := neg_le_abs D; linarith
  have hC : cx = -(δp * δm) * cα := by
    have : δp * δm = D ^ 2 - ρ ^ 2 := by ring
    rw [this, hρ2]; field_simp; ring
  have hH : h = cα * (δp + δm) := by
    have : δp + δm = -2 * D := by ring
    rw [this, hD]; field_simp
  have hE : HasDerivAt (fun t => exp ((δp - δm) * (T - t)))
      (exp ((δp - δm) * (T - t)) * ((δp - δm) * (-1))) t := by
    have := ((hasDerivAt_id t).const_sub T).const_mul (δp - δm)
    simpa using this.exp
  set E := exp ((δp - δm) * (T - t)) with hE_def
  have hden : (δm * E - δp) - cg * (1 / cα) * (E - 1) ≠ 0 := hD0
  have hnum' : HasDerivAt (fun t => -cx * (exp ((δp - δm) * (T - t)) - 1)
      - cg * (δp * exp ((δp - δm) * (T - t)) - δm))
      (-cx * (E * ((δp - δm) * (-1))) - cg * (δp * (E * ((δp - δm) * (-1))))) t :=
    ((hE.sub_const 1).const_mul (-cx)).sub ((hE.const_mul δp).sub_const δm |>.const_mul cg)
  have hden' : HasDerivAt (fun t => (δm * exp ((δp - δm) * (T - t)) - δp)
      - cg * (1 / cα) * (exp ((δp - δm) * (T - t)) - 1))
      (δm * (E * ((δp - δm) * (-1))) - cg * (1 / cα) * (E * ((δp - δm) * (-1)))) t :=
    ((hE.const_mul δm).sub_const δp).sub ((hE.sub_const 1).const_mul (cg * (1 / cα)))
  have hq := hnum'.div hden' hden
  have e : lqEtaBar cα cx h cg T = fun y => (-cx * (exp ((δp - δm) * (T - y)) - 1)
      - cg * (δp * exp ((δp - δm) * (T - y)) - δm))
      / ((δm * exp ((δp - δm) * (T - y)) - δp)
        - cg * (1 / cα) * (exp ((δp - δm) * (T - y)) - 1)) := rfl
  rw [e]
  refine hq.congr_deriv ?_
  have hEe : exp ((δp - δm) * (T - t)) = E := rfl
  simp only [hEe]
  have hcα' := hcα.ne'
  set Nn := -cx * (E - 1) - cg * (δp * E - δm) with hN
  set Dd := (δm * E - δp) - cg * (1 / cα) * (E - 1) with hDd
  have hden2 : Dd ≠ 0 := hden
  have key : (-cx * (E * ((δp - δm) * -1)) - cg * (δp * (E * ((δp - δm) * -1)))) * Dd
      - Nn * (δm * (E * ((δp - δm) * -1)) - cg * (1 / cα) * (E * ((δp - δm) * -1)))
      = Nn ^ 2 / cα - h / cα * Nn * Dd - cx * Dd ^ 2 := by
    rw [hN, hDd, hC, hH]; field_simp; ring
  rw [key]
  field_simp

/-- For `c_g ≥ 0`, `η̄` solves `η̄' = η̄²/c_α - (h̄/c_α) η̄ - c_x` at every `t ≤ T`. -/
theorem lqEtaBar_hasDerivAt (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) {t : ℝ}
    (ht : t ≤ T) :
    HasDerivAt (lqEtaBar cα cx h cg T)
      (lqEtaBar cα cx h cg T t ^ 2 / cα - h / cα * lqEtaBar cα cx h cg T t - cx) t :=
  lqEtaBar_hasDerivAt_of_den hcα hcx (lqEtaBar_den_neg hcα hcx hcg ht).ne

lemma lqEtaBar_terminal (hcα : 0 < cα) (hcx : 0 < cx) : lqEtaBar cα cx h cg T T = cg := by
  have hρ : 0 < √((-h / (2 * cα)) ^ 2 + 1 / cα * cx) := Real.sqrt_pos.2 (by positivity)
  simp only [lqEtaBar, sub_self, mul_zero, exp_zero, sub_zero, mul_one]
  generalize √((-h / (2 * cα)) ^ 2 + 1 / cα * cx) = q at hρ ⊢
  have hne : -(-h / (2 * cα)) - q - (-(-h / (2 * cα)) + q) ≠ 0 := by
    intro h0; linarith
  field_simp [hρ.ne', hcα.ne']
  have h4 : h - 2 * cα * q - (h + 2 * cα * q) ≠ 0 := by nlinarith [mul_pos hcα hρ]
  rw [div_eq_iff h4]
  ring

lemma continuousOn_lqEtaBar (hcα : 0 < cα) (hcx : 0 < cx) (hcg : 0 ≤ cg) (a : ℝ) :
    ContinuousOn (lqEtaBar cα cx h cg T) (Icc a T) := fun _ ht =>
  (lqEtaBar_hasDerivAt hcα hcx hcg ht.2).continuousAt.continuousWithinAt

lemma continuousOn_lqEta_of_den (hcα : 0 < cα) (hcx : 0 < cx) {a : ℝ}
    (hD : ∀ t ∈ Icc a T, lqEtaDen cα cx cg T t ≠ 0) :
    ContinuousOn (lqEta cα cx cg T) (Icc a T) := fun _ ht =>
  (lqEta_hasDerivAt_of_den hcα hcx (hD _ ht)).continuousAt.continuousWithinAt

lemma continuousOn_lqEtaBar_of_den (hcα : 0 < cα) (hcx : 0 < cx) {a : ℝ}
    (hD : ∀ t ∈ Icc a T, lqEtaBarDen cα cx h cg T t ≠ 0) :
    ContinuousOn (lqEtaBar cα cx h cg T) (Icc a T) := fun _ ht =>
  (lqEtaBar_hasDerivAt_of_den hcα hcx (hD _ ht)).continuousAt.continuousWithinAt

/-! ### The poles of `η` and `η̄` -/

/-- The denominator of `η` in hyperbolic form: with `r = √(c_x/c_α)`, `a = c_α r` and
`τ = T - t`, it is `2 e^{rτ} (a cosh(rτ) + c_g sinh(rτ))`. -/
lemma lqEtaDen_eq (t : ℝ) :
    lqEtaDen cα cx cg T t = 2 * exp (√(cx / cα) * (T - t)) *
      (cα * √(cx / cα) * cosh (√(cx / cα) * (T - t)) + cg * sinh (√(cx / cα) * (T - t))) := by
  set r := √(cx / cα)
  have h1 : exp (2 * r * (T - t)) = exp (r * (T - t)) * exp (r * (T - t)) := by
    rw [← exp_add]; ring_nf
  have h2 : exp (r * (T - t)) * exp (-(r * (T - t))) = 1 := by rw [← exp_add]; simp
  rw [lqEtaDen, cosh_eq, sinh_eq, h1]
  linear_combination (-(cα * r - cg)) * h2

/-- `η` has no pole on `[0, T]` exactly when `0 < c_α r cosh(rT) + c_g sinh(rT)`,
`r = √(c_x/c_α)`; then its denominator is positive there. -/
theorem lqEtaDen_pos_of (hcα : 0 < cα) (hcx : 0 < cx)
    (hc : 0 < cα * √(cx / cα) * cosh (√(cx / cα) * T) + cg * sinh (√(cx / cα) * T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < lqEtaDen cα cx cg T t := by
  have hr : 0 < √(cx / cα) := Real.sqrt_pos.2 (div_pos hcx hcα)
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα hr
  have h0 : 0 < lqEtaDen cα cx cg T 0 := by
    rw [lqEtaDen_eq, sub_zero]; positivity
  unfold lqEtaDen at h0 ⊢
  have hE1 : 1 ≤ exp (2 * √(cx / cα) * (T - t)) :=
    one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 ht.2))
  have hE2 : exp (2 * √(cx / cα) * (T - t)) ≤ exp (2 * √(cx / cα) * (T - 0)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
  rcases le_or_gt 0 (cα * √(cx / cα) + cg) with hs | hs
  · nlinarith
  · nlinarith

theorem lqEta_noPole_iff (hcα : 0 < cα) (hcx : 0 < cx) (hT : 0 ≤ T) :
    (∀ t ∈ Icc 0 T, lqEtaDen cα cx cg T t ≠ 0) ↔
      0 < cα * √(cx / cα) * cosh (√(cx / cα) * T) + cg * sinh (√(cx / cα) * T) := by
  refine ⟨fun hD => ?_, fun hc t ht => (lqEtaDen_pos_of hcα hcx hc ht).ne'⟩
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  have hcont : ContinuousOn (lqEtaDen cα cx cg T) (Icc 0 T) := by
    unfold lqEtaDen; fun_prop
  have hTv : lqEtaDen cα cx cg T T = 2 * (cα * √(cx / cα)) := by
    simp only [lqEtaDen, sub_self, mul_zero, exp_zero]; ring
  have h0 : 0 < lqEtaDen cα cx cg T 0 := by
    by_contra hneg
    push Not at hneg
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hT hcont ⟨hneg, by rw [hTv]; linarith⟩
    exact hD t ht ht0
  rw [lqEtaDen_eq, sub_zero] at h0
  exact pos_of_mul_pos_right h0 (by positivity)

/-- `η` has no pole on `[0, T]` for every horizon `T ≥ 0` exactly when `c_g ≥ -c_α √(c_x/c_α)`
(`= -√(c_α c_x)`). -/
theorem lqEta_noPole_forall_iff (hcα : 0 < cα) (hcx : 0 < cx) :
    (∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 0 T, lqEtaDen cα cx cg T t ≠ 0) ↔ -(cα * √(cx / cα)) ≤ cg := by
  have hr : 0 < √(cx / cα) := Real.sqrt_pos.2 (div_pos hcx hcα)
  have ha : 0 < cα * √(cx / cα) := mul_pos hcα hr
  refine ⟨fun hD => ?_, fun hc T _ t ht => ?_⟩
  · by_contra hlt
    push Not at hlt
    set a := cα * √(cx / cα)
    set E := (a - cg) / (-a - cg)
    have hE : 1 < E := by rw [one_lt_div (by linarith)]; linarith
    have hT : 0 ≤ Real.log E / (2 * √(cx / cα)) :=
      div_nonneg (Real.log_nonneg hE.le) (by positivity)
    apply hD _ hT 0 ⟨le_rfl, hT⟩
    have : 2 * √(cx / cα) * (Real.log E / (2 * √(cx / cα)) - 0) = Real.log E := by
      rw [sub_zero]; field_simp
    rw [lqEtaDen, this, exp_log (by linarith)]
    have hne : -a - cg ≠ 0 := by linarith
    have hE' : (a + cg) * E = -(a - cg) := by
      simp only [E]; field_simp; ring
    change a - cg + (a + cg) * E = 0
    rw [hE']; ring
  · have hE1 : 1 ≤ exp (2 * √(cx / cα) * (T - t)) :=
      one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 ht.2))
    unfold lqEtaDen
    nlinarith

/-- The denominator of `η̄` in hyperbolic form: with `ρ = √((h̄/(2c_α))² + c_x/c_α)` and
`τ = T - t`, it is `-(2/c_α) e^{ρτ} (c_α ρ cosh(ρτ) + (c_g - h̄/2) sinh(ρτ))`. -/
lemma lqEtaBarDen_eq (hcα : 0 < cα) (t : ℝ) :
    lqEtaBarDen cα cx h cg T t = -(2 / cα) * exp (√((h / (2 * cα)) ^ 2 + cx / cα) * (T - t)) *
      (cα * √((h / (2 * cα)) ^ 2 + cx / cα) * cosh (√((h / (2 * cα)) ^ 2 + cx / cα) * (T - t))
        + (cg - h / 2) * sinh (√((h / (2 * cα)) ^ 2 + cx / cα) * (T - t))) := by
  have hρ : √((-h / (2 * cα)) ^ 2 + 1 / cα * cx) = √((h / (2 * cα)) ^ 2 + cx / cα) := by
    congr 1; rw [neg_div, neg_sq, one_div_mul_eq_div]
  simp only [lqEtaBarDen]
  rw [hρ]
  set ρ := √((h / (2 * cα)) ^ 2 + cx / cα)
  have h1 : exp ((-(-h / (2 * cα)) + ρ - (-(-h / (2 * cα)) - ρ)) * (T - t))
      = exp (ρ * (T - t)) * exp (ρ * (T - t)) := by
    rw [← exp_add]; ring_nf
  have h2 : exp (ρ * (T - t)) * exp (-(ρ * (T - t))) = 1 := by rw [← exp_add]; simp
  rw [h1, cosh_eq, sinh_eq]
  have h3 : cα * cα⁻¹ = 1 := mul_inv_cancel₀ hcα.ne'
  linear_combination (ρ - (cg - h / 2) / cα) * h2
    + (ρ * exp (ρ * (T - t)) * exp (-(ρ * (T - t))) + ρ * exp (ρ * (T - t)) ^ 2) * h3

/-- The raw form of the denominator of `η̄`: with `q = √((h̄/(2c_α))² + c_x/c_α)`,
`D₀ = h̄/(2c_α)` and `E = e^{2q(T-t)}`, it is `(D₀ - q) E - (D₀ + q) - c_g (1/c_α) (E - 1)`. -/
lemma lqEtaBarDen_eq_raw (t : ℝ) :
    lqEtaBarDen cα cx h cg T t =
      (h / (2 * cα) - √((h / (2 * cα)) ^ 2 + cx / cα))
          * exp (2 * √((h / (2 * cα)) ^ 2 + cx / cα) * (T - t))
        - (h / (2 * cα) + √((h / (2 * cα)) ^ 2 + cx / cα))
        - cg * (1 / cα) * (exp (2 * √((h / (2 * cα)) ^ 2 + cx / cα) * (T - t)) - 1) := by
  have hρ : √((-h / (2 * cα)) ^ 2 + 1 / cα * cx) = √((h / (2 * cα)) ^ 2 + cx / cα) := by
    congr 1; rw [neg_div, neg_sq, one_div_mul_eq_div]
  simp only [lqEtaBarDen]
  rw [hρ]
  ring_nf

lemma lqEtaBar_root_gt (hcα : 0 < cα) (hcx : 0 < cx) :
    |h / (2 * cα)| < √((h / (2 * cα)) ^ 2 + cx / cα) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := div_pos hcx hcα; linarith)

/-- Under `0 < c_α ρ cosh(ρT) + (c_g - h̄/2) sinh(ρT)`, `ρ = √((h̄/(2c_α))² + c_x/c_α)`, the
denominator of `η̄` is negative on `[0, T]`. -/
theorem lqEtaBarDen_neg_of (hcα : 0 < cα) (hcx : 0 < cx)
    (hc : 0 < cα * √((h / (2 * cα)) ^ 2 + cx / cα) * cosh (√((h / (2 * cα)) ^ 2 + cx / cα) * T)
      + (cg - h / 2) * sinh (√((h / (2 * cα)) ^ 2 + cx / cα) * T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : lqEtaBarDen cα cx h cg T t < 0 := by
  have h0 : lqEtaBarDen cα cx h cg T 0 < 0 := by
    rw [lqEtaBarDen_eq hcα, sub_zero]
    have : 0 < 2 / cα * exp (√((h / (2 * cα)) ^ 2 + cx / cα) * T) := by positivity
    nlinarith
  have hq := lqEtaBar_root_gt (h := h) hcα hcx
  rw [lqEtaBarDen_eq_raw] at h0 ⊢
  generalize √((h / (2 * cα)) ^ 2 + cx / cα) = q at hq h0 ⊢
  have hq0 : 0 < q := lt_of_le_of_lt (abs_nonneg _) hq
  have hE1 : 1 ≤ exp (2 * q * (T - t)) :=
    one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 ht.2))
  have hE2 : exp (2 * q * (T - t)) ≤ exp (2 * q * (T - 0)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
  have hD := le_abs_self (h / (2 * cα))
  set E := exp (2 * q * (T - t))
  set E0 := exp (2 * q * (T - 0))
  rcases le_or_gt (h / (2 * cα) - q - cg * (1 / cα)) 0 with hk | hk
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.2 hE1)]
  · nlinarith [mul_nonneg hk.le (sub_nonneg.2 hE2)]

theorem lqEtaBar_noPole_iff (hcα : 0 < cα) (hcx : 0 < cx) (hT : 0 ≤ T) :
    (∀ t ∈ Icc 0 T, lqEtaBarDen cα cx h cg T t ≠ 0) ↔
      0 < cα * √((h / (2 * cα)) ^ 2 + cx / cα) * cosh (√((h / (2 * cα)) ^ 2 + cx / cα) * T)
        + (cg - h / 2) * sinh (√((h / (2 * cα)) ^ 2 + cx / cα) * T) := by
  refine ⟨fun hD => ?_, fun hc t ht => (lqEtaBarDen_neg_of hcα hcx hc ht).ne⟩
  have hq := lqEtaBar_root_gt (h := h) hcα hcx
  have hq0 : 0 < √((h / (2 * cα)) ^ 2 + cx / cα) := lt_of_le_of_lt (abs_nonneg _) hq
  have hcont : ContinuousOn (lqEtaBarDen cα cx h cg T) (Icc 0 T) := by
    have : lqEtaBarDen cα cx h cg T = fun t => _ := funext (lqEtaBarDen_eq_raw (cα := cα)
      (cx := cx) (h := h) (cg := cg) (T := T))
    rw [this]; fun_prop
  have hTv : lqEtaBarDen cα cx h cg T T = -2 * √((h / (2 * cα)) ^ 2 + cx / cα) := by
    rw [lqEtaBarDen_eq_raw]; simp only [sub_self, mul_zero, exp_zero]; ring
  have h0 : lqEtaBarDen cα cx h cg T 0 < 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hT hcont ⟨by rw [hTv]; linarith, hpos⟩
    exact hD t ht ht0
  rw [lqEtaBarDen_eq hcα, sub_zero] at h0
  have : 0 < 2 / cα * exp (√((h / (2 * cα)) ^ 2 + cx / cα) * T) := by positivity
  nlinarith

/-- `η̄` has no pole on `[0, T]` for every horizon `T ≥ 0` exactly when
`c_g ≥ h̄/2 - c_α √((h̄/(2c_α))² + c_x/c_α)` (`= h̄/2 - √(h̄²/4 + c_α c_x)`). -/
theorem lqEtaBar_noPole_forall_iff (hcα : 0 < cα) (hcx : 0 < cx) :
    (∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 0 T, lqEtaBarDen cα cx h cg T t ≠ 0) ↔
      h / 2 - cα * √((h / (2 * cα)) ^ 2 + cx / cα) ≤ cg := by
  have hq := lqEtaBar_root_gt (h := h) hcα hcx
  have hD := le_abs_self (h / (2 * cα))
  have hD' := neg_abs_le (h / (2 * cα))
  have hthr : h / 2 - cα * √((h / (2 * cα)) ^ 2 + cx / cα)
      = cα * (h / (2 * cα) - √((h / (2 * cα)) ^ 2 + cx / cα)) := by
    field_simp
  rw [hthr]
  refine ⟨fun hDen => ?_, fun hc T _ t ht => ?_⟩
  · by_contra hlt
    push Not at hlt
    have hk : 0 < h / (2 * cα) - √((h / (2 * cα)) ^ 2 + cx / cα) - cg * (1 / cα) := by
      have : cg * (1 / cα) < h / (2 * cα) - √((h / (2 * cα)) ^ 2 + cx / cα) := by
        rw [mul_one_div, div_lt_iff₀ hcα]; linarith
      linarith
    generalize hqq : √((h / (2 * cα)) ^ 2 + cx / cα) = q at hq hk
    have hq0 : 0 < q := lt_of_le_of_lt (abs_nonneg _) hq
    set k := h / (2 * cα) - q - cg * (1 / cα)
    set E := (h / (2 * cα) + q - cg * (1 / cα)) / k
    have hE : 1 < E := by rw [one_lt_div hk]; linarith
    have hT : 0 ≤ Real.log E / (2 * q) := div_nonneg (Real.log_nonneg hE.le) (by positivity)
    apply hDen _ hT 0 ⟨le_rfl, hT⟩
    rw [lqEtaBarDen_eq_raw, hqq]
    have : 2 * q * (Real.log E / (2 * q) - 0) = Real.log E := by rw [sub_zero]; field_simp
    rw [this, exp_log (by linarith)]
    have hkE : k * E = h / (2 * cα) + q - cg * (1 / cα) := by
      simp only [E]; field_simp
    linear_combination hkE
  · rw [lqEtaBarDen_eq_raw]
    have hq0 : 0 < √((h / (2 * cα)) ^ 2 + cx / cα) := lt_of_le_of_lt (abs_nonneg _) hq
    have hE1 : 1 ≤ exp (2 * √((h / (2 * cα)) ^ 2 + cx / cα) * (T - t)) :=
      one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 ht.2))
    have hk : h / (2 * cα) - √((h / (2 * cα)) ^ 2 + cx / cα) - cg * (1 / cα) ≤ 0 := by
      have : h / (2 * cα) - √((h / (2 * cα)) ^ 2 + cx / cα) ≤ cg * (1 / cα) := by
        rw [mul_one_div, le_div_iff₀ hcα]; linarith
      linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.2 hE1)]

end Riccati

end MVFBSDE
