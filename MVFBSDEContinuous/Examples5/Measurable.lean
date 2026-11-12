/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.Hybrid
import MVFBSDEContinuous.DeepBSDE
import MVFBSDEContinuous.Examples5.CuckerSmale
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of the numerical solutions of Section 5

The outputs of the hybrid scheme of Section 5.1 and of the deep BSDE scheme are measurable when
their inputs are: the identities of Section 5 between the estimator and its simplified forms
need it, because a mean `∫ φ d(ℙ_X)` over the law of `X` is `𝔼[φ(X)]` only for measurable `X`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MVFBSDE

lemma measurable_indicatorBasis (xmin xmax : ℝ) (K : ℕ) (j : Fin K) :
    Measurable (indicatorBasis xmin xmax K j) := by
  unfold indicatorBasis
  split_ifs
  · exact measurable_one.indicator measurableSet_Iio
  · exact measurable_one.indicator measurableSet_Ici
  · exact measurable_one.indicator measurableSet_Ico

lemma measurable_weightField {K : ℕ} {γ : Fin K → ℝ → ℝ} (hγ : ∀ k, Measurable (γ k))
    (a : Fin K → ℝ) : Measurable (weightField γ a) := by
  unfold weightField
  exact Finset.measurable_sum _ fun k _ => (hγ k).const_mul _

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_hybridX {cα s x0 T : ℝ} {N : ℕ} {yhat : Fin N → ℝ → ℝ}
    (hy : ∀ i, Measurable (yhat i)) {w : Fin (N + 1) → Ω → ℝ} (hw : ∀ i, Measurable (w i)) :
    ∀ i, Measurable (hybridX cα s x0 T N yhat w i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [hybridX, Fin.induction_succ]
    exact (ih.sub ((measurable_const.mul ((hy i).comp ih)).mul measurable_const)).add
      (measurable_const.mul ((hw _).sub (hw _)))

lemma measurable_hybridY {cα s x0 cg T : ℝ} {N : ℕ} {yhat : Fin N → ℝ → ℝ}
    (hy : ∀ i, Measurable (yhat i)) {w : Fin (N + 1) → Ω → ℝ} (hw : ∀ i, Measurable (w i)) :
    ∀ i, Measurable (hybridY cα s x0 cg T N yhat w i) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [hybridY, Fin.lastCases_last]
    exact measurable_const.mul (measurable_hybridX hy hw _)
  | cast i =>
    simp only [hybridY, Fin.lastCases_castSucc]
    exact (hy i).comp (measurable_hybridX hy hw _)

lemma measurable_hybridZ {cα s x0 T : ℝ} {N : ℕ} {yhat zhat : Fin N → ℝ → ℝ}
    (hy : ∀ i, Measurable (yhat i)) (hz : ∀ i, Measurable (zhat i)) {w : Fin (N + 1) → Ω → ℝ}
    (hw : ∀ i, Measurable (w i)) (i : Fin N) : Measurable (hybridZ cα s x0 T N yhat zhat w i) :=
  (hz i).comp (measurable_hybridX hy hw _)

variable {n m d N : ℕ}

lemma measurable_fin_induction {α : Type*} [MeasurableSpace α] (f0 : Ω → α)
    (step : Fin N → (Ω → α) → Ω → α) (h0 : Measurable f0)
    (hs : ∀ i F, Measurable F → Measurable (step i F)) :
    ∀ i, Measurable (Fin.induction (motive := fun _ => Ω → α) f0 step i) := by
  intro j
  induction j using Fin.induction with
  | zero => simpa using h0
  | succ i ih => simpa only [Fin.induction_succ] using hs i _ ih

/-- The deep BSDE scheme started from a measurable initial value, driven by measurable grid
values and run with measurable trial functions has measurable states, when the coefficients are
measurable in `(ω, θ)` for every time and every finite law. -/
lemma measurable_deepState {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d} {c : Trial n m d N}
    (hb : ∀ t (μ : Measure (Triple n m d)), IsFiniteMeasure μ →
      Measurable fun p : Ω × Triple n m d => gen.b p.1 t p.2 μ)
    (hσ : ∀ t (μ : Measure (Triple n m d)), IsFiniteMeasure μ →
      Measurable fun p : Ω × Triple n m d => gen.σ p.1 t p.2 μ)
    (hf : ∀ t (μ : Measure (Triple n m d)), IsFiniteMeasure μ →
      Measurable fun p : Ω × Triple n m d => gen.f p.1 t p.2 μ)
    (hξ : Measurable ξ₀) (hW : ∀ i, Measurable (W i)) (hc : c.Admissible) :
    ∀ i, Measurable (deepState P T N ξ₀ gen W c i) := by
  unfold deepState
  refine measurable_fin_induction (fun ω => (ξ₀ ω, c.y₀ (ξ₀ ω))) _
    (hξ.prodMk (hc.measurable_y₀.comp hξ)) ?_
  intro i XY ih
  dsimp only
  have hΘ : Measurable fun ω' : Ω => Triple.mk (XY ω').1 (XY ω').2 (c.z i (XY ω').1) :=
    Triple.continuous_mk.measurable.comp
      (ih.fst.prodMk (ih.snd.prodMk ((hc.measurable_z i).comp ih.fst)))
  have hpair : Measurable fun ω : Ω =>
      (ω, Triple.mk (XY ω).1 (XY ω).2 (c.z i (XY ω).1)) := measurable_id.prodMk hΘ
  have hΔ : Measurable (increment W i) := (hW _).sub (hW _)
  have hmul : ∀ {k l : ℕ} {F : Ω → Mat k l} {G : Ω → Vec l}, Measurable F → Measurable G →
      Measurable fun ω => Mat.mulVec (F ω) (G ω) := fun hF hG =>
    (Mat.mulVecL.continuous₂.measurable).comp (hF.prodMk hG)
  have hμ : IsFiniteMeasure (law P fun ω' : Ω => Triple.mk (XY ω').1 (XY ω').2 (c.z i (XY ω').1)) :=
    Measure.isFiniteMeasure_map _ _
  have h1 : Measurable fun ω => gen.b ω (gridTime T N i)
      (Triple.mk (XY ω).1 (XY ω).2 (c.z i (XY ω).1))
      (law P fun ω' : Ω => Triple.mk (XY ω').1 (XY ω').2 (c.z i (XY ω').1)) :=
    (hb _ _ hμ).comp hpair
  have h2 : Measurable fun ω => gen.σ ω (gridTime T N i)
      (Triple.mk (XY ω).1 (XY ω).2 (c.z i (XY ω).1))
      (law P fun ω' : Ω => Triple.mk (XY ω').1 (XY ω').2 (c.z i (XY ω').1)) :=
    (hσ _ _ hμ).comp hpair
  have h3 : Measurable fun ω => gen.f ω (gridTime T N i)
      (Triple.mk (XY ω).1 (XY ω).2 (c.z i (XY ω).1))
      (law P fun ω' : Ω => Triple.mk (XY ω').1 (XY ω').2 (c.z i (XY ω').1)) :=
    (hf _ _ hμ).comp hpair
  exact (ih.fst.fun_add ((h1.fun_const_smul _).fun_add (hmul h2 hΔ))).prodMk
    (ih.snd.fun_add ((h3.fun_const_smul _).fun_neg.fun_add
      (hmul ((hc.measurable_z i).comp ih.fst) hΔ)))

lemma measurable_deepX {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d} {c : Trial n m d N}
    (hb : ∀ t (μ : Measure (Triple n m d)), IsFiniteMeasure μ →
      Measurable fun p : Ω × Triple n m d => gen.b p.1 t p.2 μ)
    (hσ : ∀ t (μ : Measure (Triple n m d)), IsFiniteMeasure μ →
      Measurable fun p : Ω × Triple n m d => gen.σ p.1 t p.2 μ)
    (hf : ∀ t (μ : Measure (Triple n m d)), IsFiniteMeasure μ →
      Measurable fun p : Ω × Triple n m d => gen.f p.1 t p.2 μ)
    (hξ : Measurable ξ₀) (hW : ∀ i, Measurable (W i)) (hc : c.Admissible) (i : Fin (N + 1)) :
    Measurable (deepX P T N ξ₀ gen W c i) :=
  (measurable_deepState hb hσ hf hξ hW hc i).fst

end MVFBSDE

namespace MVFBSDE

variable {n : ℕ}

lemma continuous_pairVec : Continuous fun p : Vec n × Vec n => pairVec p.1 p.2 := by
  unfold pairVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  · simp only [Fin.append_right]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

lemma continuous_csKernel (β : ℝ) :
    Continuous fun q : Vec n × Vec n × Vec n × Vec n => csKernel β q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold csKernel
  refine Continuous.smul
    (f := fun q : Vec n × Vec n × Vec n × Vec n => (1 + ‖q.1 - q.2.2.1‖ ^ 2) ^ (-β))
    (g := fun q : Vec n × Vec n × Vec n × Vec n => q.2.2.2 - q.2.1) ?_ (by fun_prop)
  refine Continuous.rpow_const (by fun_prop) fun q => Or.inl ?_
  positivity

lemma measurable_integral_param {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {G : E × E → F} (hG : Measurable G) (μ : Measure E)
    [SFinite μ] : Measurable fun θ => ∫ θ', G (θ, θ') ∂μ :=
  (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma measurable_gradient_param {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {G : α → Vec n → ℝ}
    (hG : Continuous G.uncurry) {u : α → Vec n} (hu : Measurable u) :
    Measurable fun a => gradient (G a) (u a) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.measurable.comp
    ((measurable_fderiv_with_param ℝ hG).comp (measurable_id.prodMk hu))

@[fun_prop]
lemma Continuous.csKernel' {α : Type*} [TopologicalSpace α] (β : ℝ) {f g h k : α → Vec n}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    Continuous fun a => csKernel β (f a) (g a) (h a) (k a) := by
  unfold csKernel
  refine Continuous.smul (f := fun a => (1 + ‖f a - h a‖ ^ 2) ^ (-β)) ?_ (hk.sub hg)
  exact (continuous_const.add ((hf.sub hh).norm.pow 2)).rpow_const fun a =>
    Or.inl (by positivity : (0 : ℝ) < 1 + ‖f a - h a‖ ^ 2).ne'

@[fun_prop]
lemma Continuous.pairVec' {α : Type*} [TopologicalSpace α] {f g : α → Vec n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => pairVec (f a) (g a) :=
  continuous_pairVec.comp (hf.prodMk hg)

@[fun_prop]
lemma Continuous.fstHalf' {α : Type*} [TopologicalSpace α] {f : α → Vec (n + n)}
    (hf : Continuous f) : Continuous fun a => fstHalf (f a) := continuous_fstHalf.comp hf

@[fun_prop]
lemma Continuous.sndHalf' {α : Type*} [TopologicalSpace α] {f : α → Vec (n + n)}
    (hf : Continuous f) : Continuous fun a => sndHalf (f a) := continuous_sndHalf.comp hf

@[fun_prop]
lemma Continuous.triple_x' {α : Type*} [TopologicalSpace α] {k l d : ℕ} {f : α → Triple k l d}
    (hf : Continuous f) : Continuous fun a => (f a).x := Triple.continuous_x.comp hf

@[fun_prop]
lemma Continuous.triple_y' {α : Type*} [TopologicalSpace α] {k l d : ℕ} {f : α → Triple k l d}
    (hf : Continuous f) : Continuous fun a => (f a).y := Triple.continuous_y.comp hf

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The drift of `eq:fbsde_cs` is measurable in `(ω, θ)` for every time and every s-finite law. -/
lemma csGenerator_b_measurable (β γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (μ : Measure (Triple (n + n) (n + n) n)) [SFinite μ] :
    Measurable fun p : Ω × Triple (n + n) (n + n) n => (csGenerator Ω n β γ σ).b p.1 t p.2 μ := by
  change Measurable fun p : Ω × Triple (n + n) (n + n) n => pairVec (sndHalf p.2.x)
    ((∫ θ', csKernel β (fstHalf p.2.x) (sndHalf p.2.x) (fstHalf θ'.x) (sndHalf θ'.x) ∂μ)
      - (1 / (2 * γ)) • sndHalf p.2.y)
  have hI := measurable_integral_param (G := fun q : Triple (n + n) (n + n) n × Triple (n + n)
    (n + n) n => csKernel β (fstHalf q.1.x) (sndHalf q.1.x) (fstHalf q.2.x) (sndHalf q.2.x))
    (by fun_prop : Continuous _).measurable μ
  have hc : Continuous fun q : Vec n × Triple (n + n) (n + n) n =>
      pairVec (sndHalf q.2.x) (q.1 - (1 / (2 * γ)) • sndHalf q.2.y) := by fun_prop
  exact hc.measurable.comp ((hI.comp measurable_snd).prodMk measurable_snd)

/-- The driver of `eq:fbsde_cs` is measurable in `(ω, θ)` for every time and every s-finite
law. -/
lemma csGenerator_f_measurable (β γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (μ : Measure (Triple (n + n) (n + n) n)) [SFinite μ] :
    Measurable fun p : Ω × Triple (n + n) (n + n) n => (csGenerator Ω n β γ σ).f p.1 t p.2 μ := by
  set E := Triple (n + n) (n + n) n
  change Measurable fun p : Ω × E => pairVec
    ((∫ θ', gradient (fun x => ⟪csKernel β x (sndHalf p.2.x) (fstHalf θ'.x) (sndHalf θ'.x),
        sndHalf p.2.y⟫_ℝ) (fstHalf p.2.x) ∂μ)
      + ∫ θ', gradient (fun x => ⟪csKernel β (fstHalf θ'.x) (sndHalf θ'.x) x (sndHalf p.2.x),
        sndHalf θ'.y⟫_ℝ) (fstHalf p.2.x) ∂μ)
    (fstHalf p.2.y
      + (∫ θ', gradient (fun v => ⟪csKernel β (fstHalf p.2.x) v (fstHalf θ'.x) (sndHalf θ'.x),
          sndHalf p.2.y⟫_ℝ) (sndHalf p.2.x) ∂μ)
      + (∫ θ', gradient (fun v => ⟪csKernel β (fstHalf θ'.x) (sndHalf θ'.x) (fstHalf p.2.x) v,
          sndHalf θ'.y⟫_ℝ) (sndHalf p.2.x) ∂μ)
      + (2 : ℝ) • (sndHalf p.2.x - ∫ θ', sndHalf θ'.x ∂μ))
  have gA := measurable_integral_param (G := fun q : E × E => gradient (fun x =>
      ⟪csKernel β x (sndHalf q.1.x) (fstHalf q.2.x) (sndHalf q.2.x), sndHalf q.1.y⟫_ℝ)
      (fstHalf q.1.x))
    (measurable_gradient_param (G := fun (q : E × E) (x : Vec n) =>
      ⟪csKernel β x (sndHalf q.1.x) (fstHalf q.2.x) (sndHalf q.2.x), sndHalf q.1.y⟫_ℝ)
      (by fun_prop) (by fun_prop : Continuous fun q : E × E => fstHalf q.1.x).measurable) μ
  have gB := measurable_integral_param (G := fun q : E × E => gradient (fun x =>
      ⟪csKernel β (fstHalf q.2.x) (sndHalf q.2.x) x (sndHalf q.1.x), sndHalf q.2.y⟫_ℝ)
      (fstHalf q.1.x))
    (measurable_gradient_param (G := fun (q : E × E) (x : Vec n) =>
      ⟪csKernel β (fstHalf q.2.x) (sndHalf q.2.x) x (sndHalf q.1.x), sndHalf q.2.y⟫_ℝ)
      (by fun_prop) (by fun_prop : Continuous fun q : E × E => fstHalf q.1.x).measurable) μ
  have gC := measurable_integral_param (G := fun q : E × E => gradient (fun v =>
      ⟪csKernel β (fstHalf q.1.x) v (fstHalf q.2.x) (sndHalf q.2.x), sndHalf q.1.y⟫_ℝ)
      (sndHalf q.1.x))
    (measurable_gradient_param (G := fun (q : E × E) (v : Vec n) =>
      ⟪csKernel β (fstHalf q.1.x) v (fstHalf q.2.x) (sndHalf q.2.x), sndHalf q.1.y⟫_ℝ)
      (by fun_prop) (by fun_prop : Continuous fun q : E × E => sndHalf q.1.x).measurable) μ
  have gD := measurable_integral_param (G := fun q : E × E => gradient (fun v =>
      ⟪csKernel β (fstHalf q.2.x) (sndHalf q.2.x) (fstHalf q.1.x) v, sndHalf q.2.y⟫_ℝ)
      (sndHalf q.1.x))
    (measurable_gradient_param (G := fun (q : E × E) (v : Vec n) =>
      ⟪csKernel β (fstHalf q.2.x) (sndHalf q.2.x) (fstHalf q.1.x) v, sndHalf q.2.y⟫_ℝ)
      (by fun_prop) (by fun_prop : Continuous fun q : E × E => sndHalf q.1.x).measurable) μ
  have hc : Continuous fun q : (Vec n × Vec n × Vec n × Vec n) × E =>
      pairVec (q.1.1 + q.1.2.1) (fstHalf q.2.y + q.1.2.2.1 + q.1.2.2.2
        + (2 : ℝ) • (sndHalf q.2.x - ∫ θ', sndHalf θ'.x ∂μ)) := by fun_prop
  have hs : Measurable (Prod.snd : Ω × E → E) := measurable_snd
  have key := hc.measurable.comp (((gA.comp hs).prodMk
    ((gB.comp hs).prodMk ((gC.comp hs).prodMk (gD.comp hs)))).prodMk hs)
  exact key

end MVFBSDE
