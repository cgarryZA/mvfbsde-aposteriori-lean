-- ### MVFBSDE.Vec  (MVFBSDE/Basic.lean:37)
/-- The space `ℝ^k` with its Euclidean inner product and norm. -/
abbrev Vec (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

-- ### MVFBSDE.Mat  (MVFBSDE/Basic.lean:40)
/-- The space `ℝ^{k×l}` of real `k × l` matrices with the trace inner product
`⟨z₁, z₂⟩ = tr(z₁^* z₂)` and the Frobenius norm, as a Euclidean space over the index pairs. -/
abbrev Mat (k l : ℕ) : Type := EuclideanSpace ℝ (Fin k × Fin l)

-- ### MVFBSDE.Triple  (MVFBSDE/Basic.lean:44)
/-- The space of triples `(x, y, z) ∈ ℝ^n × ℝ^m × ℝ^{m×d}` with the inner product
`⟨θ₁, θ₂⟩ = ⟨x₁, x₂⟩ + ⟨y₁, y₂⟩ + ⟨z₁, z₂⟩`, as a Euclidean space over
`Fin n ⊕ Fin m ⊕ (Fin m × Fin d)`. -/
abbrev Triple (n m d : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin m ⊕ (Fin m × Fin d))

-- ### MVFBSDE.Mat.ofMatrix  (MVFBSDE/Basic.lean:53)
/-- The element of `Mat k l` with the entries of a real `k × l` matrix. -/
def ofMatrix (A : Matrix (Fin k) (Fin l) ℝ) : Mat k l := WithLp.toLp 2 fun q => A q.1 q.2

-- ### MVFBSDE.Mat.toMatrix  (MVFBSDE/Basic.lean:56)
/-- The real `k × l` matrix with the entries of an element of `Mat k l`. -/
def toMatrix (z : Mat k l) : Matrix (Fin k) (Fin l) ℝ := fun i j => z (i, j)

-- ### MVFBSDE.Mat.mulVec  (MVFBSDE/Basic.lean:69)
/-- The product `z w ∈ ℝ^k` of a matrix `z ∈ ℝ^{k×l}` with a vector `w ∈ ℝ^l`. -/
def mulVec (z : Mat k l) (w : Vec l) : Vec k := WithLp.toLp 2 ((toMatrix z).mulVec w)

-- ### MVFBSDE.Mat.leftMul  (MVFBSDE/Basic.lean:75)
/-- The product `A z ∈ ℝ^{p×l}` of a real `p × k` matrix `A` with `z ∈ ℝ^{k×l}`. -/
def leftMul (A : Matrix (Fin p) (Fin k) ℝ) (z : Mat k l) : Mat p l := ofMatrix (A * toMatrix z)

-- ### MVFBSDE.Mat.outer  (MVFBSDE/Basic.lean:78)
/-- The outer product `u w^* ∈ ℝ^{k×l}` of `u ∈ ℝ^k` and `w ∈ ℝ^l`. -/
def outer (u : Vec k) (w : Vec l) : Mat k l := ofMatrix (Matrix.vecMulVec u w)

-- ### MVFBSDE.Mat.identity  (MVFBSDE/Basic.lean:84)
/-- The identity matrix `I_k`. -/
def identity (k : ℕ) : Mat k k := ofMatrix 1

-- ### MVFBSDE.Triple.mk  (MVFBSDE/Basic.lean:133)
/-- The triple `(x, y, z)`. -/
def mk (x : Vec n) (y : Vec m) (z : Mat m d) : Triple n m d :=
  WithLp.toLp 2 (Sum.elim (fun i => x i) (Sum.elim (fun i => y i) fun q => z q))

-- ### MVFBSDE.errorSq  (MVFBSDE/Estimator.lean:56)
/-- The squared error between two 4-tuples `u = (X, Y, Z, M)` and `v = (X', Y', Z', M')` on
`π_N`: `max_{i ≤ N} (𝔼|X_i - X'_i|² + 𝔼|Y_i - Y'_i|²) + ∑_{i<N} 𝔼|Z_i - Z'_i|² τ_N
+ 𝔼|M_N - M'_N|²`, the left side of Proposition 2.1 and of Theorems 3.1 and 3.2. -/
def errorSq (P : Measure Ω) (T : ℝ) (N : ℕ) (u v : Tuple Ω n m d N) : ℝ≥0∞ :=
  (⨆ i : Fin (N + 1), meanSq P (fun ω => u.X i ω - v.X i ω)
      + meanSq P (fun ω => u.Y i ω - v.Y i ω))
    + ∑ i : Fin N, meanSq P (fun ω => u.Z i ω - v.Z i ω) * ENNReal.ofReal (stepSize T N)
    + meanSq P (fun ω => u.M (Fin.last N) ω - v.M (Fin.last N) ω)

-- ### MVFBSDE.Generator  (MVFBSDE/Generator.lean:36)
/-- The generator `(b, σ, f, g)` of the discrete MV-FBSDE (2.1): random coefficients, the first
three functions of `(ω, t, θ, μ)` with `θ = (x, y, z)` and `μ` a law on the triples, the last a
function of `(ω, x, ν)` with `ν` a law on `ℝ^n`. -/
structure Generator (Ω : Type*) (n m d : ℕ) where
  /-- The drift `b`. -/
  b : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Vec n
  /-- The diffusion coefficient `σ`. -/
  σ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Mat n d
  /-- The driver `f`. -/
  f : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Vec m
  /-- The terminal function `g`. -/
  g : Ω → Vec n → Measure (Vec n) → Vec m

-- ### MVFBSDE.Generator.mk  (MVFBSDE/Generator.lean:39)
structure Generator (Ω : Type*) (n m d : ℕ) where

-- ### MVFBSDE.Generator.b  (MVFBSDE/Generator.lean:41)
  b : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Vec n

-- ### MVFBSDE.Generator.σ  (MVFBSDE/Generator.lean:43)
  σ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Mat n d

-- ### MVFBSDE.Generator.f  (MVFBSDE/Generator.lean:45)
  f : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Vec m

-- ### MVFBSDE.Generator.g  (MVFBSDE/Generator.lean:47)
  g : Ω → Vec n → Measure (Vec n) → Vec m

-- ### MVFBSDE.Generator.IsMeasurable  (MVFBSDE/Generator.lean:53)
/-- The measurability of the generator in (H.1)'s preamble: for every `t ∈ [0, T]` and every law
`μ ∈ 𝒫₂`, the maps `(ω, θ) ↦ b(ω, t, θ, μ)`, `σ(ω, t, θ, μ)`, `f(ω, t, θ, μ)` are measurable,
and for every `ν ∈ 𝒫₂` the map `(ω, x) ↦ g(ω, x, ν)` is measurable. -/
structure IsMeasurable (T : ℝ) (gen : Generator Ω n m d) : Prop where
  b : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable fun p : Ω × Triple n m d => gen.b p.1 t p.2 μ
  σ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable fun p : Ω × Triple n m d => gen.σ p.1 t p.2 μ
  f : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable fun p : Ω × Triple n m d => gen.f p.1 t p.2 μ
  g : ∀ ν ∈ P2 (Vec n), Measurable fun p : Ω × Vec n => gen.g p.1 p.2 ν

-- ### MVFBSDE.Generator.IsMeasurable.mk  (MVFBSDE/Generator.lean:56)
structure IsMeasurable (T : ℝ) (gen : Generator Ω n m d) : Prop where

-- ### MVFBSDE.Generator.IsAdapted  (MVFBSDE/Generator.lean:65)
/-- The adaptedness of the generator, which (H.1) does not state: for every `t ∈ [0, T]` and
`μ ∈ 𝒫₂`, the maps `(ω, θ) ↦ b(ω, t, θ, μ)`, `σ(ω, t, θ, μ)`, `f(ω, t, θ, μ)` are measurable for
`𝓕_t ⊗ 𝓑`, and for `ν ∈ 𝒫₂` the map `(ω, x) ↦ g(ω, x, ν)` is measurable for `𝓕_T ⊗ 𝓑`. -/
structure IsAdapted (𝓕 : MeasureTheory.Filtration ℝ m0) (T : ℝ) (gen : Generator Ω n m d) :
    Prop where
  b : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => gen.b p.1 t p.2 μ
  σ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => gen.σ p.1 t p.2 μ
  f : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
    Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => gen.f p.1 t p.2 μ
  g : ∀ ν ∈ P2 (Vec n),
    Measurable[(𝓕 T).prod inferInstance] fun p : Ω × Vec n => gen.g p.1 p.2 ν

-- ### MVFBSDE.Generator.IsAdapted.mk  (MVFBSDE/Generator.lean:68)
structure IsAdapted (𝓕 : MeasureTheory.Filtration ℝ m0) (T : ℝ) (gen : Generator Ω n m d) :

-- ### MVFBSDE.IsLipschitzW2  (MVFBSDE/Generator.lean:81)
/-- Lipschitz continuity in the state and the law with constant `L`:
`|φ(θ₁, μ₁) - φ(θ₂, μ₂)| ≤ L (|θ₁ - θ₂| + 𝒲₂(μ₁, μ₂))` for all states and all `μ₁, μ₂ ∈ 𝒫₂`. -/
def IsLipschitzW2 {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] (L : ℝ) (φ : E → Measure E → F) : Prop :=
  ∀ θ₁ θ₂ : E, ∀ μ₁ ∈ P2 E, ∀ μ₂ ∈ P2 E,
    ‖φ θ₁ μ₁ - φ θ₂ μ₂‖ ≤ L * (‖θ₁ - θ₂‖ + (wasserstein2 μ₁ μ₂).toReal)

-- ### MVFBSDE.MonotonicityConstants  (MVFBSDE/Generator.lean:88)
/-- The conditions of (H.1)(1) on the constants: `G ∈ ℝ^{m×n}` has full rank, `α, β₁, β₂ ≥ 0`,
`α + β₁ > 0`, `β₁ + β₂ > 0`, `β₁ > 0` when `m < n`, and `α > 0`, `β₂ > 0` when `m > n`. -/
structure MonotonicityConstants (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ) : Prop where
  rank : G.rank = min m n
  alpha_nonneg : 0 ≤ α
  beta₁_nonneg : 0 ≤ β₁
  beta₂_nonneg : 0 ≤ β₂
  alpha_add_beta₁_pos : 0 < α + β₁
  beta₁_add_beta₂_pos : 0 < β₁ + β₂
  beta₁_pos_of_lt : m < n → 0 < β₁
  alpha_pos_of_gt : n < m → 0 < α
  beta₂_pos_of_gt : n < m → 0 < β₂

-- ### MVFBSDE.MonotonicityConstants.mk  (MVFBSDE/Generator.lean:90)
structure MonotonicityConstants (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ) : Prop where

-- ### MVFBSDE.MonotonicityH1  (MVFBSDE/Generator.lean:101)
/-- (H.1)(1), monotonicity, with the constants `G, α, β₁, β₂`: the conditions on the constants,
and for every `t ∈ [0, T]` and all square-integrable random triples `Θᵢ = (Xᵢ, Yᵢ, Zᵢ)` the
inequality (2.2) between expectations and the inequality for `g`; here `δX = X₁ - X₂` etc. and
the laws are the laws of `Θᵢ` and of `Xᵢ`. -/
structure MonotonicityH1 (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ) : Prop where
  constants : MonotonicityConstants G α β₁ β₂
  coeff : ∀ t ∈ Set.Icc 0 T, ∀ (X₁ X₂ : Ω → Vec n) (Y₁ Y₂ : Ω → Vec m) (Z₁ Z₂ : Ω → Mat m d),
    MemLp X₁ 2 P → MemLp X₂ 2 P → MemLp Y₁ 2 P → MemLp Y₂ 2 P → MemLp Z₁ 2 P → MemLp Z₂ 2 P →
    let Θ₁ := fun ω => Triple.mk (X₁ ω) (Y₁ ω) (Z₁ ω)
    let Θ₂ := fun ω => Triple.mk (X₂ ω) (Y₂ ω) (Z₂ ω)
    (∫ ω, ⟪gen.b ω t (Θ₁ ω) (law P Θ₁) - gen.b ω t (Θ₂ ω) (law P Θ₂),
        Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)⟫_ℝ ∂P)
      + (∫ ω, ⟪gen.σ ω t (Θ₁ ω) (law P Θ₁) - gen.σ ω t (Θ₂ ω) (law P Θ₂),
        Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)⟫_ℝ ∂P)
      + (∫ ω, ⟪-gen.f ω t (Θ₁ ω) (law P Θ₁) + gen.f ω t (Θ₂ ω) (law P Θ₂),
        Matrix.toEuclideanLin G (X₁ ω - X₂ ω)⟫_ℝ ∂P)
      ≤ -β₁ * ((∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)‖ ^ 2 ∂P)
          + ∫ ω, ‖Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)‖ ^ 2 ∂P)
        - β₂ * ∫ ω, ‖Matrix.toEuclideanLin G (X₁ ω - X₂ ω)‖ ^ 2 ∂P
  terminal : ∀ X₁ X₂ : Ω → Vec n, MemLp X₁ 2 P → MemLp X₂ 2 P →
    α * ∫ ω, ‖Matrix.toEuclideanLin G (X₁ ω - X₂ ω)‖ ^ 2 ∂P
      ≤ ∫ ω, ⟪gen.g ω (X₁ ω) (law P X₁) - gen.g ω (X₂ ω) (law P X₂),
        Matrix.toEuclideanLin G (X₁ ω - X₂ ω)⟫_ℝ ∂P

-- ### MVFBSDE.MonotonicityH1.mk  (MVFBSDE/Generator.lean:105)
structure MonotonicityH1 (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d)

-- ### MVFBSDE.LipschitzH1  (MVFBSDE/Generator.lean:126)
/-- (H.1)(2), Lipschitz continuity with constant `L ≥ 0`: outside one `P`-null set of `ω`, for all
`t ∈ [0, T]`, the coefficients `b, σ, f` at `(ω, t)` and `g` at `ω` satisfy `IsLipschitzW2 L`. -/
structure LipschitzH1 (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  ae : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) ∧
      IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t)) ∧ IsLipschitzW2 L (gen.g ω)

-- ### MVFBSDE.LipschitzH1.mk  (MVFBSDE/Generator.lean:128)
structure LipschitzH1 (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d) (L : ℝ) : Prop where

-- ### MVFBSDE.CoeffIntegrability  (MVFBSDE/Generator.lean:133)
/-- The part of (H.1)(3) on the coefficients: for every `t ∈ [0, T]`, `b(·, t, 0, δ₀)`,
`σ(·, t, 0, δ₀)`, `f(·, t, 0, δ₀)` lie in `L²(𝓕_t)`, and `g(·, 0, δ₀) ∈ L²(𝓕_T; ℝ^m)`. -/
structure CoeffIntegrability (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    (gen : Generator Ω n m d) : Prop where
  b : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.b ω t 0 (Measure.dirac 0)
  σ : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.σ ω t 0 (Measure.dirac 0)
  f : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => gen.f ω t 0 (Measure.dirac 0)
  g : MemL2At P (𝓕 T) fun ω => gen.g ω 0 (Measure.dirac 0)

-- ### MVFBSDE.CoeffIntegrability.mk  (MVFBSDE/Generator.lean:135)
structure CoeffIntegrability (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)

-- ### MVFBSDE.IntegrabilityH1  (MVFBSDE/Generator.lean:142)
/-- (H.1)(3), integrability: `ξ₀ ∈ L²(𝓕_0; ℝ^n)`, and the coefficients at `(0, δ₀)` are as in
`CoeffIntegrability`. -/
structure IntegrabilityH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) : Prop where
  init : MemL2At P (𝓕 0) ξ₀
  coeff : CoeffIntegrability P 𝓕 T gen

-- ### MVFBSDE.IntegrabilityH1.mk  (MVFBSDE/Generator.lean:144)
structure IntegrabilityH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)

-- ### MVFBSDE.AssumptionH1  (MVFBSDE/Generator.lean:149)
/-- Assumption (H.1) with the constants `G, α, β₁, β₂` of (H.1)(1) and `L` of (H.1)(2): the
measurability of its preamble and its items (1), (2), (3). -/
structure AssumptionH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ) : Prop where
  measurable : gen.IsMeasurable (m0 := m0) T
  monotone : MonotonicityH1 P T gen G α β₁ β₂
  lipschitz : LipschitzH1 P T gen L
  integrable : IntegrabilityH1 P 𝓕 T ξ₀ gen

-- ### MVFBSDE.AssumptionH1.mk  (MVFBSDE/Generator.lean:151)
structure AssumptionH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (ξ₀ : Ω → Vec n)

-- ### MVFBSDE.Bridges.IsStepProcess  (MVFBSDE/LiteralSpace.lean:40)
/-- A process on `[0, T]` constant on every cell `[t_i, t_{i+1})`, `i < N`. -/
def IsStepProcess (T : ℝ) (N : ℕ) (U : ℝ → Ω → F) : Prop :=
  ∀ i : Fin N, ∀ t ∈ Set.Ico (gridTime T N i) (gridTime T N ((i : ℕ) + 1)),
    U t = U (gridTime T N i)

-- ### MVFBSDE.Bridges.gridValues  (MVFBSDE/LiteralSpace.lean:45)
/-- The values `U_{t_0}, …, U_{t_N}` of a process at the grid times. -/
def gridValues (T : ℝ) (N : ℕ) (U : ℝ → Ω → F) : Fin (N + 1) → Ω → F :=
  fun i => U (gridTime T N i)

-- ### MVFBSDE.Bridges.IsMartingaleOn  (MVFBSDE/LiteralSpace.lean:51)
/-- A martingale for the filtration `𝓕` on `[0, T]`: adapted and integrable at every
`t ∈ [0, T]`, with `𝔼[M_t | 𝓕_s] = M_s` almost surely for `0 ≤ s ≤ t ≤ T`. -/
structure IsMartingaleOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (M : ℝ → Ω → E) : Prop where
  adapted : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (M t)
  integrable : ∀ t ∈ Set.Icc 0 T, Integrable (M t) P
  condExp : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → P[M t | 𝓕 s] =ᵐ[P] M s

-- ### MVFBSDE.Bridges.IsMartingaleOn.mk  (MVFBSDE/LiteralSpace.lean:53)
structure IsMartingaleOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- ### MVFBSDE.Bridges.LiteralInSN  (MVFBSDE/LiteralSpace.lean:61)
/-- Membership in `𝒮_N` (Definition 2.1) read literally: `X, Y, Z, M` are processes on
`[0, T]`, constant on every cell `[t_i, t_{i+1})`, with every value `U_t ∈ L²(𝓕_t)`,
`M_0 = 0` almost surely, and `M` and `M W^*` martingales for `𝓕` on `[0, T]`. -/
structure LiteralInSN (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (W : ℝ → Ω → Vec d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (M : ℝ → Ω → Vec m) : Prop where
  step_X : IsStepProcess T N X
  step_Y : IsStepProcess T N Y
  step_Z : IsStepProcess T N Z
  step_M : IsStepProcess T N M
  X_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (X t)
  Y_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (Y t)
  Z_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (Z t)
  M_L2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (M t)
  M_zero : M 0 =ᵐ[P] 0
  martingale : IsMartingaleOn P 𝓕 T M
  orthogonal : IsMartingaleOn P 𝓕 T fun t ω => Mat.outer (M t ω) (W t ω)

-- ### MVFBSDE.Bridges.LiteralInSN.mk  (MVFBSDE/LiteralSpace.lean:64)
structure LiteralInSN (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)

-- ### MVFBSDE.Bridges.literalTuple  (MVFBSDE/LiteralSpace.lean:79)
/-- The grid tuple of four processes on `[0, T]`: their values at the grid times, `Z` at
`t_0, …, t_{N-1}`. -/
def literalTuple (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) (M : ℝ → Ω → Vec m) : Tuple Ω n m d N :=
  ⟨gridValues T N X, gridValues T N Y, fun i => Z (gridTime T N i), gridValues T N M⟩

-- ### MVFBSDE.Bridges.IsContinuousDriver  (MVFBSDE/LiteralSpace.lean:85)
/-- The driving martingale of (2.1) read literally, for the grid `π_N`: an `ℝ^d`-valued process
`W` on `[0, T]` with every `W_t ∈ L²(𝓕_t)`, measurable jointly in `(ω, t)`, a martingale for
`𝓕` on `[0, T]`, whose grid increments satisfy `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d` almost surely for
every `i < N`. -/
structure IsContinuousDriver (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (W : ℝ → Ω → Vec d) : Prop where
  adaptedL2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) (W t)
  measurable : Measurable fun p : Ω × ℝ => W p.2 p.1
  martingale : IsMartingaleOn P 𝓕 T W
  condCov : ∀ i : Fin N,
    P[fun ω => Mat.outer (increment (gridValues T N W) i ω) (increment (gridValues T N W) i ω)
      | 𝓕 (gridTime T N i)] =ᵐ[P] fun _ => stepSize T N • Mat.identity d

-- ### MVFBSDE.Bridges.IsContinuousDriver.mk  (MVFBSDE/LiteralSpace.lean:89)
structure IsContinuousDriver (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)

-- ### MVFBSDE.SolvesScheme  (MVFBSDE/Scheme.lean:32)
/-- The discrete MV-FBSDE (2.1) on `π_N` with initial value `ξ₀`, generator `gen` and driving
martingale `W`: almost surely, for every `i < N`,
`ΔX_i = b(t_i, Θ_i, ℙ_{Θ_i}) τ_N + σ(t_i, Θ_i, ℙ_{Θ_i}) ΔW_i` and
`ΔY_i = -f(t_i, Θ_i, ℙ_{Θ_i}) τ_N + Z_i ΔW_i + ΔM_i`, with `X_0 = ξ₀` and
`Y_N = g(X_N, ℙ_{X_N})`. -/
structure SolvesScheme (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  forward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.X i ω =
    stepSize T N • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
      + Mat.mulVec (gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) (increment W i ω)
  backward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.Y i ω =
    -(stepSize T N • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω
  initial : u.X 0 =ᵐ[P] ξ₀
  terminal : ∀ᵐ ω ∂P,
    u.Y (Fin.last N) ω = gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))

-- ### MVFBSDE.SolvesScheme.mk  (MVFBSDE/Scheme.lean:37)
structure SolvesScheme (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n)

-- ### MVFBSDE.Sources  (MVFBSDE/Scheme.lean:61)
/-- The sources of the λ-family (2.3): grid processes `φ_i ∈ ℝ^n`, `ψ_i ∈ ℝ^{n×d}`,
`γ_i ∈ ℝ^m` for `i < N`, and a terminal source `η ∈ ℝ^m`. -/
structure Sources (Ω : Type*) (n m d N : ℕ) where
  /-- The drift source `φ`. -/
  φ : Fin N → Ω → Vec n
  /-- The diffusion source `ψ`. -/
  ψ : Fin N → Ω → Mat n d
  /-- The driver source `γ`. -/
  γ : Fin N → Ω → Vec m
  /-- The terminal source `η`. -/
  η : Ω → Vec m

-- ### MVFBSDE.Sources.mk  (MVFBSDE/Scheme.lean:63)
structure Sources (Ω : Type*) (n m d N : ℕ) where

-- ### MVFBSDE.Sources.φ  (MVFBSDE/Scheme.lean:65)
  φ : Fin N → Ω → Vec n

-- ### MVFBSDE.Sources.ψ  (MVFBSDE/Scheme.lean:67)
  ψ : Fin N → Ω → Mat n d

-- ### MVFBSDE.Sources.γ  (MVFBSDE/Scheme.lean:69)
  γ : Fin N → Ω → Vec m

-- ### MVFBSDE.Sources.η  (MVFBSDE/Scheme.lean:71)
  η : Ω → Vec m

-- ### MVFBSDE.Sources.Admissible  (MVFBSDE/Scheme.lean:76)
/-- The conditions of (2.3) on the sources: `φ_i, ψ_i, γ_i ∈ L²(𝓕_{t_i})` for `i < N` and
`η ∈ L²(𝓕_T; ℝ^m)`. -/
structure Sources.Admissible (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (s : Sources Ω n m d N) : Prop where
  φ : GridAdaptedL2 P 𝓕 T N s.φ
  ψ : GridAdaptedL2 P 𝓕 T N s.ψ
  γ : GridAdaptedL2 P 𝓕 T N s.γ
  η : MemL2At P (𝓕 T) s.η

-- ### MVFBSDE.Sources.Admissible.mk  (MVFBSDE/Scheme.lean:78)
structure Sources.Admissible (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)

-- ### MVFBSDE.SolvesLambda  (MVFBSDE/Scheme.lean:85)
/-- The system (2.3) with parameter `lam` (the paper's `λ`), the matrix `G` and constants
`β₁, β₂` of (H.1)(1), initial value `ξ₀`, generator `gen`, sources `s` and driving martingale
`W`: almost surely, for every `i < N`,
`ΔX_i = [(1-λ)β₁(-G^*Y_i) + λ b(t_i, Θ_i, ℙ_{Θ_i}) + φ_i] τ_N
  + [(1-λ)β₁(-G^*Z_i) + λ σ(t_i, Θ_i, ℙ_{Θ_i}) + ψ_i] ΔW_i`,
`ΔY_i = -[(1-λ)β₂ G X_i + λ f(t_i, Θ_i, ℙ_{Θ_i}) + γ_i] τ_N + Z_i ΔW_i + ΔM_i`,
with `X_0 = ξ₀` and `Y_N = (1-λ) G X_N + λ g(X_N, ℙ_{X_N}) + η`. -/
structure SolvesLambda (P : Measure Ω) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ lam : ℝ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (s : Sources Ω n m d N)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Prop where
  forward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.X i ω =
    stepSize T N • ((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω)
        + lam • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.φ i ω)
      + Mat.mulVec ((1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z i ω)
        + lam • gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.ψ i ω)
        (increment W i ω)
  backward : ∀ i : Fin N, ∀ᵐ ω ∂P, increment u.Y i ω =
    -(stepSize T N • ((1 - lam) • β₂ • Matrix.toEuclideanLin G (u.X i.castSucc ω)
        + lam • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)) + s.γ i ω))
      + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω
  initial : u.X 0 =ᵐ[P] ξ₀
  terminal : ∀ᵐ ω ∂P, u.Y (Fin.last N) ω =
    (1 - lam) • Matrix.toEuclideanLin G (u.X (Fin.last N) ω)
      + lam • gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))) + s.η ω

-- ### MVFBSDE.SolvesLambda.mk  (MVFBSDE/Scheme.lean:92)
structure SolvesLambda (P : Measure Ω) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)

-- ### MVFBSDE.stepSize  (MVFBSDE/Setting.lean:43)
/-- The step size `τ_N = T / N` of the uniform grid `π_N` of `[0, T]`. -/
def stepSize (T : ℝ) (N : ℕ) : ℝ := T / N

-- ### MVFBSDE.gridTime  (MVFBSDE/Setting.lean:46)
/-- The grid time `t_k = k τ_N` of the uniform grid `π_N` of `[0, T]`. -/
def gridTime (T : ℝ) (N : ℕ) (k : ℕ) : ℝ := k * stepSize T N

-- ### MVFBSDE.increment  (MVFBSDE/Setting.lean:49)
/-- The difference `ΔU_i = U_{i+1} - U_i` of a process `U` on the grid `t_0, …, t_N`,
for `i ∈ {0, …, N - 1}`. -/
def increment {N : ℕ} (U : Fin (N + 1) → Ω → E) (i : Fin N) : Ω → E :=
  fun ω => U i.succ ω - U i.castSucc ω

-- ### MVFBSDE.meanSq  (MVFBSDE/Setting.lean:57)
/-- The second moment `𝔼|U|²` of a random variable, as an element of `[0, ∞]`. -/
def meanSq (P : Measure Ω) (U : Ω → E) : ℝ≥0∞ := ∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P

-- ### MVFBSDE.MemL2At  (MVFBSDE/Setting.lean:60)
/-- `X ∈ L²(m; E)`: `X` is strongly measurable for the σ-algebra `m` and square integrable. -/
def MemL2At (P : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → E) : Prop :=
  StronglyMeasurable[m] X ∧ MemLp X 2 P

-- ### MVFBSDE.GridAdaptedL2  (MVFBSDE/Setting.lean:64)
/-- A process on the grid lies in `L²(𝓕_{t_i})` at every grid index `i`: it is adapted to the grid
σ-algebras and square integrable. The index type `Fin k` is `Fin (N + 1)` or `Fin N`. -/
def GridAdaptedL2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) {k : ℕ}
    (U : Fin k → Ω → E) : Prop :=
  ∀ i : Fin k, MemL2At P (𝓕 (gridTime T N i)) (U i)

-- ### MVFBSDE.Tuple  (MVFBSDE/SolutionSpace.lean:31)
/-- A 4-tuple `(X, Y, Z, M)` of processes on the grid `π_N`, with values in `ℝ^n`, `ℝ^m`,
`ℝ^{m×d}`, `ℝ^m`: `X, Y, M` indexed by `{0, …, N}` and `Z` by `{0, …, N - 1}`. -/
structure Tuple (Ω : Type*) (n m d N : ℕ) where
  /-- The forward component `X`. -/
  X : Fin (N + 1) → Ω → Vec n
  /-- The backward component `Y`. -/
  Y : Fin (N + 1) → Ω → Vec m
  /-- The control component `Z`. -/
  Z : Fin N → Ω → Mat m d
  /-- The orthogonal martingale component `M`. -/
  M : Fin (N + 1) → Ω → Vec m

-- ### MVFBSDE.Tuple.mk  (MVFBSDE/SolutionSpace.lean:33)
structure Tuple (Ω : Type*) (n m d N : ℕ) where

-- ### MVFBSDE.Tuple.X  (MVFBSDE/SolutionSpace.lean:35)
  X : Fin (N + 1) → Ω → Vec n

-- ### MVFBSDE.Tuple.Y  (MVFBSDE/SolutionSpace.lean:37)
  Y : Fin (N + 1) → Ω → Vec m

-- ### MVFBSDE.Tuple.Z  (MVFBSDE/SolutionSpace.lean:39)
  Z : Fin N → Ω → Mat m d

-- ### MVFBSDE.Tuple.M  (MVFBSDE/SolutionSpace.lean:41)
  M : Fin (N + 1) → Ω → Vec m

-- ### MVFBSDE.Tuple.Θ  (MVFBSDE/SolutionSpace.lean:47)
/-- The triple `Θ_i = (X_i, Y_i, Z_i)` at a grid index `i < N`. -/
def Θ (u : Tuple Ω n m d N) (i : Fin N) : Ω → Triple n m d :=
  fun ω => Triple.mk (u.X i.castSucc ω) (u.Y i.castSucc ω) (u.Z i ω)

-- ### MVFBSDE.Tuple.AEEq  (MVFBSDE/SolutionSpace.lean:59)
/-- Equality of tuples: the components agree `P`-almost surely at every grid index. -/
def AEEq (P : Measure Ω) (u v : Tuple Ω n m d N) : Prop :=
  (∀ i, u.X i =ᵐ[P] v.X i) ∧ (∀ i, u.Y i =ᵐ[P] v.Y i) ∧ (∀ i, u.Z i =ᵐ[P] v.Z i) ∧
    ∀ i, u.M i =ᵐ[P] v.M i

-- ### MVFBSDE.P2  (MVFBSDE/Wasserstein.lean:36)
/-- `𝒫₂(E)`: the probability measures on `E` with finite second moment `∫ |x|² dμ(x) < ∞`. -/
def P2 (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] : Set (Measure E) :=
  {μ | IsProbabilityMeasure μ ∧ ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ < ∞}

-- ### MVFBSDE.couplings  (MVFBSDE/Wasserstein.lean:40)
/-- The couplings `Π(μ, ν)` of two measures: the probability measures on `E × E` whose first
marginal is `μ` and whose second marginal is `ν`. -/
def couplings (μ ν : Measure E) : Set (Measure (E × E)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

-- ### MVFBSDE.wasserstein2  (MVFBSDE/Wasserstein.lean:45)
/-- The 2-Wasserstein distance `𝒲₂(μ, ν) = inf_{π ∈ Π(μ, ν)} (∫ |x - y|² dπ(x, y))^{1/2}`,
with values in `[0, ∞]`. -/
def wasserstein2 (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ π ∈ couplings μ ν, (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ)

-- ### MVFBSDE.law  (MVFBSDE/Wasserstein.lean:50)
/-- The law `ℙ_X` of a random variable `X : Ω → E` under `P`. -/
def law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → E) : Measure E := P.map X

-- ### MVFBSDE.InM2  (MVFBSDEContinuous/Equation.lean:39)
/-- The space `ℳ²(0, T)` of the paper (lines 806–808) for a process on `[0, T]`: `U_t` is
`𝓕_t`-measurable for every `t ∈ [0, T]`, `(ω, s) ↦ U_s(ω)` is measurable on `Ω × [0, T]`, and
`𝔼 ∫_0^T |U_s|² ds < ∞`. -/
structure InM2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (U : ℝ → Ω → E) : Prop where
  adapted : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[𝓕 t] (U t)
  measurable : Measurable fun p : Ω × ℝ => extendByZero T U p.2 p.1
  sq_integrable : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P < ∞

-- ### MVFBSDE.InM2.mk  (MVFBSDEContinuous/Equation.lean:42)
structure InM2 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (U : ℝ → Ω → E) : Prop where

-- ### MVFBSDE.tripleProcess  (MVFBSDEContinuous/Equation.lean:49)
/-- The triple `Θ_s = (X_s, Y_s, Z_s)` of three processes. -/
def tripleProcess (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) (s : ℝ)
    (ω : Ω) : Triple n m d :=
  Triple.mk (X s ω) (Y s ω) (Z s ω)

-- ### MVFBSDE.SolvesMVFBSDE  (MVFBSDEContinuous/Equation.lean:54)
/-- A solution of the MV-FBSDE (1.1) on `[0, T]` in the Brownian setting `S`, with initial value
`ξ₀` and generator `gen`: `X, Y ∈ ℳ²`, `Z` and `σ(·, Θ, ℙ_Θ)` are integrands of the Itô
integral on `[0, T]`, `b(·, Θ, ℙ_Θ)` and `f(·, Θ, ℙ_Θ)` are almost surely integrable on
`[0, T]`, and for every `t ∈ [0, T]`, almost surely,
`X_t = ξ₀ + ∫_0^t b(s, Θ_s, ℙ_{Θ_s}) ds + ∫_0^t σ(s, Θ_s, ℙ_{Θ_s}) dW_s` and
`Y_t = g(X_T, ℙ_{X_T}) + ∫_t^T f(s, Θ_s, ℙ_{Θ_s}) ds - (∫_0^T Z_s dW_s - ∫_0^t Z_s dW_s)`. -/
structure SolvesMVFBSDE (S : BrownianSetting P d) (T : ℝ) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    Prop where
  X_mem : InM2 P S.filtration T X
  Y_mem : InM2 P S.filtration T Y
  Z_mem : IsItoIntegrand P S.filtration T Z
  σ_mem : IsItoIntegrand P S.filtration T fun s ω =>
    gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))
  b_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  f_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  forward : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ₀ ω
    + (∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    + S.itoIntegral σ_mem t ω
  backward : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T))
    + (∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    - (S.itoIntegral Z_mem T ω - S.itoIntegral Z_mem t ω)

-- ### MVFBSDE.SolvesMVFBSDE.mk  (MVFBSDEContinuous/Equation.lean:60)
structure SolvesMVFBSDE (S : BrownianSetting P d) (T : ℝ) (ξ₀ : Ω → Vec n)

-- ### MVFBSDE.TimeRegularity  (MVFBSDEContinuous/Equation.lean:81)
/-- Assumption (H.2), time regularity, with the modulus `ρ : [0, ∞] → [0, ∞]` (the paper's
`ω̄`): `ρ` is
monotone, vanishes at `0` and is continuous at `0`, and outside one `P`-null set of `ω`, for all
`t, s ∈ [0, T]`, all states `θ` and all laws `μ ∈ 𝒫₂`,
`|φ(t, θ, μ) - φ(s, θ, μ)| ≤ ρ(|t - s|)` for `φ = b, σ, f`. -/
structure TimeRegularity (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d)
    (ρ : ℝ≥0∞ → ℝ≥0∞) : Prop where
  monotone : Monotone ρ
  map_zero : ρ 0 = 0
  continuousAt_zero : ContinuousAt ρ 0
  ae : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
    ∀ μ ∈ P2 (Triple n m d),
      ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|) ∧
      ‖gen.σ ω t θ μ - gen.σ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|) ∧
      ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)

-- ### MVFBSDE.TimeRegularity.mk  (MVFBSDEContinuous/Equation.lean:86)
structure TimeRegularity (P : Measure Ω) (T : ℝ) (gen : Generator Ω n m d)

-- ### MVFBSDE.zBar  (MVFBSDEContinuous/Error.lean:34)
/-- The `𝓕_{t_i}`-conditional time average `Z̄_i = τ_N⁻¹ 𝔼_i[∫_{t_i}^{t_{i+1}} Z_s ds]` of a
process `Z` over the `i`-th step of `π_N`, for `i < N`. -/
def zBar (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (Z : ℝ → Ω → Mat m d)
    (i : Fin N) (ω : Ω) : Mat m d :=
  (stepSize T N)⁻¹ • P[fun ω' => ∫ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), Z s ω'
    | 𝓕 (gridTime T N i)] ω

-- ### MVFBSDE.pathRegularity  (MVFBSDEContinuous/Error.lean:65)
/-- The path regularity `R_π(X, Y, Z)` (Section 4, lines 2553–2590) of processes on `[0, T]`:
`max_{i<N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t - X_{t_i}|² + 𝔼|Y_t - Y_{t_i}|²)
+ ∑_{i<N} 𝔼 ∫_{t_i}^{t_{i+1}} |Z_t - Z̄_i|² dt`. -/
def pathRegularity (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n)
    (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) : ℝ≥0∞ :=
  (⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
      meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
        + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω))
    + ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
        ‖Z t ω - zBar P 𝓕 T N Z i ω‖ₑ ^ 2 ∂volume ∂P

-- ### MVFBSDE.extendByZero  (MVFBSDEContinuous/Ito.lean:40)
/-- The process `H` on `[0, T]`, extended by zero to all times. -/
def extendByZero (T : ℝ) (H : ℝ → Ω → E) (s : ℝ) (ω : Ω) : E :=
  (Set.Icc 0 T).indicator (fun s => H s ω) s

-- ### MVFBSDE.IsItoIntegrand  (MVFBSDEContinuous/Ito.lean:44)
/-- An integrand of the Itô integral on `[0, T]` for the filtration `𝓕`: `(ω, s) ↦ H_s(ω)` is
measurable on `Ω × [0, T]`, for every `t ∈ [0, T]` its restriction to `Ω × [0, t]` is
`𝓕_t ⊗ 𝓑`-measurable (progressive measurability on `[0, T]`), and `𝔼 ∫_0^T |H_s|² ds < ∞`. -/
structure IsItoIntegrand (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (H : ℝ → Ω → E) :
    Prop where
  measurable : Measurable fun p : Ω × ℝ => extendByZero T H p.2 p.1
  progressive : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[(𝓕 t).prod inferInstance]
    fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => H s p.1) p.2
  sq_integrable : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖H s ω‖ₑ ^ 2 ∂volume ∂P < ∞

-- ### MVFBSDE.IsItoIntegrand.mk  (MVFBSDEContinuous/Ito.lean:47)
structure IsItoIntegrand (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (H : ℝ → Ω → E) :

-- ### MVFBSDE.BrownianSetting.itoIntegral  (MVFBSDEContinuous/Ito.lean:111)
/-- The Itô integral `∫_0^t H_s dW_s ∈ ℝ^k` of an integrand `H` with values in `ℝ^{k×d}` on
`[0, T]`, for the Brownian motion and the filtration of the setting: row `a` is
`∑_j ∫_0^t H^{aj}_s dW^j_s`, the integral of the extension of `H` by zero. -/
def itoIntegral {T : ℝ} {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P S.filtration T H) (t : ℝ) (ω : Ω) : Vec k :=
  WithLp.toLp 2 fun a => S.motion.stochasticIntegral S.filtration S.isBrownianFiltration
    (fun s ω j => extendByZero T H s ω (a, j)) (hH.measurable_entry a)
    (hH.progressive_entry a) (hH.lintegral_entry_lt_top a) t ω

-- ### MVFBSDE.PaperSpec.AprioriTimeErrorBound  (MVFBSDEContinuous/PaperSpec/AppendixA3.lean:25)
/-- The inequality of Lemma A.3 for a solution `(X, Y, Z)` of (1.1) and a 4-tuple
`u = (X^π, Y^π, Z^π, M^π)` on `π_N`, with `δX_i = X_{t_i} - X^π_i`, `δY_i = Y_{t_i} - Y^π_i`,
`δZ_i = Z̄_i - Z^π_i`: `α 𝔼|GδX_N|² + ∑_{i<N} 𝔼[β₂|GδX_i|² + β₁(|G^*δY_i|² + |G^*δZ_i|²)] τ_N` is
at most `∑_{i<N} 𝔼[ε₁(|δY_i|² + |δZ_i|²) + ε₂|δX_i|²] τ_N + C(ω̄(τ_N)² + R_π(X, Y, Z))
+ C τ_N^{1/2} (∑_{i<N} 𝔼[|δX_i|² + |δY_i|² + |δZ_i|²] τ_N + 𝔼|M^π_N|²)`. -/
def AprioriTimeErrorBound {Ω : Type} [MeasurableSpace Ω] {n m d : ℕ} (P : Measure Ω)
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (α β₁ β₂ ε₁ ε₂ C : ℝ) (ρ : ℝ≥0∞ → ℝ≥0∞) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (Z : ℝ → Ω → Mat m d) (u : Tuple Ω n m d N) : Prop :=
  let τ := stepSize T N
  -- `x ↦ G x`, `y ↦ G^* y` and `z ↦ G^* z`
  let Gx : Vec n → Vec m := Matrix.toEuclideanLin G
  let Gty : Vec m → Vec n := Matrix.toEuclideanLin G.transpose
  let Gtz : Mat m d → Mat n d := Mat.leftMul G.transpose
  let δX : Fin (N + 1) → Ω → Vec n := fun i ω => X (gridTime T N i) ω - u.X i ω
  let δY : Fin (N + 1) → Ω → Vec m := fun i ω => Y (gridTime T N i) ω - u.Y i ω
  let δZ : Fin N → Ω → Mat m d := fun i ω => zBar P 𝓕 T N Z i ω - u.Z i ω
  ENNReal.ofReal α * meanSq P (fun ω => Gx (δX (Fin.last N) ω))
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Gx (δX i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Gty (δY i.castSucc ω)‖ₑ ^ 2 + ‖Gtz (δZ i ω)‖ₑ ^ 2) ∂P)
        * ENNReal.ofReal τ
    ≤ ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal ε₁ * (‖δY i.castSucc ω‖ₑ ^ 2 + ‖δZ i ω‖ₑ ^ 2)
          + ENNReal.ofReal ε₂ * ‖δX i.castSucc ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal τ
      + ENNReal.ofReal C * (ρ (ENNReal.ofReal τ) ^ 2 + pathRegularity P 𝓕 T N X Y Z)
      + ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt τ)
        * (∑ i : Fin N, (∫⁻ ω, ‖δX i.castSucc ω‖ₑ ^ 2 + ‖δY i.castSucc ω‖ₑ ^ 2
              + ‖δZ i ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal τ
          + meanSq P (u.M (Fin.last N)))

-- ### MVFBSDE.BrownianSetting  (MVFBSDEContinuous/Setting.lean:60)
/-- The setting of Section 4: a `d`-dimensional Brownian motion and an initial σ-algebra `𝓕₀`
independent of it. -/
structure BrownianSetting (d : ℕ) where
  /-- The Brownian motion `W = (W^1, …, W^d)`. -/
  motion : MultidimBrownianMotion P d
  /-- The initial σ-algebra `𝓕₀`. -/
  initial : MeasurableSpace Ω
  initial_le : initial ≤ m0
  /-- `𝓕₀` is independent of `σ(W) = σ(W^k_t : k ≤ d, t ∈ ℝ)`. -/
  indep_initial : @Indep Ω initial
    (⨆ k, @sigmaBrownian Ω m0 P hP (@MultidimBrownianMotion.W Ω m0 P hP d motion k)) m0 P

-- ### MVFBSDE.BrownianSetting.mk  (MVFBSDEContinuous/Setting.lean:62)
structure BrownianSetting (d : ℕ) where

-- ### MVFBSDE.BrownianSetting.motion  (MVFBSDEContinuous/Setting.lean:64)
  motion : MultidimBrownianMotion P d

-- ### MVFBSDE.BrownianSetting.initial  (MVFBSDEContinuous/Setting.lean:66)
  initial : MeasurableSpace Ω

-- ### MVFBSDE.BrownianSetting.rawFiltration  (MVFBSDEContinuous/Setting.lean:84)
/-- The filtration `t ↦ 𝓕₀ ⊔ σ(W_s : s ≤ t)` before augmentation. -/
def rawFiltration : Filtration ℝ m0 where
  seq t := S.initial ⊔ S.motion.naturalFiltration t
  mono' _ _ hst := sup_le_sup_left (S.motion.naturalFiltration.mono hst) _
  le' t := sup_le S.initial_le (S.motion.naturalFiltration.le t)

-- ### MVFBSDE.BrownianSetting.filtration  (MVFBSDEContinuous/Setting.lean:90)
/-- The filtration `𝔽` of Section 4: the augmentation by the `P`-null sets of the
right-continuous filtration `t ↦ ⋂_{u > t} (𝓕₀ ⊔ σ(W_s : s ≤ u))`. -/
def filtration : Filtration ℝ m0 := augFiltration S.rawFiltration.rightCont P

-- ### MVFBSDE.BrownianSetting.W  (MVFBSDEContinuous/Setting.lean:98)
/-- The Brownian motion at time `t`, a random vector in `ℝ^d`. -/
def W (t : ℝ) (ω : Ω) : Vec d := WithLp.toLp 2 fun k => (S.motion.W k).W t ω

-- ### MVFBSDE.BrownianSetting.gridW  (MVFBSDEContinuous/Setting.lean:103)
/-- The values `W_{t_0}, …, W_{t_N}` of the Brownian motion on the grid `π_N`. -/
def gridW (T : ℝ) (N : ℕ) (i : Fin (N + 1)) : Ω → Vec d := S.W (gridTime T N i)

