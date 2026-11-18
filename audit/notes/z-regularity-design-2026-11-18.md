# Design note: deriving `CellRegularity`-type estimates for the Brownian control process

Scope: issue #7 (follow-up). This is a read-only design study. No library file was edited,
`lake` was not run, and nothing in this note has been compiled.

Notation. `π_N` is the uniform grid on `[0, T]` with `t_i = iτ`, `τ = T/N`. For a filtration `ℱ`,
`Z̄_i = τ⁻¹ E[∫_{t_i}^{t_{i+1}} Z_s ds | ℱ_{t_i}]`, and

    E_N(Z) := Σ_{i<N} E ∫_{t_i}^{t_{i+1}} |Z_t − Z̄_i|² dt          (the cell-projection error).

Two facts are used throughout:

* **Optimality.** `Z̄_i` is the `L²(dt⊗P)` projection onto the `ℱ_{t_i}`-measurable processes that
  are constant on the cell. So `E_N(Z) ≤ Σ_i E∫_cell |Z_t − η_i|²` for every
  `η_i ∈ L²(ℱ_{t_i})`. In particular `E_N(Z) ≤ Σ_i E∫_cell |Z_t − Z_{t_i}|²`.
* **Pythagoras.** `E∫_cell |Z − Z̄_i|² = E∫_cell |Z|² − τ E|Z̄_i|²`.

---

## A. The source theorem, exactly

Source: Reisinger, Stockinger and Zhang, *Path regularity of coupled McKean–Vlasov FBSDEs*,
arXiv:2011.06664. Only v1 (12 Nov 2020) exists; I read that text.

### A.1 Setting

* **Filtration.** `(Ω, 𝓕, P)` is complete and carries a d-dimensional Brownian motion `W`. `𝔽` is
  the natural filtration of `W`, augmented, with an independent σ-algebra `𝓕_0` adjoined.
  `ξ_0 ∈ L²(𝓕_0; ℝⁿ)`.
* **Equation (1.1).**
  `dX = b(t, X, Y, P_{(X,Y,Z)}) dt + σ(t, X, Y, P_{(X,Y,Z)}) dW`, with `X_0 = ξ_0`.
  `dY = −f(t, X, Y, Z, P_{(X,Y,Z)}) dt + Z dW`, with `Y_T = g(X_T, P_{X_T})`.
  The coefficients b and σ do not take `z` as an argument. They may depend on the law of the
  whole triple, including the law of `Z`.
* **Dimensions.** n, m, d are arbitrary. `Z` takes values in `ℝ^{m×d}`.
* **Coefficients: deterministic.** b, σ, f, g are measurable functions of
  `(t, x, y[, z], μ)`. There is no ω-dependence anywhere.
* **(H.1)(1).** For each t, the maps `b(t,·)`, `σ(t,·)`, `f(t,·)` and `g` are L-Lipschitz in all
  variables, with `W_2` on the law argument. Nothing is assumed in t.
* **(H.1)(2).** `‖b(·,0,0,δ_0)‖_{L²(0,T)} + ‖f(·,0,0,0,δ_0)‖_{L²(0,T)} + |g(0,δ_0)| ≤ K`. In
  addition, `sup_{μ ∈ P_2(ℝ^{m×d})} ‖σ(·, 0, 0, δ_{0} × μ)‖_{L^∞(0,T)} ≤ K`. So σ at the origin is
  bounded in time, uniformly in the Z-marginal of the law.
* **Decoupling field (hypothesis (1) of Theorem 2.1).** There is a measurable
  `v : [0,T] × ℝⁿ → ℝᵐ`, `L_v`-Lipschitz in x uniformly in t, such that `P(∀t, Y_t = v(t, X_t)) = 1`.
  No time regularity of v is assumed. The field v depends on the law of `ξ_0`.
* **Moment hypothesis (2) of Theorem 2.1.** `‖X‖_{S²} + ‖Y‖_{S²} + ‖Z‖_{H²} ≤ M(1 + ‖ξ_0‖_{L²})`.
  For one fixed solution this is no restriction, since M can be chosen. It only fixes how the
  constants depend on `ξ_0`.

### A.2 Conclusions of Theorem 2.1

1. `|Z_t| ≤ C |σ(t, X_t, Y_t, P_{Θ_t})|` holds dP⊗dt-a.e. Hence, for p ≥ 2,
   `‖X‖_{S^p} + ‖Y‖_{S^p} + ‖Z‖_{S^p} ≤ C_p (1 + ‖ξ_0‖_{L^p})`. With p = 2 this gives
   `ess sup_t E|Z_t|² < ∞` (deliverable 1). Note that `S^p` refers to a version of Z.
2. `‖sup_{s≤r≤t} |X_r − X_s|‖_p + (the same for Y) ≤ C_p (1 + ‖ξ_0‖_p) |t − s|^{1/2}`.
3. This item has two extra hypotheses:
   * σ depends on the law only through its `(X,Y)`-marginal;
   * **(2.1)**: `|σ(s,x,y,η) − σ(t,x,y,η)| ≤ C_σ (1 + |x| + |y| + ‖π_{12}♯η‖_2) |s − t|^{1/2}`.
     This is ½-Hölder in time with linear growth. b and f need no time regularity at all.

   Under these, for every p ≥ 2, every ε > 0 and every partition π:
   `(Σ_i E[(∫_cell |Z_r − Z_{t_i}|² dr)^{p/2}] + the same with Z_{t_{i+1}})^{1/p}
       ≤ C_{p,ε} (1 + ‖ξ_0‖_{L^{p+ε}}) |π|^{1/2}`.

   **The case p = 2.** This reads `Σ_i E∫_cell |Z − Z_{t_i}|² ≤ C (1 + ‖ξ_0‖_{L^{2+ε}})² |π|`. By
   optimality it implies deliverable 2. The bound needs `ξ_0 ∈ L^{2+ε}`, not merely L²: the ε
   comes from a Hölder step, Remark 2.2.

### A.3 Proposition 2.2, Corollary 2.3, Corollary 2.4

* **Proposition 2.2.** Assume that for every t and every `ξ ∈ L²(𝓕_t)` the equation on `[t, T]`
  with `X_t = ξ` is uniquely solvable in `S² × S² × H²`, and that
  `‖Y_t^{t,ξ} − Y_t^{t,ξ'}‖_{L²} ≤ L̄ ‖ξ − ξ'‖_{L²}`. Then the solution from `ξ_0` exists, is unique,
  and has an L̄-Lipschitz decoupling field. The proof is not written out; it is said to follow
  Carmona–Delarue 2015, Proposition 5.7.
* **Corollary 2.3.** Suppose σ is `L_{σz}`-Lipschitz in `P_Z` and `‖g(X,P_X) − g(X',P_{X'})‖_2 ≤ L_g ‖X − X'‖_2`,
  with `L_{σz} L_g < 1`. For T small, Theorem 2.1 items (1)–(3) hold. If the forward equation reads
  only X and `(P_{X_t})`, they hold for every T. The proof is "omitted", by extension of
  Zhang 2017, Theorem 8.2.1.
* **Corollary 2.4 (monotonicity).** Suppose there are α_1, β_1, β_2, L_φ ≥ 0, a matrix G and
  functions φ_1, φ_2 such that
  `E⟨Δb, G*ΔY⟩ + E⟨Δσ, G*ΔZ⟩ + E⟨−Δf, GΔX⟩ ≤ −β_1 φ_1(X_1,X_2) − β_2 φ_2(t, Θ_1, Θ_2)` and
  `E⟨Δg, GΔX⟩ ≥ α_1 φ_1`. Suppose in addition one of:
  * (2.3): β_2 > 0 and `‖Δ(b,σ)‖²_2 ≤ L_φ (‖ΔX‖² + φ_2)`;
  * (2.4): α_1, β_1 > 0 and `‖Δ_x f‖² + ‖Δg‖² ≤ L_φ φ_1`.

  Then the solution exists, is unique, and satisfies items (1)–(3).
  * **Proof route.** Appendix A gives a stability estimate (Lemma A.1, from Itô's formula on
    `⟨ΔY, GΔX⟩`), then the continuation method in λ, then stability in `ξ_0`. The appendix proves
    only the initial time 0; for other times it says "similar arguments apply". This feeds
    Proposition 2.2.
  * **G-monotonicity** (Remark 2.4) is the case `φ_1 = ‖GΔX‖²`, `φ_2 = ‖G*ΔY‖² + ‖G*ΔZ‖²`.
  * **Item (3) still needs its extra assumption.** The corollaries say "satisfying items
    (1)–(3)", but item (3) holds only under the σ-assumptions of Theorem 2.1(3).
  * **Reconciling with the downstream (H.1)(1).** The downstream monotonicity puts β_1 on the
    (Y,Z) terms and β_2 on X. That is the source's β_2 and β_1 swapped. With that renaming, the
    downstream rank and sign conditions imply one of (2.3) or (2.4):
    * m < n: β_1 > 0 and `G*` is injective, so (2.3).
    * n < m: α > 0, β_2 > 0 and G is injective, so (2.4).
    * m = n: G is invertible, and either β_1 > 0, or α, β_2 > 0.

    This holds when the coefficients are deterministic and b, σ are free of z. So the
    decoupling-field part is not an over-claim for deterministic coefficients. It does rest on
    the proof the source omits for general initial times.

### A.4 Proof route of Theorem 2.1, step by step

1. **Freeze the law and the decoupling field.**
   `b̃(t,x) = b(t, x, v(t,x), P_{Θ_t})`, `σ̃(t,x) = σ(t, x, v(t,x), P_{Θ_t})`,
   `f̃(t,x,y,z) = f(t,x,y,z,P_{Θ_t})`, `g̃(x) = g(x, P_{X_T})`.
   Then `(X, Y, Z)` solves a *decoupled, deterministic-coefficient* FBSDE (3.1).
   * Lemma 3.1: these coefficients are Lipschitz in space, uniformly in t, but only
     measurable in t. `b̃(·,0)` and `f̃(·,0)` are in L², and `σ̃(·,0)` is in L^∞. The proof uses
     measurability of `t ↦ P_{Θ_t}` and the bound `sup_t |v(t,0)| ≤ ‖Y‖_{S²} + L_v ‖X‖_{S²}`.
2. **Malliavin differentiability of X** (Proposition 3.2). `X_t ∈ D^{1,2}` with
   `D_s X_t = σ̃(s, X_s) + ∫_s^t ∂b̃ D_sX dr + Σ_k ∫_s^t ∂σ̃^{(k)} D_sX dW^k`. Here `∂b̃` and `∂σ̃` are
   bounded progressive processes: weak derivatives along the path, from Nualart's Lipschitz chain
   rule, Nualart Theorem 2.2.1 extended to random `ξ_0` and coefficients irregular in t.
3. **Malliavin differentiability of Y and Z** (Proposition 3.3).
   * Mollify `f̃, g̃` in space and use El Karoui–Peng–Quenez Proposition 5.3 for the smooth
     BSDE, with the uniform bound (3.6).
   * Nualart Lemma 1.2.3 (weak closedness of D) gives `Y_t ∈ D^{1,2}`. For Z, apply it to
     `M = ∫ Z dW` and use Nualart Lemma 1.3.4.
   * The result is the linear BSDE (3.5) for `D_sY` with bounded random coefficients
     `∂f̃, ∂g̃` (weak limits), and **`D_tY_t = Z_t`** dP⊗dt-a.e.
4. **"Partial" variation processes** (3.7). `∂X` solves the linear SDE with the same bounded
   coefficients and `∂X_0 = I`. `(∂Y, ∂Z)` solve the linear BSDE.
   * Proposition 3.4: `‖∂X‖_{S^p} + ‖∂Y‖_{S^p} + ‖∂Z‖_{H^p} ≤ C_p`. `∂X_t` is invertible; its
     inverse solves a linear SDE, found by Itô's product formula. Moreover
     `‖∂X^{-1}‖_{S^p} ≤ C_p` and `‖∂X_t^{-1} − ∂X_s^{-1}‖_p ≤ C_p |t−s|^{1/2}`.
   * Uniqueness for linear FBSDEs gives `D_sX_t = ∂X_t ∂X_s^{-1} σ̃(s,X_s)` and
     `D_sY_t = ∂Y_t ∂X_s^{-1} σ̃(s,X_s)`.
   * Hence **`Z_t = ∂Y_t ∂X_t^{-1} σ̃(t,X_t) = ∂v(t) σ̃(t,X_t)`**. Here `∂v` is bounded by `L_v`:
     a weak limit of `∇(v * ρ_ε)(t, X_t)`, from the chain rule `D_sY_t = ∂v(t) D_sX_t`.
5. **Item (1)** follows from `|Z| ≤ L_v |σ̃|` and the S^p bounds of the decoupled system.
   **Item (2)** follows from the equations, BDG and Hölder.
6. **Item (3).**
   * (2.1) and item (2) give `‖σ̃(s,X_s) − σ̃(t,X_t)‖_p ≤ C |s−t|^{1/2}`. This is the only place
     where the time regularity of σ enters. Because σ̃ is only measurable in t, mollifying the
     coefficients (the Zhang 2004 route) cannot be used here; the source says so explicitly.
   * Split `Z_r − Z_{t_i} = I_1 + I_2 + I_3` with
     `I_1 = ∂Y_r (∂X_r^{-1} − ∂X_{t_i}^{-1}) σ̃_r`,
     `I_2 = ∂Y_r ∂X_{t_i}^{-1} (σ̃_r − σ̃_{t_i})` and
     `I_3 = (∂Y_r − ∂Y_{t_i}) ∂X_{t_i}^{-1} σ̃_{t_i}`.
   * `I_2` is bounded by Hölder's inequality (hence the `L^{p+ε}` norm of ξ_0) and (3.9).
   * `I_1` and `I_3` follow Lionnet–dos Reis–Szpruch 2015, Theorem 3.5(iii).
     * `∂Y` is an Itô process with H^p-bounded drift and diffusion, so
       `Σ_i ∫_cell E|∂Y_r − ∂Y_{t_i}|² ≤ C|π|`.
     * `∂X^{-1}` is ½-Hölder in L^p.

So the time regularity of Z comes from the factorisation **Z = (an Itô process with integrable
characteristics) × (a ½-Hölder-in-L^p process)**. The Malliavin calculus is used only to
*prove* that factorisation when the coefficients are not differentiable.

### A.5 Why mere L² does not suffice

* **Deliverable 1 can fail.** For `ξ = 1_{W_T > 0}`, `Z_t = φ_{T−t}(W_t)` (Gaussian density), so
  `E|Z_t|² ~ c (T−t)^{−1/2}`, which is unbounded.
* **Deliverable 2 can fail.** For the same ξ, `E_N(Z) ≍ τ^{1/2}` (Geiss–Geiss–Gobet 2012,
  ledger "Retired #10").
* **Lipschitz data alone is not enough** for deliverable 2 either. Section D gives an α-Hölder σ
  with deterministic `Z` and `E_N(Z) ≍ τ^{2α}`.

---

## B. What the library has (levystochcalc, read 2026-11-18)

| Need | Present? | Where / what exactly |
|---|---|---|
| Malliavin derivative, D^{1,2}, chain rule, `D∫ = ...` | **No** | The word occurs only in docstrings of `BSDEJ/CellRegularity.lean` and `BSDEJ/PathRegularity.lean`. |
| Wiener chaos | Degree-n Hermite elements of **one Brownian step** | `Brownian/ChaosStep.lean` (`E[H_nH_m]` for one increment), and the `Driver/JointChaos*` files used to prove the PRP. No chaos expansion, no number operator, no D. |
| Clark–Ocone | **No** | |
| Martingale representation | Yes | `MultidimBrownianMotion.exists_vectorIntegral_augFiltration` (`Brownian/PRPMultidimAssembly.lean`): a mean-zero `L²(augFiltration W.naturalFiltration P T)` variable is a sum of coordinate Itô integrals. The joint (Lévy) form is `Driver/JointPRP.lean`, `exists_jointIntegral_augFiltration`, and its process form is `Driver/JointPRPProcess.lean`. It is not needed by the recommended route. |
| BSDE existence and uniqueness | Yes, **deterministic generator only** | `BSDEJ.Solves.exists_unique_solvesBSDEJ`. The generator is `f : ℝ → ℝ → (Fin d → ℝ) → (E → ℝ) → ℝ`, a function of `(t, y, z, u)` that is constant in ω and does not read a forward process; Y is scalar; the filtration is `augJoint D`. **No random or progressive generator**, so `f(t, X_t, y, z)` and linear BSDEs with random coefficients are not covered. |
| BSDE a-priori estimates | Only the backward weighted second-moment inequality used by the Picard contraction | `Ito/SecondMomentBackward.lean`, `BSDEJ/PicardContraction*.lean`. No stability-in-data estimate stated as such. |
| SDEs | Deterministic coefficients `μ(t,x)`, `σ(t,x)`, `γ(t,x,e)`, deterministic `x₀` | `Ito/Setting.lean` (`JumpDiffusionCoeffs`, `JumpDiffusion`), `JumpDiffusion.exists_unique`, and `LevyDriver.exists_isItoLevyProcess_augJoint`. No random initial value, no random or progressive coefficients, no linear matrix SDE, no flow `X^{t,x}`, no Markov property, no derivative in x₀. |
| Itô formula | Several | `IsVectorItoVersion.itoFormula` (`Brownian/VectorItoFormula.lean`): vector Itô processes with *random adapted* integrands and a *bounded* drift, for a time-independent C² f with bounded f', f''. `itoLevyFormula_general(_c12)` (`Ito/ItoLevyFormulaGeneral*.lean`): `u ∈ C^{1,2}` along a `JumpDiffusion`. The product rule is `Driver/ProductRule.lean`. The bounded-derivative requirement means the product `x·y` (needed for `∂X ∂X⁻¹ = I`) requires localisation. |
| BDG | p = 2 only | `Martingale/BDGTwo.lean`. |
| Difference quotients of Y vs W | **Yes, the key one** | `Driver/CellConditionalIsometry.lean`, `condExp_brownian_cell_mul_increment`: for any `ℱ` that is a Brownian filtration for every coordinate, `E[(∫_a^b H dW^i)(W^i_b − W^i_a) | ℱ_a] = E[∫_{(a,b]} H ds | ℱ_a]`. The cross-coordinate zero is `condExp_brownian_cell_mul_brownian_increment_eq_zero`. This is the exact identity `τ Z̄_i = E[ΔM_i ΔW_i | ℱ_{t_i}]`. |
| Cell isometries, orthogonality | Yes | `Brownian/ItoCellIsometry.lean`, `Driver/CellOrthogonality.lean`. |
| Density of adapted simple processes | Yes, any filtration, any `T > 0` | `adaptedSimple_dense_L2_brownian` (`Brownian/ItoDensityUnbounded.lean`). It is the engine for the qualitative convergence `E_N(Z) → 0`. |
| Cell averages | Yes | `condCellAverage_Z/U` (`BSDEJ/CellRegularity.lean`, tied to `augJoint D`); `condCellAverage_Z_of_deterministic`; pathwise `cellTimeAverage_Z/U` (`BSDEJ/PathRegularity.lean`); deterministic Lipschitz rate `energy_sub_cellTimeAverage_le_of_lipschitz` (`BSDEJ/CellAverageRate.lean`). |
| `CellRegularity` | A predicate, carried as a hypothesis | Inhabited only by `examples/NonvacuityBSDEJCellRegularity.lean` (deterministic Z, U = 0). In the library it is consumed by no theorem (it is referenced only in docstrings); the dissertation consumes it. |
| Gaussian tools | Via Mathlib at the pin | `HasGaussianLaw.indepFun_of_covariance_eq_zero` and friends (`Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean`). The library bridge has `BrownianMotion.isGaussianProcess`, `hasIndepIncrements` and `hasLaw_eval` (`Brownian/MathlibBridge.lean`). Rademacher: `Mathlib/Analysis/Calculus/Rademacher.lean`. Not in the library: no freezing lemma (`E[Φ(V,S)|𝒢] = E Φ(v,S)|_{v=V}`). |

**Summary.** Every *cell-level* identity the elementary route needs is there:

* the conditional isometry against `ΔW`;
* orthogonality of increments to the past;
* density of adapted simple processes.

Every *derivative-level* object the literature route needs is missing:

* Malliavin D;
* variation processes;
* random-coefficient SDEs and BSDEs;
* matrix inverses of SDE solutions;
* BDG for p > 2;
* Markov flows.

---

## C. Candidate routes

### Shared core (needed by every route; ≈ 750–1250 lines, no new infrastructure)

* **C0. Filtration-general cell average.**
  `condCellAvg ℱ τ Z i := fun ω k => τ⁻¹ * P[∫_{Icc (iτ) ((i+1)τ)} Z s · k | ℱ (iτ)] ω`, with
  `condCellAverage_Z D τ Z i = condCellAvg (augJoint D) τ Z i` by `rfl`.
  `cellProjError ℱ P T N Z` is the left-hand side of `CellRegularity.rate_Z`.
  100–150 lines. The existing names stay, so the import contract is unaffected
  (`CellRegularity` is not pinned).
* **C1. Projection API.** For `η_i` that is `ℱ_{t_i}`-strongly-measurable and L²:
  * optimality: `cellProjError ≤ Σ E∫_cell ‖Z − η_i‖²`;
  * Pythagoras: `E∫_cell‖Z − Z̄_i‖² = E∫_cell‖Z‖² − τE‖Z̄_i‖²`;
  * contraction: `τE‖Z̄_i‖² ≤ E∫_cell ‖Z‖²`.

  Coordinatewise, using conditional Jensen and Cauchy–Schwarz in time. 200–300 lines.
* **C2. Qualitative convergence (the ledger's "W1").** For progressive `Z ∈ H²` and any
  filtration, `cellProjError ℱ P T N Z → 0` as N → ∞.
  * Take an adapted simple `H` from `adaptedSimple_dense_L2_brownian` with `‖Z − H‖ < ε`.
  * `H` is exactly cell-projected on every cell of `π_N` that contains no partition point of
    `H` in its interior. There are at most `#partition(H)` bad cells, each contributing at most
    `4 τ Σ_j E|ξ_j|²`.
  * Combine with the contraction C1.

  350–600 lines.
* **C3. Lower semicontinuity.** If `E‖Z̄_i^{(N)}‖² ≤ B` for all N and i, then
  `E‖Z_t‖² ≤ B` for a.e. t ∈ [0, T].
  * For the measurable set `A = {t : E‖Z_t‖² > B}`, C2 and step-process convergence give
    `∫_A E‖Z‖² = lim ∫_A E‖Z̄^{(N)}‖² ≤ B|A|`.
  * Hence `|A| = 0`.

  100–200 lines.

### (R1) Full Malliavin route, as in the source

Statement reached: Theorem 2.1 (1), (3) for p = 2, for the decoupled-by-v system (3.1) with
deterministic coefficients Lipschitz in space and measurable in t, given a Lipschitz decoupling
field. Downstream would still have to supply the decoupling field (Proposition 2.2 and
Corollary 2.4) and the S² bounds.

New infrastructure:

| Item | Size |
|---|---|
| Malliavin derivative on Wiener space over a general `T`: smooth cylindrical functionals, closability via Gaussian integration by parts, `D^{1,2}` as completion, Nualart Lemma 1.2.3 (weak closedness), Lipschitz chain rule Prop. 1.2.4 (bounded random G), commutation `D_s∫u dW = u_s + ∫D_s u dW`, `D_s∫u dr`, Lemma 1.3.4; and compatibility with the augmented filtration with an independent `𝓕_0` (D in the W-variable only) | XL, 5–10k lines |
| SDEs with random `ξ_0` and coefficients measurable in t | M, 0.8–1.5k |
| Linear matrix SDEs with bounded random coefficients | M |
| Malliavin differentiability of SDE solutions | L, 2–3k |
| BSDEs with a random progressive Lipschitz generator (retype or duplicate the 12 Picard files), with stability in the data | L, 2–4k |
| Malliavin differentiability of BSDE solutions, `D_tY_t = Z_t` | L–XL, 2–4k |
| `∂X^{-1}` via the Itô product (localised, since the vector Itô formula needs bounded derivatives) | M, 0.8–1.5k |
| S^p and BDG for p > 2 (the p = 2 conclusion still uses `2q`-moments of `∂Y` and `∂X⁻¹` in Hölder) | L, 1–2k |
| The `∂v` weak limit | M |
| Final estimates (Lionnet et al. Theorem 3.5(iii)) | M, 0.8–1.2k |

Total **15k–30k lines**. Months of work. It is the only literature route that reaches the coupled
McKean–Vlasov case, where σ̃ is measurable in t.

### (R2) Representation route without Malliavin

**(R2a) Deliverable 1 from a Lipschitz decoupling field — elementary and general.**

Take a solution of `Y_a = Y_b + ∫_a^b F_s ds − ∫_a^b Z dW` for any progressive `F` with
`E∫_0^T|F|² ≤ K_F`. No structure of F is used: F may be `f(s, X_s, Y_s, Z_s, law)` with random
coefficients. The filtration ℱ is any Brownian filtration.

Assume:
* `Y_t = u(t, X_t)` a.s. for t ∈ [0, T], with `u(t,·)` L-Lipschitz and u deterministic;
* `X_t` is `ℱ_t`-measurable and in L²;
* `E|X_b − X_a|² ≤ K(b − a)`.

Proof:
1. **The cell identity** (library) gives
   `τ Z̄_i^k = E[(Y_{t_{i+1}} − Y_{t_i} + ∫_cell F) ΔW_i^k | ℱ_{t_i}]`.
2. **Split** `ΔY_i = [u(t_{i+1}, X_{t_{i+1}}) − u(t_{i+1}, X_{t_i})] + [u(t_{i+1}, X_{t_i}) − u(t_i, X_{t_i})]`.
   The second bracket is `ℱ_{t_i}`-measurable, so it is orthogonal to `ΔW` conditionally. The
   first is bounded by `L|ΔX_i|`.
3. **Duality bound.** `E|E[DΔW^k|ℱ_{t_i}]|² ≤ τ E D²`: test against
   `η = E[DΔW^k|ℱ_{t_i}]`, truncated, and use the independence of `ΔW` from `ℱ_{t_i}`.
4. **Conclusion.**
   `E|Z̄_i^k|² ≤ 2τ⁻²(τ L² E|ΔX_i|² + τ·τ E∫_cell|F|²) ≤ 2(L²K + K_F)`, uniformly in N and i.
   With C3, `E‖Z_t‖² ≤ 2d(L²K + K_F)` for a.e. t.

Size 400–650 lines on top of the core.

This is weaker than the source's `|Z| ≤ C|σ|`, but it needs neither deterministic coefficients
nor any time regularity. The structure sits entirely in the hypothesis that u is a deterministic
Lipschitz field.

**(R2b) Deliverable 2 by difference quotients: not elementary in general.**

1. **Exact reduction (true and cheap).** Since `ΔM_i = ∫_cell Z dW` has zero conditional mean,
   `E_N(Z) = Σ_i inf_η E|ΔM_i − ηΔW_i|²`. Splitting `ΔM_i = (ΔY_i − E[ΔY_i|ℱ_{t_i}]) + (∫_cell F − E[∫_cell F|ℱ_{t_i}])`,
   the second part costs at most `2τ E∫_0^T|F|² = O(τ)`. So
   `E_N(Z) ≤ 2 Σ_i inf_η E|u(t_{i+1}, X_{t_{i+1}}) − E[·|ℱ_{t_i}] − ηΔW_i|² + 2τ K_F`.

   The rate is therefore a property of `(u, X)` alone. The conditional-projection form is
   genuinely easier than the `Z_t − Z_{t_i}` form: no version of Z is needed, and the driver
   costs O(τ) for free.
2. **But the per-cell bound from Lipschitz u alone is only O(τ).** For `φ(w) = |w|`,
   `inf_η E|φ(G) − Eφ(G) − ηG|² ≍ τ` for `G ~ N(0, τ)`. Summing over N cells gives O(1), not O(τ).
   * First order needs a *global telescoping* across cells.
   * Equivalently, it needs second-derivative bounds of `u(t,·)` in `L²(law X_t)` of order
     `(T−t)^{-1/2}`, which is PDE regularity.
   * Or it needs the martingale-type structure of `∇u(t,X_t)` (`= ∂Y ∂X⁻¹`), which is the
     variational or Malliavin structure.

   I found no derivative-free argument for state-dependent σ or for drivers depending on
   `(y, z)`. **The answer to the question in C is no** for the general decoupled Markovian case.

**(R2c) Zhang (2004) style.** Mollify the coefficients; for C^1 data, `Z_t = ∇Y_t (∇X_t)^{-1} σ(t, X_t)`;
uniform-in-ε estimates; then L² stability. The required machinery:

* differentiability of the SDE flow in L² with respect to the initial condition (first variation
  `∇X`, a linear SDE with random bounded coefficients);
* its inverse (Itô product, localisation);
* the derivative BSDE `∇Y` (random-coefficient linear BSDE);
* S² and S^p a-priori estimates;
* stability of FBSDEs in their coefficients;
* the identification `Z = ∇Y ∇X⁻¹ σ`. This needs either Malliavin calculus (back to R1) or a
  classical `C^{1,2}` decoupling field with the Itô formula. The latter means differentiating the
  flow twice, with C³_b coefficients (Pardoux–Peng 1992).

Size 12k–25k lines. It is **not** applicable to the coupled McKean–Vlasov case, because σ̃ is
only measurable in t and the uniform-in-ε ½-Hölder property of `σ̃^ε(t, X^ε_t)` fails (source,
end of Section 3). It is not materially cheaper than R1.

**(R2d) A derivative-free martingale lemma (reusable).** Suppose `Z = M + A` with:
* M a square-integrable `ℱ`-martingale on [0, T];
* A adapted with `E|A_t − A_s|² ≤ K|t − s|`.

Then `E_N(Z) ≤ (2 E|M_T|² + K T) τ`.

Proof: by optimality with `η_i = M_{t_i} + A_{t_i}`,
`E|M_t − M_{t_i}|² = E|M_t|² − E|M_{t_i}|²`, and the integral over a cell is at most
`τ(E|M_{t_{i+1}}|² − E|M_{t_i}|²)`. Sum telescopically.

Size 300–450 lines. This is the abstract form of the source's final step in the special case
where the Itô factor is a martingale and the second factor is deterministic.

### (R3) The narrowest honest class with a complete elementary proof

**Theorem B (Gaussian terminal, deterministic driver).**

Data:
* W d-dim, ℱ a Brownian filtration;
* `ξ_0` is `ℱ_0`-measurable and in L² (n-dim);
* σ a constant n×d matrix, `c ∈ ℝⁿ`;
* g L-Lipschitz, h ∈ L¹(0,T) deterministic.

Then every `(Y, Z)` with `Y_t = g(ξ_0 + c + σW_T) + ∫_t^T h − ∫_t^T Z dW` (a.s., t ∈ [0, T]) satisfies:
* `E_N(Z) ≤ d² L² K_σ² τ` for all N ≥ 1;
* `E‖Z_t‖² ≤ d² L² K_σ²` for a.e. t.

Here `K_σ` bounds `‖σw‖_∞ ≤ K_σ‖w‖`.

Equivalently: `X_t = ξ_0 + ∫_0^t b(s)ds + σW_t` with deterministic b, and terminal `g(X_T)`.

Proof (no derivatives, no Malliavin, no PDE, no freezing lemma):
1. **Gaussian regression.** For `t < r ≤ T`, put `A = W_r − W_t` and `S = W_T − W_t`. Then
   `C = A − ((r−t)/(T−t))S` has zero covariance with S, and `(C, S)` is Gaussian. Mathlib's
   `HasGaussianLaw.indepFun_of_covariance_eq_zero` gives `C ⟂ S`. Moreover `(C, S) ⟂ ℱ_t`, so
   C is independent of `σ(ℱ_t, S)`. Testing on `B ∈ ℱ_t`:
   `E[Φ(V, S) A | ℱ_t] = ((r−t)/(T−t)) E[Φ(V, S) S | ℱ_t]` for `ℱ_t`-measurable V. 200–400 lines.
2. **The martingale.** Define `N_t := (T−t)⁻¹ E[g(V_t + σS) S | ℱ_t]`, with
   `V_t = ξ_0 + c + σW_t`, for t < T.
   * Step 1 shows that N is an `ℱ`-martingale on [0, T).
   * `|N^k_t| ≤ √d L K_σ`: subtract `g(V_t)`, whose product with S has zero conditional mean.
3. **Cell averages.** With step 1 and the cell identity, `Z̄_i = N_{t_i}`. A deterministic h
   contributes nothing.
4. **Telescoping.**
   * C1 and C2 on the refined grids kN give
     `E∫_cell ‖Z‖² = lim_k Σ_{sub} (τ/k) E‖N_{s_j}‖² ≤ τ E‖N_{t_{i+1}}‖²`
     (for the last cell `≤ τ B`), by monotonicity of `E‖N_s‖²`.
   * Pythagoras and telescoping give `E_N(Z) ≤ τ B` with `B = d²L²K_σ²`.
   * C3 gives the moment bound.

   500–800 lines.

Total for Theorem B: shared core plus 700–1200 lines, so **2,000–3,000 lines in all**.

**Extension B′ (optional, +500–800 lines).** A driver `f(s, X_s)` with `X_s = ξ_0 + c(s) + σW_s`
and f deterministic and Lipschitz in x: `Z_t = σ^T(N^g_t + ∫_t^T N^{(s)}_t ds)`. The integral term
has the R2d form by Cauchy–Schwarz in s and per-s telescoping. It needs a jointly measurable
version of `(s, t, ω) ↦ N^{(s)}_t`, via an explicit Gaussian integral, which in turn needs a
freezing lemma (Mathlib `condExp_prod_ae_eq_integral_condDistrib` plus independence, 200–400
lines). **A driver depending on y or z is out of reach of this route.**

**What R3 covers.**
* It gives the first theorem of the library in which `CellRegularity` is *proved* for a
  genuinely random Z. Example: `g = |·|`, `d = n = 1`, giving `Z_t = 2Φ(W_t/√(T−t)) − 1`. Its U
  half is 0 in a pure-Brownian driver (`exists_jointIntegral_augFiltration_of_isEmpty` setting)
  or by orthogonality. This fixes the gap Plan.md notes for `examples/NonvacuityBSDEJCellRegularity.lean`
  (deterministic Z only).
* It does **not** cover:
  * the downstream general coupled McKean–Vlasov setting;
  * forward drifts depending on `(x, y)`;
  * state-dependent σ;
  * drivers reading `(y, z)`.
* The downstream paper's two examples (the linear LQ system (5.1) and the Cucker–Smale system
  with β = 0 after reduction) have affine decoupling fields and *deterministic* Z. The existing
  deterministic lemmas (`condCellAverage_Z_of_deterministic` plus
  `energy_sub_cellTimeAverage_le_of_lipschitz`) and the downstream's own Z identification
  (`Examples5/LQGeneralZ.lean`) already handle them. Theorem B is not needed for them.
  Cucker–Smale with β ≠ 0 fails (H.1)(1) anyway (`csGenerator_not_monotone`).

### Size summary

| Route | Yields | New lines | New infrastructure |
|---|---|---|---|
| Core C0–C3 | `E_N(Z) → 0`; projection API; moment from uniformly bounded averages | 750–1250 | none |
| R2a (Theorem A) | deliverable 1, general (Lipschitz decoupling field, any driver, any filtration) | +400–650 | none |
| R2d (Lemma R) | deliverable 2 from a martingale + ½-Hölder decomposition | +300–450 | none |
| R3 (Theorem B) | deliverables 1 and 2 for a Gaussian terminal and deterministic driver | +700–1200 | Gaussian regression via Mathlib |
| R3 B′ | as R3, with a driver `f(s, X_s)` | +500–800 | freezing lemma |
| R2c | Zhang 2004, decoupled Markov, Lipschitz data, ½-Hölder σ | 12k–25k | flow derivative, random-coefficient SDE/BSDE, C^{1,2} or Malliavin |
| R1 | source Theorem 2.1 (1), (3), p = 2 | 15k–30k | Malliavin calculus, random-coefficient SDE/BSDE, BDG for p > 2, matrix inverse |

---

## D. Recommendation

### D.1 What to state in the library, in order

| # | File (proposed) | Content | Lines |
|---|---|---|---|
| 1 | `BSDEJ/CondCellProjection.lean` | C0 + C1: `condCellAvg`, `cellProjError`, the `rfl` bridge to `condCellAverage_Z`, optimality, Pythagoras, contraction | 300–450 |
| 2 | `BSDEJ/CondCellConvergence.lean` | C2 `tendsto_cellProjError_zero`; C3 `ae_meanSq_le_of_condCellAvg_bound` | 450–800 |
| 3 | `BSDEJ/CellMomentBound.lean` | Theorem A | 400–650 |
| 4 | `BSDEJ/CellRateMartingale.lean` | Lemma R | 300–450 |
| 5 | `Brownian/GaussianRegression.lean` | step 1 of Theorem B | 200–400 |
| 6 | `BSDEJ/CellRateGaussian.lean` | Theorem B | 500–800 |
| 7 | `examples/NonvacuityCellRegularityGaussian.lean` | `CellRegularity` for `ξ = |W_T|`, random Z | 150–400 |

Every file stays at or below 600 lines (split 2 and 6 if needed). This is the cheapest honest
deliverable: about **2,300–3,950 lines**, with no Malliavin calculus. Malliavin calculus (R1)
should be opened as its own epic only if the general rate is wanted. Nothing reachable without
it gives that rate.

### D.2 Statements

**Theorem A** (moment bound from a Lipschitz decoupling field). Let:
* W be a d-dim BM and ℱ a filtration that is Brownian for each `W^k`, with T > 0;
* `Z ∈ H²(ℱ; ℝ^d)` (progressive, jointly measurable, finite energy);
* `Y, F : [0,T] × Ω → ℝ` with F jointly measurable and `E∫_0^T F² ≤ K_F`;
* `Y_a = Y_b + ∫_a^b F ds − (∫_0^b Z dW − ∫_0^a Z dW)` a.s., for 0 ≤ a ≤ b ≤ T;
* X ℱ-adapted and in L², with `E‖X_b − X_a‖² ≤ K(b − a)`;
* u with `u(t,·)` L-Lipschitz, and `Y_t = u(t, X_t)` a.s. for t ∈ [0, T].

Then:
* for every N and i < N, `E‖Z̄_i‖² ≤ 2d(L²K + K_F)`;
* for a.e. t ∈ [0, T], `E‖Z_t‖² ≤ 2d(L²K + K_F)`.

```lean
theorem ae_meanSq_le_of_lipschitzDecoupling
    (W : MultidimBrownianMotion P d) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱ : ∀ k, IsBrownianFiltration (W.W k) ℱ) {T : ℝ} (hT : 0 < T)
    {Z : ℝ → Ω → (Fin d → ℝ)} (hZm : ∀ k, Measurable (Function.uncurry fun ω s => Z s ω k))
    (hZp : ∀ k, ProgressivelyMeasurable ℱ fun ω s => Z s ω k)
    (hZs : ∀ k, ∀ T' : ℝ, 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc 0 T', (‖Z s ω k‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {Y F : ℝ → Ω → ℝ} (hFm : Measurable (Function.uncurry F)) {KF : ℝ≥0∞} (hKF : KF ≠ ⊤)
    (hF : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, (‖F s ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P ≤ KF)
    (heq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → Y a =ᵐ[P] fun ω => Y b ω + (∫ s in Set.Icc a b, F s ω)
      - (stochasticIntegral W ℱ hℱ Z hZm hZp hZs b ω - stochasticIntegral W ℱ hℱ Z hZm hZp hZs a ω))
    {n : ℕ} {X : ℝ → Ω → (Fin n → ℝ)} (hXa : ∀ t, StronglyMeasurable[ℱ t] (X t))
    (hX2 : ∀ t, MemLp (X t) 2 P) {K : ℝ}
    (hXinc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∫ ω, ‖X b ω - X a ω‖ ^ 2 ∂P ≤ K * (b - a))
    {u : ℝ → (Fin n → ℝ) → ℝ} {L : ℝ≥0} (hu : ∀ t, LipschitzWith L (u t))
    (hY : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => u t (X t ω)) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∫⁻ ω, ∑ k, (‖Z t ω k‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ 2 * d * (ENNReal.ofReal ((L : ℝ) ^ 2 * K) + KF)
```

(The norm on `Fin n → ℝ` is the sup norm. The constant is stated for that norm. A Y in ℝᵐ is
handled row by row.)

**Lemma R** (rate from a martingale decomposition). Under the H² hypotheses on Z, let:
* M be ℱ-adapted and L², with `E[M_t|ℱ_s] = M_s` for 0 ≤ s ≤ t ≤ T, and `E‖M_T‖² ≤ B`;
* A be ℱ-adapted with `E‖A_t − A_s‖² ≤ K(t − s)`;
* `Z_t = M_t + A_t` a.s., for a.e. t ∈ [0, T].

Then `cellProjError ℱ P T N Z ≤ (2B + KT)·T/N` for every N ≥ 1.

```lean
theorem cellProjError_le_of_martingale_add (ℱ) {T} (hT : 0 < T) {Z} (hZm) (hZs)
    {M A : ℝ → Ω → (Fin d → ℝ)} (hMa : ∀ t, StronglyMeasurable[ℱ t] (M t)) (hM2 : ∀ t, MemLp (M t) 2 P)
    (hMart : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ k, P[fun ω => M t ω k | ℱ s] =ᵐ[P] fun ω => M s ω k)
    {B : ℝ} (hB : ∫ ω, ∑ k, M T ω k ^ 2 ∂P ≤ B)
    (hAa : ∀ t, StronglyMeasurable[ℱ t] (A t)) {K : ℝ}
    (hA : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ ω, ∑ k, (A t ω k - A s ω k) ^ 2 ∂P ≤ K * (t - s))
    (hZ : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), Z t =ᵐ[P] M t + A t) (N : ℕ) (hN : 0 < N) :
    cellProjError ℱ P T N Z ≤ ENNReal.ofReal ((2 * B + K * T) * (T / N))
```

**Theorem B** (Gaussian terminal, deterministic driver). The hypotheses are as in R3:
`ξ0 : Ω → (Fin n → ℝ)` that is `ℱ 0`-measurable and in L²; `σ : Matrix (Fin n) (Fin d) ℝ` with
`hσ : ∀ w, ‖σ.mulVec w‖ ≤ Kσ * ‖w‖`; `g` that is `LipschitzWith L`; `h` integrable on [0, T];
Z in H²; and
`heq : ∀ t ∈ Icc 0 T, Y t =ᵐ[P] fun ω => g (ξ0 ω + σ.mulVec (fun k => W.W k T ω)) + ∫ s in Icc t T, h s − (∫_0^T Z dW − ∫_0^t Z dW)`.

Conclusion:
`(∀ N, 0 < N → cellProjError ℱ P T N Z ≤ ofReal (d^2 * L^2 * Kσ^2 * (T / N))) ∧
 ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∫⁻ ω, ∑ k, ‖Z t ω k‖₊^2 ∂P ≤ ofReal (d^2 * L^2 * Kσ^2)`.

**Corollary for the library predicate.** For a Lévy driver D and a `SolvesBSDEJ` triple whose
Brownian part satisfies Theorem B's hypotheses over `augJoint D`, and whose `U` has
`rate_U` (for example U = 0), `CellRegularity D T Z U A (d² L² Kσ² )` holds.

Docstrings must name the class precisely:
* "for a terminal datum that is a Lipschitz function of `ξ₀ + σ W_T` and a deterministic
  driver";
* never "for BSDEs", and never "path regularity of FBSDEs".

### D.3 What remains uncovered downstream

The downstream reduction (`rmkR_rate_of_zRegularity`) needs `ZSecondMomentBound` and
`ZL2TimeRegularity`.

* **`ZSecondMomentBound` is supplied by Theorem A**, applied row by row with
  `u(t,x) := U(t, x, P_{X_t})`. This needs:
  * a decoupling field U Lipschitz in x (downstream already assumes it in
    `rmkR_rate_decoupling`; in general its existence is Proposition 2.2 + Corollary 2.4,
    not formalised, L–XL);
  * `E|X_b − X_a|² ≤ K(b − a)`, which holds when b, σ read neither z nor the law of Z (linear
    growth plus `sup E|X|², sup E|Y|²`). Downstream has lemmas of this shape.
* **`ZL2TimeRegularity` in the general coupled McKean–Vlasov case is NOT supplied** by anything
  short of R1. Lemma R supplies it whenever Z = martingale + ½-Hölder part is known. Theorem B
  supplies it for Gaussian terminal data. The deterministic-Z lemmas supply it for the paper's
  examples.
* **The rate for `ξ_0 ∈ L² \ L^{2+ε}` is not covered by the source** even in its own setting
  (Theorem 2.1(3) uses `‖ξ_0‖_{L^{2+ε}}`). Downstream (H.1)(3) gives only L², so a faithful
  statement must add `ξ_0 ∈ L^{2+ε}` (or deterministic `ξ_0`). This is an under-claim; I have no
  counterexample.

### D.4 Is "under (H.1)–(H.2)" implied by the source? No — it over-claims, in two independent ways

The downstream remark asserts `R_π(X,Y,Z) = O(τ_N)` when b and σ do not depend on Z or its law,
under the downstream `AssumptionH1` (random coefficients; G-monotonicity; W2-Lipschitz;
L²(ℱ_t) coefficients at the origin; `ξ_0 ∈ L²(ℱ_0)`) and `TimeRegularity` (any modulus ρ,
uniform in θ and μ).

The source needs:
* (i) deterministic coefficients;
* (ii) the ½-Hölder condition (2.1) on σ;
* (iii) `ξ_0 ∈ L^{2+ε}`;
* (iv) the Corollary 2.4 conditions, which the downstream (H.1)(1) does imply (A.3).

(ii) and (i) fail to be implied, with counterexamples.

**Counterexample C1 (time regularity; deterministic, adapted, Lipschitz, decoupled).**

* **Data.** n = m = d = 1, G = 1, α = 1, β_1 = 0, β_2 = 1, `ξ_0 = 0`, `b = 0`,
  `f(t, x, y, z, μ) = x`, `g(x, ν) = x`, and `σ(t, θ, μ) = s(t)/(1 + T − t)` with
  `s(t) = Σ_{k≥1} 2^{−αk} cos(2π 2^k t / T)` for a fixed `α ∈ (0, ½)`. For instance α = ¼, so
  `a_k = 2^{−k/4}`.
* **(H.1)(1)** (`MonotonicityH1`).
  * The constants: rank G = 1 = min(m, n); α + β_1 = 1 > 0; β_1 + β_2 = 1 > 0. The
    implications for m < n and n < m are vacuous.
  * The coefficient inequality: `E⟨Δb, ΔY⟩ + E⟨Δσ, ΔZ⟩ + E⟨−Δf, ΔX⟩ = 0 + 0 − E|ΔX|² ≤ −β_2 E|ΔX|²`,
    since σ does not depend on θ.
  * The terminal inequality: `E⟨Δg, ΔX⟩ = E|ΔX|² ≥ α E|ΔX|²`.
* **(H.1)(2), (3) and the preamble.** Everything is 1-Lipschitz or constant in the state and the
  law. The coefficients at `(0, δ_0)` are deterministic, so they lie in `L²(ℱ_t)`. Every map is
  measurable. `Generator.IsAdapted` holds, since nothing depends on ω.
* **(H.2)** (`TimeRegularity`). Take `ρ(h) = K_s h^α` (as an `ℝ≥0∞` power). The function s is
  α-Hölder: for lacunary coefficients, `|s(t) − s(t')| ≤ Σ_k a_k min(2, 2π2^k|t−t'|/T) ≤ C|t−t'|^α`.
  Dividing by `1 + T − t` keeps it α-Hölder. ρ is monotone, `ρ(0) = 0`, and ρ is continuous at 0.
  b and f are time-independent.
* **b and σ do not read Z or its law.**
* **Solution.**
  * `X_t = ∫_0^t σ(r) dW_r`, `Y_t = (1 + T − t) X_t` and `Z_t = (1 + T − t)σ(t) = s(t)`,
    deterministic.
  * Check: `d[(1+T−t)X_t] = −X_t dt + (1+T−t)σ(t) dW_t = −f dt + Z dW`, and `Y_T = X_T`.
  * The decoupling fields are `U(t,x) = (1+T−t)x`, Lipschitz in time, and `V(t,x) = s(t)`,
    α-Hölder only.
* **Cell error.**
  * Since Z is deterministic, `Z̄_i` is the cell average of s (`condCellAverage_Z_of_deterministic`;
    the downstream `zBar` likewise).
  * For `N = 2^j`, every frequency `2^k` with k ≥ j completes `2^{k−j}` full periods on each
    cell. So the high part `h_j = Σ_{k≥j}` has zero average on every cell, and it is
    `L²(0,T)`-orthogonal both to the low part and to every step function.
  * Hence
    `R_π ≥ Σ_i ∫_cell |s − avg_i s|² ≥ ‖h_j‖²_{L²(0,T)} = (T/2) Σ_{k≥j} 2^{−2αk}
         = (T/2)·(1 − 2^{−2α})⁻¹·(τ/T)^{2α}`, with τ = T/2^j.
  * So `R_π/τ ≥ c_α (T/τ)^{1−2α} → ∞`, and no `C, N_0` can work.
  * At α = ½ the ratio stays bounded, which matches the source's ½-Hölder threshold.
* **Consequences.**
  * This refutes "first order under (H.1)–(H.2) when b, σ are free of Z" even with adapted,
    deterministic coefficients, a decoupled system and smooth state dependence.
  * It does not touch `rmkR_rate_decoupling`, which assumes V ½-Hölder.
  * It is consistent with the source, whose (2.1) fails here.
  * It belongs to the LQ family of the downstream Section 5 (b = 0, h̄ = 0), so the existing LQ
    and `LQGeneralZ` machinery can probably verify the solution. That still needs to be checked.
  * The Lean lower bound needs the series, cosine orthogonality on `[0,T]` and on dyadic cells,
    and the Hölder bound. Estimate 400–700 lines.
  * Any modulus slower than `h^{1/2}` gives the same failure. With `a_k = 1/k²` the rate is not
    even polynomial.

**Counterexample C2 (random coefficients; adapted, time-independent).**

* **Data.** n = m = d = 1, G = 1, `b = 0`, `σ = 1`, `f = x`, `g(ω, x, ν) = x + 1_{W_T(ω) > 0}`.
* **Hypotheses.**
  * g is 1-Lipschitz in `(x, ν)` for each ω.
  * `E⟨Δg, ΔX⟩ = E|ΔX|²`, so α = 1; β_1 = 0, β_2 = 1 as before.
  * `g(·, 0, δ_0) = 1_{W_T>0} ∈ L²(ℱ_T)`, so `IsAdapted` holds.
  * (H.2) holds with ρ ≡ 0.
* **Solution.** `X = W`, and `Z_t = (1 + T − t) + φ_{T−t}(W_t)`, where `φ_{T−t}` is the
  `N(0, T−t)` density.
* **Cell error.** Projection is linear and the smooth part's cell error is `O(τ²)`. The digital
  part has `E_N ≍ τ^{1/2}` (Geiss–Geiss–Gobet 2012). Hence `R_π ≍ τ^{1/2}`.
* **Consequences.**
  * This shows that the source's deterministic-coefficient hypothesis is essential, even within
    the standing adaptedness assumption.
  * A Lean proof of the τ^{1/2} lower bound needs explicit Gaussian computations (L). C1 is the
    one to formalise. C2 can be cited as a remark with `refute_scope` left at its default,
    because the coefficients are adapted.

**Corrected attribution** that the source does imply (for p = 2):
* deterministic coefficients;
* b and σ free of z, with σ's law-dependence through the (X,Y)-marginal only;
* σ ½-Hölder in time with linear growth, as in (2.1);
* `ξ_0 ∈ L^{2+ε}(ℱ_0)` for some ε > 0;
* a Lipschitz decoupling field for Y, supplied under the downstream (H.1)(1) by Corollary 2.4
  through Proposition 2.2. This rests on the source's omitted proof for general initial times.

Under these, `ess sup_t E|Z_t|² < ∞` and `Σ_i E∫_cell|Z − Z_{t_i}|² ≤ C|π|`. By optimality the
conditional-projection form follows as well.
