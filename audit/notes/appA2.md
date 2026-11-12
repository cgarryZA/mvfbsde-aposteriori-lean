# Inventory digest: part `appA2` (arXiv v3, lines 5420–6082)

Proof of Proposition 4.1 (time-discretisation error), with Lemma A.3 and its proof. 24 entries
in `appA2.json`: 1 formal (Lemma A.3), 18 proof steps, 3 definitions, 1 expository, 1 `part-of`
(the proof of Proposition 4.1, to be merged into the Section 4 entry `thm:time_error`).
Equation numbers (A.18)–(A.28) were counted by hand from the source and agree with
MachineChecked's "(A.27)" for `eq:time_error_X`. All restatements are mine.

## 1. Entries

| key | number | kind | scope | one line |
|---|---|---|---|---|
| appA2:intro | – | text | expository | announces the grid-level bound |
| appA2:grid-tuple | – | notation | definition | Z̄_i = τ⁻¹E_i∫Z, Θ̄ = (X,Y,Z̄), δX,δY,δZ, φ(t), φ̄(t), φ^π(t), δφ |
| lemma:a_prior_time_error | Lemma A.3 | lemma | formal | αE\|GδX_N\|² + Σ[β2\|GδX\|² + β1(\|G*δY\|²+\|G*δZ\|²)]τ ≤ ε-terms + C(ω̄² + R_π) + Cτ^{1/2}(ΣE\|δΘ\|²τ + E\|M^π_N\|²), for every N |
| eq:difference_fwd | (A.18) | equation | proof-step | ΔδX_i = ∫(b(t)−b^π(t_i))dt + ∫(σ(t)−σ^π(t_i))dW |
| eq:difference_bwd | (A.19) | equation | proof-step | ΔδY_i = −∫(f−f^π)dt + ∫(Z_t−Z^π_i)dW − ΔM^π_i |
| eq:DeltaGXY_N_conts | (A.20) | equation | proof-step | telescoped E<GδX_N, Δg> = dt-integral + ΣΣ_i — **omits a term** |
| eq:Sigma_i_conts | (A.21) | equation | definition | Σ_i = Σ_{i,1}+Σ_{i,2}+Σ_{i,3} (products of increments) |
| eq:DeltaGXYZ_N_conts | (A.22) | equation | proof-step | monotonicity (H.1)(1) at (Θ̄_i, Θ^π_i) and for g; defines Ψ_i |
| appA2:zero-mean-Zbar | – | claim | proof-step | E∫<Z_t−Z̄_i, δσ(t_i)>dt = 0 (dimension typo: needs G*) |
| eq:Psi_i_conts | (A.23) | equation | proof-step | \|Ψ_i\| ≤ ε-terms·τ + C(ω̄²τ + E∫\|Θ_t−Θ̄_i\|²) |
| appA2:Sigma_i2-young | – | claim | proof-step | Young with τ^{±1/2}, then "Itô isometry" incl. ΔM^π — **orthogonality unjustified** |
| eq:Sigma_i2_conts | (A.24) | equation | proof-step | Σ_{i,2} ≤ Cτ^{1/2}(ω̄²τ + E∫\|Θ−Θ̄\|² + E\|δZ\|²τ + E\|ΔM^π\|²) |
| eq:Sigma_i3_conts | (A.25) | equation | proof-step | Σ_{i,3} ≤ Cτ^{1/2}(ω̄²τ + E∫\|Θ−Θ̄\|² + E\|δΘ\|²τ) |
| eq:Sigma_i1_conts | (A.26) | equation | proof-step | Σ_{i,1} ≤ same, using τ ≤ T |
| appA2:lemmaA3-assembly | – | claim | proof-step | sum; Σ E∫\|Θ−Θ̄\|² ≤ max{T,1}R_π; ΣE\|ΔM\|² = E\|M_N\|² |
| appA2:proof:thm:time_error | Prop. 4.1 (proof) | proof | part-of | proof skeleton, gaps, suspect; merge into `thm:time_error` |
| appA2:time-error-setup | – | notation | definition | N large (Thm 2.5), notation, C independent of N |
| eq:time_error_X | (A.27) | equation | proof-step | max E\|δX\|² ≤ C(ω̄² + R_π + ΣE(\|δY\|²+\|δZ\|²)τ) — holds (reconstructed) |
| appA2:deltaY-identity | – | claim | proof-step | backward energy identity — **missing factor 2; orthogonality unjustified** |
| appA2:deltaY-cross | – | claim | proof-step | Young bound on the cross term — same orthogonality issue |
| appA2:Zbar-pythagoras | – | claim | proof-step | E∫\|Z−Z^π_i\|² = E∫\|Z−Z̄_i\|² + E\|δZ_i\|²τ — holds |
| eq:time_error_YZ | (A.28) | equation | proof-step | max E\|δY\|² + ΣE\|δZ\|²τ + E\|M^π_N\|² ≤ C(E\|δX_N\|² + ΣE\|δX\|²τ + ω̄² + R_π) |
| appA2:case1 | – | claim | proof-step | m<n or (m=n, β1>0): Lemma A.3 ⇒ bound on δY, δZ; then (A.27), (A.28) |
| appA2:case2 | – | claim | proof-step | m>n or (m=n, α,β2>0): Lemma A.3 ⇒ bound on δX; then (A.28), (A.27) |

## 2. Modelling notes

**Objects this part needs (printed definitions, restated).**
- Setting (Section 4, lines 2373–2407): W a d-dimensional Brownian motion; F the augmented
  filtration of W and an independent F_0; (b,σ,f,g) satisfy (H.1); (H.2): ω̄ : [0,∞] → [0,∞]
  increasing, vanishing and continuous at 0, with |φ(t,·) − φ(s,·)| ≤ ω̄(|t−s|) uniformly, φ = b,σ,f.
- The continuous solution: (X,Y,Z) ∈ M²(0,T) (adapted, square integrable) satisfying the
  forward and backward integral equations of the Introduction (354–367) for all t. Its existence
  and uniqueness are cited (2400–2407), not proved. Lemma A.3 and Prop. 4.1 take it as given.
- Z̄_i = τ⁻¹E_i[∫_{t_i}^{t_{i+1}} Z_s ds]; R_π(X,Y,Z) = max_i max_{t∈[t_i,t_{i+1}]}(E|X_t−X_i|² +
  E|Y_t−Y_i|²) + Σ_i E∫|Z_t − Z̄_i|²dt (2563–2590).
- The scheme (844–857) driven by the same Brownian W, its solution space S_N (Def. 2.1), and
  Theorem 2.5's solution for large N.

**Choices a formaliser must make that the paper leaves open.**
1. *Grid or continuous-time martingale in S_N.* With Brownian W this is decisive. On the grid
   reading (M a martingale for (F_{t_i})_i, E_i[ΔM ΔW*] = 0) the scheme has solutions, but the
   proof's cross terms with continuous-time stochastic integrals do not vanish. On the
   continuous-time reading the cross terms vanish, but every F-martingale is continuous, so a
   piecewise-constant M with M_0 = 0 is 0, and existence in S_N is doubtful. I recommend the grid
   reading (it is what Lemma 2.3's Kunita–Watanabe construction produces) and recording the
   proof gap.
2. *What M² means.* For the proof, X_{t_i}, Y_{t_i} must be in L² and R_π finite, i.e.
   sup_t E|X_t|², sup_t E|Y_t|² < ∞ (true for continuous solutions with E sup < ∞, which the
   paper never states). Z needs only dt⊗dP square integrability.
3. *Measurability of the coefficients in the measure argument.* (H.1) says "measurable
   functions" on Ω×[0,T]×…×P_2 without a σ-algebra on P_2; the proof needs t ↦ φ(t,Θ_t,P_{Θ_t})
   progressively measurable (for ∫σ dW) and the law map t ↦ P_{Θ_t} measurable. P_{Z_t} is
   version-dependent; only dt-integrals use it.
4. *Z̄ as a process.* "Càdlàg extension" = piecewise-constant extension; only grid values matter.

**Facts of stochastic calculus actually used (weakest forms that suffice).**
- Itô integral ∫_{t_i}^{t_{i+1}} H dW for progressively measurable H with E∫|H|²dt < ∞
  (matrix-valued, d-dimensional W), with: (a) L² isometry and its polarised form
  E<∫H dW, ∫K dW> = E∫<H,K>dt; (b) zero conditional mean E_i[∫H dW] = 0 (enough: E<ξ, ∫H dW> = 0
  for ξ ∈ L²(F_{t_i})); (c) ∫ c·1_{(t_i,t_{i+1}]} dW = cΔW_i for c ∈ L²(F_{t_i}); (d) for a correct
  repair also the conditional covariance E_i[(∫H dW)ΔW_i*] = E_i∫H dt.
- Brownian increments: E_i[ΔW_i ΔW_i*] = τI (the scheme's hypothesis).
- Grid martingales: orthogonality of increments (Σ E|ΔM_i|² = E|M_N|²), martingale property.
- Conditional expectation of a Bochner integral and Fubini (E and dt; E_i and dt).
- Not used: Itô's formula, BDG/Doob supremum estimates, path continuity or càdlàg regularity,
  the PRP / martingale representation (only in the cited existence result), Kunita–Watanabe.
- Non-stochastic: Young, Cauchy–Schwarz in time, W_2² ≤ E|·|² coupling bound, discrete Grönwall
  (Lemma A.1) forward and re-indexed backward, singular-value bounds for full-rank G.
- Lean pointers (not verified): LevyStochCalc has a Brownian L² Itô integral with isometry
  (`LevyStochCalc/Brownian/ItoL2CompletionLp.lean`, `ItoL2CompletionExistence.lean`); whether the
  polarised, conditional and interval-restricted forms exist needs checking.

## 3. Dependency order (edges "A uses B")

- appA2:grid-tuple → eq:fbsde_conts_intro, def:MV-fbsde, eq:MV-fbsde_exp
- eq:difference_fwd, eq:difference_bwd → eq:fbsde_conts_intro, eq:MV-fbsde_exp
- eq:DeltaGXY_N_conts → eq:difference_fwd, eq:difference_bwd
- eq:DeltaGXYZ_N_conts → eq:DeltaGXY_N_conts, assum:fbsde_discrete_exp, appA2:zero-mean-Zbar
- eq:Psi_i_conts → eq:DeltaGXYZ_N_conts, (H.1)(2), (H.2)
- appA2:Sigma_i2-young → eq:Sigma_i_conts; eq:Sigma_i2_conts → appA2:Sigma_i2-young, appA2:zero-mean-Zbar
- eq:Sigma_i3_conts, eq:Sigma_i1_conts → eq:Sigma_i_conts, (H.1)(2), (H.2)
- appA2:lemmaA3-assembly → (A.22)–(A.26), eq:L2_Regularity_proj
- lemma:a_prior_time_error → appA2:lemmaA3-assembly (proof); statement → (H.1), (H.2), R_π, S_N
- eq:time_error_X → eq:difference_fwd, lemma:gronwall, (H.1), (H.2)
- appA2:deltaY-identity → eq:difference_bwd; appA2:deltaY-cross → appA2:deltaY-identity
- appA2:Zbar-pythagoras → appA2:zero-mean-Zbar
- eq:time_error_YZ → appA2:deltaY-identity, appA2:deltaY-cross, appA2:Zbar-pythagoras, lemma:gronwall
- appA2:case1, appA2:case2 → lemma:a_prior_time_error, eq:time_error_X, eq:time_error_YZ
- thm:time_error (proof) → appA2:case1, appA2:case2, thm:wp_bwd_imp
- Proposition 2.1 (thm:stab_exp) and Lemma A.2 are **not** used; only their proofs' arguments
  are imitated ("analogue", "slight modification").

## 4. Risks

1. **Orthogonality of ΔM^π to continuous-time stochastic integrals (main finding).** Three places
   need E<∫_{t_i}^{t_{i+1}} H dW, ΔM^π_i> = 0 for a non-constant integrand H (Z_t − Z^π_i, or
   G(σ(t) − σ^π(t_i))): the expansion (A.20)/(A.21) silently drops the dW·ΔM^π product; Σ_{i,2}
   (line 5707), the backward energy identity (5926) and its Young bound (5972) split
   E|∫(Z − Z^π)dW − ΔM^π|² as a sum of squares. On the grid reading of S_N only orthogonality to
   cΔW_i is available. Bare counterexample: ΔM = (ΔW)² − τ, H = W_t − W_{t_i} give a cross term
   τ² ≠ 0. Consequences: Lemma A.3 as printed is not established (a repaired version needs an
   extra ε·E|M|² term); Proposition 4.1 is plausibly still true via ΔM̃_i := ∫(Z_t − Z̄_i)dW and
   the conditional Itô isometry (my repair, in the json), but the paper's proof does not show it.
   It remains to decide whether Lemma A.3 is stated as printed (and refuted or left
   open) beside a corrected version.
2. **Reading of Definition 2.1 in the Brownian setting** (see Modelling note 1): either reading
   leaves a problem; this should be decided once, for all parts.
3. **Proposition 2.1 is not applicable** to the continuous solution's grid tuple: the residuals
   are F_{t_{i+1}}-measurable, outside its adapted perturbation class. The proof redoes the
   argument and defers the case conclusions to Proposition 2.1's proof ("see … for detailed
   arguments"): a formalisation must write those absorption arguments out.
4. **Typos that change nothing material:** missing factor 2 on the cross term in the energy
   identity (5937); missing E in (A.28) (5998); dimension mismatch <Z − Z̄, δσ> without G* (5635);
   (H.2) not cited at 5947; case 2 lacks "for sufficiently large N" though it needs it.
5. **Unstated integrability/measurability:** fixed-time L² of X, Y and finiteness of R_π;
   progressive measurability of φ(t); Fubini; existence of the continuous solution (cited).
6. **Hardest to formalise:** (A.20)–(A.26) — continuous-time integrals over grid cells mixed
   with grid martingales, Bochner integrals of conditional expectations, and the Wasserstein
   term inside Lipschitz bounds; plus the two-case absorption with ε and N chosen in order.