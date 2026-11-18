Comparison: Lemma A.3 (line 5429) vs `PaperSpec.a_prior_time_error_adapted_on`.

Same quantifier structure, constant dependence and inequality (`AprioriTimeErrorBound`) as the
`_paper` clause: ∀ ε1, ε2 ∃ C depending on n, m, T, G, α, β1, β2, L, ε's only, then all d, data,
ρ, N ≥ 1, solutions and every solution u ∈ S_N. The inequality matches the print term by term.
Difference: the solution notion is `SolvesMVFBSDEOn`, which requires Z and the evaluated
diffusion σ(·,Θ,P_Θ) to be Itô integrands in the sense of `IsItoIntegrand`: jointly measurable,
**progressively measurable** (for each t the restriction to Ω×[0,t] is F_t⊗B-measurable) and
square integrable. The paper's solution space M² is "F-adapted square integrable processes"
(line 806); progressive measurability of Z (and of σ(Θ)) is not granted. This is an added
hypothesis on the solution. (The σ joint-measurability hypothesis is dropped, which only weakens
the hypotheses.)
How to recover the printed claim (my argument, not checked by Lean): an adapted, jointly
measurable Z has a progressively measurable modification Z'; Z' = Z dt⊗dP-a.e., so the Itô
integrals, Z̄_i and R_π are unchanged, and with progressive modifications of X, Y the triple
still solves (1.1); the conclusion only reads X, Y at fixed times a.s. and Z through dt-integrals.
So the gap is technical, but as stated the clause covers fewer solutions than the paper's.
Verdict: narrower (added progressive measurability of Z and σ(Θ)).

Representation choices common to the Section 4 statements (each harmless, reasons given):
- RC1 Values in [0,∞] (`ENNReal`, `meanSq`, `⨆`, `∫⁻`), constant as `ENNReal.ofReal C` with C > 0.
  Every quantity is a nonnegative second moment, maximum or sum; in the paper's setting all are
  finite, and `⨆` over a finite index set is the paper's max. No totalisation enters.
- RC2 Grid processes as families on `Fin (N+1)` (Z on `Fin N`) instead of processes on [0,T]
  constant on [t_i,t_{i+1}): an element of S_N is determined by its grid values; err and R_π
  compare X_t on [t_i,t_{i+1}] with the left value i (`castSucc`), as printed.
- RC3 The solution of (1.1): `PaperSolution` spells out the paper's notion (X,Y,Z ∈ M² as
  adapted, jointly measurable, E∫|·|² < ∞; the drift integrals a.s. defined; the Itô integral as
  the L²-limit of elementary integrals of adapted simple integrands; each equation a.s. for every
  t). The extra fields (σ(Θ) ∈ M², b(Θ), f(Θ) a.s. time-integrable) are what makes the printed
  equations meaningful; they hold for the paper's solution under (H.1).
- RC4 (H.1)'s measurability is taken as sectional measurability (`IsMeasurable`) plus joint
  measurability of σ with the W_2-Borel σ-algebra on P_2 (`SigmaMeasurableW2`), both implied by
  the printed "measurable functions" on Ω×[0,T]×…×P_2. Joint measurability of b, f, g is not
  assumed (a weaker hypothesis). (H.1)(3) is taken pointwise in t (`CoeffIntegrability`:
  b(·,t,0,δ0) ∈ L²(F_t) for every t) instead of M²; this is implied by the printed M² condition
  under (H.2) (ω̄ is finite near 0, so L² at a.e. t propagates to every t) and adaptedness.
- RC5 Adaptedness (`Generator.IsAdapted`): the owner's standing convention; (H.1) does not print it.
- RC6 (H.2): ρ : [0,∞]→[0,∞] monotone, ρ(0)=0, continuous at 0, bound outside one null set — the
  printed ω̄.
- RC7 The setting `BrownianSettingOn`: d independent real Brownian motions on [0,T] and an initial
  σ-algebra independent of the whole path; filtration = null-set augmentation of F_0 ∨ σ(W_s, s ≤ t)
  — the printed Section 4 setting. The discrete scheme is driven by the grid values of this W.
- RC8 N ≥ 1 (τ_N = T/N is undefined at N = 0) and N ≥ N0 for "sufficiently large N".
- RC9 n, m, d > 0 and T > 0, as (H.1) prints.
