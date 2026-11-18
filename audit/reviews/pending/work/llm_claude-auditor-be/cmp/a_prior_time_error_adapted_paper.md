Comparison: Lemma A.3 (line 5429) vs `PaperSpec.a_prior_time_error_adapted_paper`.

Matches: ∀ n, m > 0, T > 0, G, α, β1, β2, L, ε1, ε2 > 0, ∃ C > 0, then ∀ d > 0, setting, ξ0,
generator with (H.1) for (G, α, β1, β2, L), adapted, σ measurability, ∀ ρ with (H.2), ∀ N ≥ 1,
∀ solution (X,Y,Z) of (1.1), ∀ solution u ∈ S_N of (2.1) ("a solution", any): the inequality.
C depends only on ε1, ε2 and T, G (hence n, m), α, β1, β2, L — "the constants in (H.1)" — and not
on d, ω̄, ξ0, N, the solutions. N is arbitrary (no largeness), as printed.
The inequality (`AprioriTimeErrorBound`): α E|GδX_N|² + Σ_{i<N} E[β2|GδX_i|² + β1(|G*δY_i|² +
|G*δZ_i|²)] τ ≤ Σ_{i<N} E[ε1(|δY_i|² + |δZ_i|²) + ε2|δX_i|²] τ + C(ρ(τ)² + R_π) + C √τ (Σ_{i<N}
E[|δX_i|² + |δY_i|² + |δZ_i|²] τ + E|M^π_N|²), with δX_i = X_{t_i} − X^π_i, δY_i = Y_{t_i} − Y^π_i,
δZ_i = Z̄_i − Z^π_i (the càdlàg extension enters only through grid values). Term by term the
printed inequality; G* acts on δZ_i by left multiplication; the matrix norm is the Frobenius
norm (the paper's ⟨z1,z2⟩ = tr(z1* z2)). α, β's enter via ofReal (they are ≥ 0 under (H.1)).
Verdict: faithful with representation choices (RC1–RC9).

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
