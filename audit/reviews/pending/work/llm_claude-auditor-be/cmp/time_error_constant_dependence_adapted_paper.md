Comparison: Remark 3.1, last sentence, for Proposition 4.1 vs
`PaperSpec.time_error_constant_dependence_adapted_paper`.

Matches: ∀ T > 0, ∀ α, β1, β2, L, κ, κ1, κ2, ∃ C > 0, then ∀ n, m, d > 0, ∀ G with |G| = κ,
(n ≤ m → |(GᵀG)⁻¹Gᵀ| = κ1), (m ≤ n → |(GGᵀ)⁻¹G| = κ2), ∀ setting, ξ0, generator satisfying (H.1)
with (G, α, β1, β2, L), adapted, σ measurability, ∀ ρ with (H.2), ∀ solution: ∃ N0, ∀ N ≥ N0,
∀ solution u of (2.1): the Proposition 4.1 bound with that C. So C depends only on T, α, β1, β2,
L, the spectral norm of G, the norm of (G*G)^{-1}G* only when m ≥ n and of (GG*)^{-1}G only when
n ≥ m (when the condition fails the hypothesis is vacuous, so C must serve every G) — exactly
Remark 3.1's list — and not on n, m, d, ω̄, ξ0, the integrability data or the solution. The
threshold N0 is chosen afterwards and may depend on everything, which the remark leaves open.
`specNorm` is the operator norm ℝ^l → ℝ^k for the Euclidean norms (spectral norm). The matrix
inverse is Lean's total inverse, but G has full rank under (H.1) so the inverses are genuine on
the relevant branch.
Verdict: faithful with representation choices (RC1–RC9, specNorm, κ-parametrisation).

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
