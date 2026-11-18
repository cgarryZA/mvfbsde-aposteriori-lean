Comparison: Corollary 4.3 (line 3090) vs `PaperSpec.deep_bsde_adapted_paper`.

Matches: hypotheses (H.1), adapted, σ measurability, (H.2); trial families 𝒴_N, 𝒵_{N,i} (sets of
functions), all members measurable (`Admissible`, printed "measurable functions") and of linear
growth (|φ(x)| ≤ K(1+|x|), K per function, as printed); a solution of (1.1). Scheme (4.6):
X̂_0 = ξ0, Ŷ_0 = y0(ξ0), Ẑ_i = z_i(X̂_i), Euler steps with the exact law of Θ̂_i =
(X̂_i, Ŷ_i, z_i(X̂_i)) and the Brownian increments — exactly the printed recursion. Conclusion:
errCont(X̂^{y,z},Ŷ^{y,z},Ẑ^{y,z}) ≤ C(ρ(τ)² + R_π + E|Ŷ_N − g(X̂_N, P_{X̂_N})|²), with err the
continuous (4.1), for every c in the trial family at level N.
Quantifiers: families → solution → ∃ C, N0 → ∀ N ≥ N0 → ∀ c. The printed order also introduces
the class C (and its linear growth) before "there exists a constant C"; so a constant that may
depend on the families is the printed reading. Uniformity of C in the class is the subject of
the separate Remark 3.1 clause (deep_bsde_constant_dependence), which states it.
The Lean does not assume the output lies in S^0_N (the paper derives it), so nothing is added.
Verdict: faithful with representation choices (RC1–RC9; families indexed by N; measurable,
linear-growth members as printed).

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
