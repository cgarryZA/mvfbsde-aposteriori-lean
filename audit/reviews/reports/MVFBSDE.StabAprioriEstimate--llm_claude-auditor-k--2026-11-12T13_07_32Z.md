### RSZ:lemma:stab_a_priori_exp: MVFBSDE.StabAprioriEstimate
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash a64c97f6d592bb79bd2114309537ebbd (pl-fp-v1:e95d6a960a07a1e745f824bffe07e4c7e133255959c2c430232bc07e820e2631); source —
Reviewer: llm:claude-auditor-k (model, claude-auditor-k, self-declared); 2026-11-12T13:07:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:05:45Z):
# Reading (mine): the conclusion of Lemma A.2 (line 4199), as a predicate

The unit is a definition named after Lemma A.2; I expect it to state the lemma's inequality (the
"a priori" estimate) as a proposition in its data. I read the whole lemma.

Setting. Filtered probability space (Omega,F,P), filtration F_t on [0,T], T>0; dims n,m,d >= 1;
grid pi_N: t_i = i tau_N, tau_N = T/N, i in {0..N}; driving martingale W with
E_i[dW_i dW_i^*] = tau_N I_d. Notation: |.| Euclidean (Frobenius on matrices), ^* transpose,
||G|| spectral norm (appendix line 4707). P_Theta = law of Theta.

Hypotheses.
- Generator (b,sigma,f,g) satisfies (H.1) in full (monotonicity, Lipschitz, integrability);
  alpha, beta_1, beta_2, G are "the constants" of (H.1)(1), L the constant of (H.1)(2). My
  reading: any choice of constants witnessing (H.1) for this generator works.
- The other generator (bar b, bar sigma, bar f, bar g) satisfies only (H.1)(3) (integrability):
  no monotonicity, no Lipschitz.
- N in N (any N >= 1, NOT only large N), lambda_0 in [0,1].
- (phi,psi,gamma), (bar phi, bar psi, bar gamma) in M^2(0,T; R^n x R^{n x d} x R^m);
  eta, bar eta in L^2(F_T;R^m); xi_0, bar xi_0 in L^2(F_0; R^m) as printed -- this is a typo
  (X_0 = xi_0 lives in R^n; Prop. 2.1 and Cor. 2.2 print R^n for xi_0); a faithful Lean must use
  R^n, and I count it as a printing slip, not a difference.
- (X,Y,Z,M) in S_N solves (2.2_lambda) [eq:MV-fbsde_exp_lambda] on pi_N with lambda = lambda_0,
  generator (b,sigma,f,g), data (phi,psi,gamma,eta,xi_0); (bar X,...,bar M) in S_N solves the same
  system with the barred generator and barred data. Note the system's frozen linear part
  (1-lambda) beta_1(-G^*Y), (1-lambda) beta_2 G X, (1-lambda) G X_N uses the SAME G, beta_1,
  beta_2 (those of the unbarred generator) in both equations.
- delta X = X - bar X etc., delta phi = phi - bar phi etc.

Quantifiers and constant. "for all eps_1, eps_2, eps_3 > 0" the inequality holds, with a constant
C_{(G,beta_1,beta_2,L)} "depending only on G, beta_1, beta_2, L". So: exists C (a function of
G, beta_1, beta_2, L only) such that for all N, lambda_0, data, solutions and eps's the inequality
holds. C must not depend on N, lambda_0, eps_i, alpha, T, the data or the solutions. As a
definition (a predicate), I expect C to be a parameter and the predicate to be the inequality;
whether the lemma's theorem then quantifies C correctly is the lemma's own review, but I note it.

Conclusion (the inequality; all expectations of squared norms; sums over i = 0..N-1):
 LHS = min{1,alpha} E|G dX_N|^2 + sum_i E[ beta_2 |G dX_i|^2 + beta_1(|G^* dY_i|^2 + |G^* dZ_i|^2) ] tau_N
 RHS = eps_1 E|G^* dY_0|^2 + (1/(4 eps_1)) E|d xi_0|^2 + eps_2 E|G dX_N|^2
       + (1/(4 eps_2)) E| lambda_0 (g(bar X_N, P_{bar X_N}) - bar g(bar X_N, P_{bar X_N})) + d eta |^2
       + sum_i E[ eps_2 |G dX_i|^2 + eps_3(|G^* dY_i|^2 + |G^* dZ_i|^2)
                  + (1/(4 eps_2) + tau_N) | lambda_0 (hat f(t_i) - bar f(t_i)) + d gamma_i |^2
                  + (1/(4 eps_3) + tau_N ||G||^2) | lambda_0 (hat b(t_i) - bar b(t_i)) + d phi_i |^2
                  + (1/(4 eps_3)) | lambda_0 (hat sigma(t_i) - bar sigma(t_i)) + d psi_i |^2 ] tau_N
       + C sum_i E[ |dX_i|^2 + |dY_i|^2 + |dZ_i|^2 ] tau_N^2,
 where hat h(t_i) = h(t_i, bar X_i, bar Y_i, bar Z_i, P_{(bar X_i, bar Y_i, bar Z_i)}) (UNBARRED
 generator at the BARRED solution) and bar h(t_i) = bar h(same arguments) (barred generator at
 the barred solution), h = b, sigma, f.
 Note: the 1/(4 eps_3) sigma-term IS part of the printed statement: in the LaTeX only the line
 break and alignment ("\\", "&\quad", lines 4278-4279) are commented out, not the term. The
 single-line rendering of the passage by `review read` makes it look as if the % swallowed the
 term; it does not. Norms: |G dX| Euclidean in R^m; |G^* dY| Euclidean in R^n; |G^* dZ| Frobenius
 of an n x d matrix; the sigma/psi term Frobenius n x d; ||G|| spectral.

Edge cases / Lean totalisation to watch: expectations of non-integrable functions (all terms are
integrable under the hypotheses, since S_N and M^2 give square integrability and (H.1)(3) +
Lipschitz give square integrability of the hat terms; bar terms by integrability of bar
generator? -- note (H.1)(3) for the barred generator only gives integrability at 0; the bar h at
bar Theta is not obviously square-integrable without a Lipschitz bound for bar h. If the Lean
expectation is a Bochner integral that returns 0 when not integrable, an RHS term may be 0 and the
statement change meaning. I note this as a point to check in Lean (whether the predicate adds an
integrability hypothesis or uses lintegral, etc.).) Division by eps_i: eps_i > 0 so fine.
Distributional terms P_{bar Theta_i}: law under P of the triple at t_i. Index ranges: X_N, Y_0
only at the indicated places; Z_N never appears.

Comparison (verdict recorded 2026-11-12T13:07:13Z):
# Comparison: MVFBSDE.StabAprioriEstimate vs the inequality of Lemma A.2 (line 4199)

The Lean is a predicate in (P, T, N, G, alpha, beta_1, beta_2, lam, gen, gen', s, s', xi_0, xi_0',
u, v, eps_1, eps_2, eps_3, C): exactly the lemma's displayed inequality. Hypotheses of the lemma
((H.1) for gen, integrability for gen', u, v solving the lambda-system, eps_i > 0) and the
quantifier on C ("depending only on G, beta_1, beta_2, L") are not part of this unit; they belong
to the theorem that uses it. So the unit covers the conclusion only (coverage partial).

Term by term, against my locked reading:
- LHS: ofReal(min 1 alpha) * E|G dX_N|^2 + sum_{i<N} (E[beta_2 |G dX_i|^2 + beta_1(|G^T dY_i|^2
  + |G^T dZ_i|^2)]) * tau. Matches (i ranges over Fin N, castSucc gives X_i, Y_i for i<N; Z_i
  for i<N).
- RHS: eps_1 E|G^T dY_0|^2 + (4 eps_1)^{-1} E|xi_0 - xi_0'|^2 + eps_2 E|G dX_N|^2
  + (4 eps_2)^{-1} E|lam(g - g')(bar X_N, law bar X_N) + (eta - eta')|^2: matches.
- Sum over i<N, times tau: eps_2|G dX_i|^2 + eps_3(|G^T dY_i|^2+|G^T dZ_i|^2)
  + ((4 eps_2)^{-1} + tau)|df_i|^2 + ((4 eps_3)^{-1} + tau ||G||^2)|db_i|^2 + (4 eps_3)^{-1}|dsigma_i|^2,
  with dh_i = lam (gen.h - gen'.h)(t_i, bar Theta_i, law bar Theta_i) + (source - source'): matches,
  including the sigma term (which IS printed; see reading) and the hat/bar convention (both
  generators at the barred solution v).
- C * sum_{i<N} E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] * tau^2: matches.
- Norms: G x via toEuclideanLin (Euclidean), G^T z via Mat.leftMul on Mat = Frobenius Euclidean
  space over index pairs, sigma/psi in Mat n d (Frobenius), ||G|| the L2 operator norm (same as
  specNorm). t_i = i T/N; tau = T/N. law = pushforward of P. All as the paper.
- No sigma-algebra enters this predicate (no measurability/adaptedness condition), so the known
  show-pitfall does not apply; I did not need the source text.

Representation choices (detail file): [0,oo]-valued expectations via lintegral; constants
through ENNReal.ofReal; xi_0 in R^n instead of the printed L^2(F_0;R^m) (a typo); Z indexed by
i<N only; laws as Measure.map (not restricted to P_2). None changes the meaning in the lemma's
setting, see detail.

Things I tried to break and did not: sign/index of each term; whether hat uses the unbarred
generator at the barred solution (yes); whether G^T vs G is put on the right component (G on X,
G^T on Y and Z: yes); the tau vs tau^2 factors; the 1/(4 eps) placements; the lam factor only on
the generator difference, not on the source difference (yes, as printed).

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Expectations are lower Lebesgue integrals of squared extended norms, valued in [0,oo]; the
   inequality is in [0,oo]. When all terms are finite (the paper's setting: S_N and M^2 give
   square-integrable dX, dY, dZ, dxi_0, d sources) this is the paper's real inequality. If a
   generator-difference term is not square integrable (possible for the barred generator, which
   only satisfies (H.1)(3)), the paper's right side is +oo or undefined and the Lean reads it as
   +oo, which is the natural extended reading; no Bochner-integral-of-non-integrable = 0 trap.
2. alpha, beta_1, beta_2, eps_i, C, tau enter through ENNReal.ofReal, which sends negatives to 0.
   In the lemma alpha, beta_i >= 0, eps_i > 0, tau = T/N > 0, so nothing is clipped; a negative C
   would be read as 0, which only strengthens the bound, so the theorem's "exists C" is not
   weakened by this.
3. xi_0, xi_0' : Omega -> R^n. The lemma prints L^2(F_0;R^m), a typo: X_0 = xi_0 with X in R^n;
   Prop. 2.1 / Cor. 2.2 print R^n.
4. Z is a grid process indexed by i < N (no value at t_N): the inequality never uses Z_N.
5. Laws are pushforward measures on the triple space (R^{n+m+md} with the paper's product inner
   product) and on R^n, not elements of P_2; for square-integrable random variables these are the
   paper's P_2 laws.
6. The spectral norm ||G|| is written inline as the L2 operator norm (identical to specNorm).
7. The predicate takes C, eps_i, G, alpha, beta_i as parameters; the lemma's quantifiers (for all
   eps_i > 0; C depending only on G, beta_1, beta_2, L) are the job of the lemma's theorem.

Coverage (recorded with the verdict): part of the claim, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T13:07:19Z): none on the definition. The author's account (READINGS row 34) matches my comparison: lower
integrals in [0,oo], coefficients by ofReal, one integral per printed expectation, hat and bar
at the second solution. Row 35 (a measurability hypothesis on the second generator in the
theorems) and row 40 (uniform constant) concern the lemma's theorem, not this predicate; I note
only that row 35 is an added hypothesis, which that theorem's own review must weigh.
