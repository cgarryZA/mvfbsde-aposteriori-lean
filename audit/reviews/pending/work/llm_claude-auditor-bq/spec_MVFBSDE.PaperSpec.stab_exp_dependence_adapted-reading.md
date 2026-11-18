# Reading: Proposition 2.1 (arXiv v3 line 1203) with the dependence of its constant per
# Remark 3.1 (line ~2140) and the proofs (my interpretation)

Setting as for Section 2: grid pi_N, driving martingale W with E_i[dW dW^*] = tau_N I_d,
generator (b, sigma, f, g) satisfying (H.1) with G, alpha, beta_1, beta_2, L. Adapted
coefficients (standing convention), for both generators.

Printed statement: there exist N_0 in N and C > 0 such that for all N >= N_0, all
lambda_0 in [0,1], every (X,Y,Z,M) in S_N solving the lambda_0-system (2.3) with generator
(b,sigma,f,g), sources (phi,psi,gamma) in M^2, eta in L^2(F_T), xi_0 in L^2(F_0;R^n), and
every (Xbar,...,Mbar) in S_N solving (2.3) with lambda_0, ANOTHER generator
(bbar,...,gbar) satisfying only (H.1)(3) (integrability; plus measurability), and sources
phibar..., etabar, xibar_0 (printed in L^2(F_0;R^m): a typo for R^n, since X_0 = xibar_0),
  max_i (E|X_i - Xbar_i|^2 + E|Y_i - Ybar_i|^2) + sum_i E|Z_i - Zbar_i|^2 tau_N
   + E|M_N - Mbar_N|^2
  <= C { E|xi_0 - xibar_0|^2 + E|lambda_0 (g - gbar)(Xbar_N, law) + eta - etabar|^2
   + sum_{i<N} ( E|lambda_0 (f - fbar)(t_i, Thetabar_i, law) + gamma_i - gammabar_i|^2
   + E|lambda_0 (b - bbar)(...) + phi_i - phibar_i|^2
   + E|lambda_0 (sigma - sigmabar)(...) + psi_i - psibar_i|^2 ) tau_N }.
Typesetting: the drift term prints "lambda_0(b - bbar + phi - phibar" with the parenthesis
not closed; Lemma A.2 and the proof write lambda_0(bhat - bbar) + delta phi, so I read the
parenthesis as closing after bbar, matching the f and sigma terms. A reading with lambda_0
multiplying (b - bbar + phi - phibar) differs when lambda_0 < 1; I take the lemma's reading
as the intended one, and note the other.

Note: the second generator is evaluated at Thetabar; both laws are of Thetabar.

Dependence (Remark 3.1 and the proofs): C depends only on T, alpha, beta_1, beta_2, L,
the spectral norm of G, the spectral norm of (G^*G)^{-1}G^* if m >= n and of (GG^*)^{-1}G
if n >= m; not explicitly on the dimensions m, n, d. The proof of Prop 2.1 also takes N_0
"depending only on the constants in (H.1)" (K_2 there). So the claim with dependence:
C (and N_0) are functions of the constants (T, L, G, alpha, beta_1, beta_2) only: uniform
over generators sharing these constants, over W, xi_0, the probability space and filtration,
the sources, lambda_0, N >= N_0, and the second generator. Order: N_0 and C chosen from the
constants, before the generator, W, the space, N, lambda_0 and all tuples.
Ambiguities: (i) whether the dependence also allows m, n, d (Remark 3.1 says "not
explicitly"; a statement in fixed dimensions with C depending on G is fine since G fixes
m, n but d is free: C must not depend on d unless through nothing; I read "not explicitly"
as a soft remark and would accept dependence through G only; dependence on d is an
over-reach of the Lean only if the remark is read strictly). (ii) Whether N_0 depending on
the constants is printed: it is in the proof (K_2), not in Remark 3.1, which speaks of C.
A Lean statement where N_0 depends on the generator is weaker than the proof's but matches
Remark 3.1's literal scope.
Adaptedness: the first generator satisfies (H.1) and is adapted; the second generator
satisfies (H.1)(3) and (convention) is adapted.
