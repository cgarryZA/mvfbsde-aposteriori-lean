# Reading: the conclusion of Proposition 2.1 (stab_exp) under adapted coefficients, uniform form —
# my interpretation

Setting: generator (b,sigma,f,g) satisfying (H.1) (and, as standing assumption, adapted); constants
beta_1, beta_2, G from (H.1)(1). Quantifiers as printed:
EXISTS N_0 in naturals and C > 0 such that FOR ALL N >= N_0, lambda_0 in [0,1], all (X,Y,Z,M) in S_N
solving (2.3) [eq:MV-fbsde_exp_lambda] on pi_N with lambda = lambda_0, generator (b,sigma,f,g) and some
(phi,psi,gamma) in M^2, eta in L^2(F_T;R^m), xi_0 in L^2(F_0;R^n), and all (Xbar,...,Mbar) in S_N
solving (2.3) with lambda_0, ANOTHER generator (bbar,...,gbar) satisfying (H.1)(3) only (integrability;
no monotonicity/Lipschitz; under the standing assumption also adapted), and some (phibar,psibar,
gammabar) in M^2, etabar in L^2(F_T;R^m), xibar_0 in L^2(F_0; R^m [sic, should be R^n]):
  max_i (E|X_i - Xbar_i|^2 + E|Y_i - Ybar_i|^2) + sum_{i<N} E|Z_i - Zbar_i|^2 tau_N + E|M_N - Mbar_N|^2
  <= C { E|xi_0 - xibar_0|^2 + E|lambda_0 (g - gbar)(Xbar_N, P_{Xbar_N}) + eta - etabar|^2
        + sum_{i<N} ( E|lambda_0 (f - fbar)(t_i, Thetabar_i, P) + gamma_i - gammabar_i|^2 tau_N
        + E|DRIFT TERM|^2 tau_N + E|lambda_0 (sigma - sigmabar)(t_i, Thetabar_i, P) + psi_i - psibar_i|^2 tau_N ) }.
Here max over i in {0..N}, Thetabar_i = (Xbar_i, Ybar_i, Zbar_i).
DRIFT TERM: the printed parenthesis is unclosed: "lambda_0( b - bbar + phi_i - phibar_i". Readings:
(a) lambda_0 (b - bbar) + phi_i - phibar_i (parallel to the f, sigma, g terms and the proof);
(b) lambda_0 (b - bbar + phi_i - phibar_i). The journal version prints one of these differently.
Uniformity: N_0 and C come first, so they may depend only on the generator (b,sigma,f,g) (and T, W?,
the dimensions), NOT on N, lambda_0, the second generator, the data, or the solutions. Whether C may
depend on W/filtration: the paper does not say; Remark 3.1 says the related constant depends only on
T, alpha, beta_1, beta_2, L, |G|, ... suggesting no dependence on W.
Implicit: the two solutions live on the same pi_N, same W, same filtration. The xi_0 in (2.3) for the
first solution is the one printed with the data. N_0 is used later (Prop 2.4).
"Uniform" form = this quantifier order (N_0, C before everything else).
