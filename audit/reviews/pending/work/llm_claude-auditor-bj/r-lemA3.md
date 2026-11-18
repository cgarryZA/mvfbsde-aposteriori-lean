# Reading: Lemma A.3 (arXiv v3, l.5429)

My interpretation. Setting (Section 4, l.2373ff): W a d-dimensional Brownian motion, F the
augmented filtration of W and an independent F_0; ONE W serving every grid; generator
(b,sigma,f,g) satisfies (H.1) and (H.2) (modulus omega-bar : [0,oo] -> [0,oo], increasing,
vanishing and continuous at 0, |phi(t,.) - phi(s,.)| <= omegabar(|t-s|) for phi = b, sigma, f).
xi_0 the initial datum (H.1)(3). (X,Y,Z) in M^2 the solution of the continuous MV-FBSDE (1.1)
(the paper asserts existence and uniqueness; the lemma takes it as given).
Given: N in N (any, no largeness); Zb_i = tau^{-1} E_i int_{t_i}^{t_{i+1}} Z_s ds for i<N;
Zb a cadlag (step) extension on pi_N; (Xp,Yp,Zp,Mp) in S_N a solution (any) of (2.1) on pi_N
(lambda=1, no perturbations, same generator, same xi_0, same W); dX = X - Xp, dY = Y - Yp,
dZ = Zb - Zp (evaluated at grid times: dX_i = X_{t_i} - Xp_i, dZ_i = Zb_i - Zp_i, i<N).
Claim: for all eps1, eps2 > 0 there is C, depending only on eps1, eps2 and the constants of
(H.1) (T, alpha, beta1, beta2, G, L), such that
 alpha E|G dX_N|^2 + sum_{i<N} E[ beta2 |G dX_i|^2 + beta1(|G^* dY_i|^2 + |G^* dZ_i|^2) ] tau
 <= sum_{i<N} E[ eps1(|dY_i|^2 + |dZ_i|^2) + eps2 |dX_i|^2 ] tau + C(omegabar(tau)^2 + R_pi(X,Y,Z))
    + C tau^{1/2} ( sum_{i<N} E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau + E|Mp_N|^2 ).
Order: printed "Let ... N ... solution. Then for all eps1, eps2 > 0, [ineq], where C depends only
on eps1, eps2 and the constants in (H.1)". So C = C(eps1, eps2, H.1 constants): uniform in N,
in the scheme solution, in xi_0, in omegabar. The weakest fair reading: forall eps1 eps2 > 0
exists C (allowed to depend on everything fixed before N: generator, xi_0, omegabar, the
continuous solution) such that forall N, forall scheme solutions in S_N, the bound. A reading
with C depending on N contradicts the text.
R_pi (eq. (4.3)): max_{i<N} sup_{t in [t_i,t_{i+1}]} (E|X_t - X_i|^2 + E|Y_t - Y_i|^2) +
sum_{i<N} E int_{t_i}^{t_{i+1}} |Z_t - Zb_i|^2 dt. omegabar(tau)^2 may be +infinity (trivial).
S_N on the whole interval: step processes adapted at every t, Mp an F-martingale on [0,T] with
Mp W^* an F-martingale; in the Brownian filtration this forces Mp = 0 (left-continuous
filtration). Scheme solutions in this space may fail to exist; the lemma is then vacuous for
that N, which is the literal paper's problem, not a statement defect.
Adaptedness of coefficients: not printed (convention: standing).
