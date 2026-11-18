# Unit spec:MVFBSDE.PaperSpec.a_prior_time_error_literal_adapted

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

## Common setting (my reading of the paper; arXiv v3 line numbers)

Notation paragraph (l.729ff): T>0; complete probability space with a complete, right-continuous
filtration F=(F_t)_{t in [0,T]}, in general larger than that of the driving noise. Equalities of
random quantities are P-a.s. Grid pi_N: t_i = i T/N, i in {0..N}; E_i = E[. | F_{t_i}];
Delta U_i = U_{t_{i+1}} - U_{t_i}; U_i = U_{t_i}. L^2(G;R^k): G-measurable square-integrable.
M^2(0,T;R^k): "F-adapted R^k-valued square integrable process" (whether square integrability
is E int |U|^2 dt < oo or E|U_t|^2 < oo for every t is not said; the paper only evaluates the
processes phi, psi, gamma at grid times, and writes E|phi_i|^2, which suggests the latter; I take
either as acceptable, but a reading in which E|phi_{t_i}|^2 may be infinite and a Lean
totalisation then turns it into 0 would not be acceptable).

Driving martingale W (l.865-869): "a given (possibly piecewise-constant) martingale process"
W in M^2(0,T;R^d), satisfying E_i[Delta W_i Delta W_i^*] = tau_N I_d for all i < N. It is
introduced inside "For each N in N, consider ... on pi_N ... where ... W is a given ...
martingale". The condition depends on N through tau_N and the grid. Remark 2.1 speaks of a
"discrete-time martingale (W_i)", of Gauss-Hermite / Bernoulli increments; the Notation paragraph
speaks of "the martingale W in (2.1)" (singular). My reading: the text supports BOTH
 (a) one W per grid, W^(N), each a martingale on [0,T] for F (possibly piecewise constant on
     pi_N) meeting the moment condition on its own grid; and
 (b) one W serving every grid (e.g. Brownian motion), meeting the condition for every N.
"possibly piecewise-constant" makes (a) the more natural reading (a piecewise-constant martingale
cannot meet the condition on all finer grids), but (b) is a special case of (a) (take
W^(N)=W). W is part of the setting, fixed before each statement, so on the WEAKEST reading the
constants N_0, C may depend on W (or the family (W^(N))). The proof of Prop 2.1 (appendix,
l.~4715, 5037) and Prop 2.4's proof say N_0 and C depend only on the constants of (H.1), i.e.
the intended reading is uniform in W; but the statement does not say so, so uniformity in W is
a stronger reading, not the weakest. For a refuted statement, the fair target is: W (or the
family) fixed first, constants afterwards; a single W for all grids is a further-weakened but
still fair special case (it is an instance of (a)).

Generator (H.1, l.~932): b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md})
-> R^n, R^{n x d}, R^m; g : Omega x R^n x P_2(R^n) -> R^m; "measurable functions" ("possibly
random"). (1) monotonicity with full-rank G in R^{m x n}, alpha, beta1, beta2 >= 0, alpha+beta1>0,
beta1+beta2>0, beta1>0 if m<n, alpha>0 and beta2>0 if m>n, inequality in expectation for all
L^2(F) triples, for a.s. omega and all t (the "for a.s. omega" is incoherent with an expectation
statement; any reading as an expectation inequality for all t and all L^2(F) inputs is fair);
(2) Lipschitz in (theta, mu) with W_2, a.s. omega, all t; (3) integrability: xi_0 in L^2(F_0),
b(.,.,0,delta_0), sigma(.,.,0,delta_0), f(.,.,0,delta_0) in M^2 and g(.,0,delta_0) in
L^2(F_T). (3) implies adaptedness only at the zero argument; the printed text does NOT require
the coefficients to be adapted (progressively measurable) in general. The owner's convention:
adaptedness is a standing assumption; units "_adapted" take it.

Solution space S_N (Definition 2.1, l.1093ff): 4-tuples (X,Y,Z,M) in M^2(0,T; ...) "defined on
pi_N", constant on [t_i,t_{i+1}) for i<N (value at T = value at t_N free), M_0 = 0, M a
martingale strongly orthogonal to W, footnote: (M_t W_t^*)_{0<=t<=T} is a martingale. Read
literally (and this is what my units are about): adaptedness, martingale property and the
orthogonality hold for the filtration F on the WHOLE interval [0,T] (all s <= t in [0,T]), not
only at grid times. Square-integrable values. A solution in S_N: satisfies the scheme at grid
times (equalities a.s.).

Scheme (2.3) (eq:MV-fbsde_exp_lambda, l.1145): for i<N,
 Delta X_i = [(1-l)beta1(-G^* Y_i) + l b(t_i,Th_i,Law Th_i) + phi_i] tau
           + [(1-l)beta1(-G^* Z_i) + l sigma(t_i,Th_i,Law Th_i) + psi_i] Delta W_i,
 Delta Y_i = -[(1-l)beta2 G X_i + l f(t_i,Th_i,Law Th_i) + gamma_i] tau + Z_i Delta W_i + Delta M_i,
 X_0 = xi_0, Y_N = (1-l) G X_N + l g(X_N, Law X_N) + eta;
with (phi,psi,gamma) in M^2(0,T; R^n x R^{n x d} x R^m), eta in L^2(F_T;R^m). (In the first two
lines the products: G^* Y_i in R^n, G^* Z_i in R^{n x d}.) Note gamma_i term for f; (2.1) is the
case l=1, phi=psi=gamma=0, eta=0.
