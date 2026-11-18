# Unit spec:MVFBSDE.PaperSpec.wp_bwd_imp_literal

# Reading: Theorem 2.5 (arXiv v3, l.1482; journal Theorem 2.8)

My interpretation. Setting: common setting. Hypothesis: (H.1) for (b,sigma,f,g), with its
xi_0 in L^2(F_0;R^n) from (H.1)(3) fixed. Claim: there is N_0 such that for every N >= N_0,
the scheme (2.1) on pi_N (i.e. (2.3) with lambda = 1, phi=psi=gamma=0, eta=0, X_0 = xi_0,
Y_N = g(X_N, Law X_N), driving martingale W) has a solution in S_N and any two solutions in S_N
agree. "for all sufficiently large N" = exists N_0 forall N >= N_0. N_0 may depend on the
setting data (generator, xi_0, T, dims; on the weakest reading the driving martingale(s)).
W: per grid (family fixed in the setting) or a single W for all grids; for a refuted clause the
weakest fair reading is W (family) fixed first, N_0 after; restricting to a single W for all
grids is a weaker, still fair claim (special case).
S_N on the whole interval: existence must produce step processes with M an F-martingale on all
of [0,T] and M W^* an F-martingale on [0,T] -- stronger than the grid-time conditions that the
Kunita-Watanabe construction (Lemma 2.3 proof) naturally yields; under this literal reading the
existence half can fail (e.g. a left-continuous filtration where a step martingale must be
constant), which is a defect of the literal reading of Definition 2.1, not of the paper's
intended discrete object.
Adaptedness: not printed; without it, existence can fail (a coefficient that is not
F_{t_{i+1}}-measurable cannot match adapted increments). Convention: standing.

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
