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
