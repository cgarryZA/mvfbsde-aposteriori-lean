# Comparison: rmk42_rhs_vanishing vs Remark 4.2

Lean: in every d-dimensional Brownian setting (filtration: augmented right-continuous filtration
of F_0 and W, F_0 independent of W), for every xi_0 and generator with AssumptionH1, every
modulus rho with TimeRegularity (monotone, rho(0) = 0, continuous at 0, the a.s. time bound for
b, sigma, f at all states and laws in P_2), every solution (X, Y, Z) of (1.1) (SolvesMVFBSDE:
X, Y in M^2, Z an Ito integrand, the integral equations a.s. at every t), and every real C:
C (rho(T/N)^2 + R_pi(X,Y,Z)) -> 0 as N -> infinity, in [0, infinity].

Matches: the setting of Section 4; (H.1) and (H.2); R_pi exactly as (4.3) (sup over
t in [t_i, t_{i+1}] in ENNReal, so no trivialisation; Zbar_i the conditional time average);
tau_N = T/N, limit N -> infinity; the vanishing of both omegabar(tau_N) and R_pi, combined as the
right-hand side of (4.4)-(4.5). Any solution rather than the unique one: stronger, harmless.

Representation choices: the two vanishing claims are stated as the vanishing of the right-hand
side C(omegabar(tau_N)^2 + R_pi) for every C, which is equivalent to the vanishing of both terms
(nonnegative) and makes the constant of Theorem 4.2 arbitrary; values in [0, infinity].

Not stated (Remark 4.2): the first-order rate "under suitable structural conditions"
(unspecified, so not statable as printed), and the conclusion "hence the estimator effectively
measures the accuracy ... for all sufficiently small stepsizes" (heuristic, "suggest").
Caveat: universal over Brownian settings and solutions; if none exist the statement is empty,
but the paper asserts existence (Section 4), so this is the paper's form.

Verdict: faithful with representation choices; coverage partial.
