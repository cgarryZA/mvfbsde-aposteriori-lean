# Comparison: stab_exp_dependence_adapted vs Proposition 2.1 with Remark 3.1

Lean: for all n, m > 0, T > 0, G, alpha, beta_1, beta_2, L there is C > 0 with
UniformStabilityAdapted: for every d > 0, probability space, filtration and generator that is
measurable, satisfies MonotonicityH1 (G, alpha, beta_1, beta_2, with the sign/rank conditions),
LipschitzH1 (L), the coefficient part of (H.1)(3) and is adapted, there is N_0 >= 1 such that
StabilityFromAdapted holds with C: for all N >= N_0, every grid driving martingale W, every
lambda in [0,1], every grid tuple u in InSN solving (2.3) with (gen, s, xi_0), xi_0 in
L^2(F_0;R^n), and every u' in InSN solving (2.3) with a second generator gen' (measurable,
coefficient integrability, adapted), sources s', xi_0' in L^2(F_0;R^n): errorSq(u,u') <= C x
{E|xi_0-xi_0'|^2 + E|lambda(g-g')(X'_N, law) + eta - eta'|^2 + sum_i (E|lambda(f-f')(t_i,
Theta'_i, law) + gamma_i - gamma'_i|^2 + same for b with phi, sigma with psi) tau_N}.

Matches:
- Hypotheses on both generators, adaptedness by convention; second generator only (H.1)(3)
  plus measurability; xi_0, xi_0' arbitrary; lambda_0 in [0,1]; all sources.
- Both sides of the inequality term by term, the second generator and the laws at Thetabar.
- Order: C depends only on (n, m, T, G, alpha, beta_1, beta_2, L): independent of d, the space,
  the filtration, W, the generator beyond its constants, N, lambda_0 and the tuples. This is
  the dependence the proofs use ("depending only on the constants in (H.1)", Proposition 2.4's
  T, L, G, alpha, beta_1, beta_2) and Remark 3.1's independence of d.
- Values in [0, infinity]: errorSq and meanSq are lintegrals and a supremum in ENNReal, so no
  totalisation issue; the bound is the paper's (an infinite right side is +infinity in both).

Differences:
1. Space and driver: the Lean quantifies over the grid space InSN (grid adaptedness, M a grid
   martingale strongly orthogonal to W at grid times) and every grid driving martingale W,
   uniformly; the printed statement is over the literal S_N with W fixed in the setting. The
   grid space contains the grid values of literal members, and a driver on [0,T] gives a grid
   driving martingale, so the Lean is stronger (broader).
2. N_0 may depend on the generator and the space (chosen after them); the paper's proof makes it
   depend only on the constants (K_2), Remark 3.1 speaks only of C. The Lean states Remark 3.1's
   scope, not the proof's stronger uniformity of N_0. Not a defect against the printed text.
3. Remark 3.1's finer dependence (through the spectral norms of G and of its one-sided
   inverses only, not explicitly on m, n) is not stated: the Lean lets C depend on G entirely
   and on n, m. That is weaker than Remark 3.1 read strictly, and equal to the "constants of
   (H.1)" dependence the proofs use.
4. Representation choices: the unclosed parenthesis of the drift term is read as
   lambda_0(b - bbar) + phi - phibar, as in Lemma A.2 and in the f and sigma terms; xibar_0 in
   L^2(F_0;R^m) is read as R^n (a typo: X_0 = xibar_0).

Verdict: broader (grid space, all drivers, uniformity of C over spaces and dimension d),
coverage full for Proposition 2.1; Remark 3.1's dependence through norms and the proof's
uniform N_0 are not stated (the comparison says so).
