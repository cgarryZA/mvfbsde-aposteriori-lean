# Comparison: stab_exp_adapted vs Proposition 2.1 (arXiv v3; journal 2.4), adapted coefficients

## The statement
For n, m, d > 0, T > 0, any probability space and filtration, any generator with the constants
G, alpha, beta_1, beta_2, L satisfying measurability, (H.1)(1), (H.1)(2), the coefficient part of
(H.1)(3) and adaptedness: there exist N_0 >= 1 and C > 0 such that for all N >= N_0, every
driving martingale W of pi_N, lam in [0,1], every u in S_N solving (2.3) with (gen, s, xi_0)
(s admissible, xi_0 in L^2(F_0)), every u' in S_N solving (2.3) with another generator gen'
(measurable, (H.1)(3) coefficient part, adapted) and data (s', xi_0'), errorSq(u, u') <= C {...}.

## Item by item
- Hypotheses on the first generator: (H.1) in full plus adaptedness (the convention). xi_0 of
  (H.1)(3) is quantified with the solution instead, as Prop 2.1 does. Matches.
- Second generator: (H.1)(3) coefficient part + adaptedness + measurability; no Lipschitz, no
  monotonicity. Matches my reading (adaptedness of both generators is what the convention and the
  proof's step E[Phi_i] = 0 need; measurability: representation, see common).
- Quantifiers: N_0, C after the generator, the space, the filtration and d; before N, lam, the
  solutions, the data and the second generator. As printed. N_0 >= 1 and C > 0: harmless (N_0 in
  N, C > 0 printed).
- W after N_0 and C: uniform over the grid's driving martingales; more than printed (W).
- Left side: errorSq = max over i in 0..N of (E|dX_i|^2 + E|dY_i|^2) + sum_{i<N} E|dZ_i|^2 tau_N +
  E|dM_N|^2. Matches.
- Right side: C times { E|dxi_0|^2 + E|lam (g - g')(X'_N, Law X'_N) + eta - eta'|^2 + sum_{i<N}
  [ E|lam (f - f')(t_i, Theta'_i, Law Theta'_i) + gamma_i - gamma'_i|^2 tau_N
  + E|lam (b - b')(t_i, ...) + phi_i - phi'_i|^2 tau_N + E|lam (sigma - sigma')(...) + psi_i -
  psi'_i|^2 tau_N ] }, all coefficients at the second solution. Matches, with the DRIFT term in
  reading (A): lam multiplies only b - b'. This is the corrected statement (the arXiv text leaves
  the parenthesis open; the journal's literal reading (B), with lam also multiplying
  phi - phi', is false: lam = 0, phi != phi', see my reading). The declaration is marked as a
  correction of clause 1, which is consistent.
- Expectations are lower integrals in [0, infinity]: a non-square-integrable term makes the right
  side infinite, as in the paper. No totalisation problem.
- Solution space on the grid (S): the Lean quantifies over more tuples; stronger.
- Vacuity: the hypotheses hold together, e.g. n = m = d = 1, G = 1, alpha = beta_1 = beta_2 = 1,
  b = -y, sigma = -z, f = x, g = x, deterministic, on a space carrying independent Rademacher
  variables (driving martingale sqrt(tau_N) times a Rademacher walk); solutions exist at lam = 0
  (linear system). Not vacuous.

## Verdict
Broader: the Lean claims the corrected Proposition 2.1 (drift reading A, both generators adapted)
for more tuples (grid-only martingale conditions), arbitrary filtrations, and with N_0, C uniform
in the driving martingale. Each extra is in the direction of a stronger claim and is supported
by the paper's proof as I read it.
