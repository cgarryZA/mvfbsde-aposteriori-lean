# Reading: the stability property of Proposition 2.1 with given N_0 and C, adapted coefficients

The unit's name suggests a predicate of (N_0, C) (and the data) saying: for all N >= N_0 ... the
estimate holds with constant C - i.e. Prop 2.1's conclusion after "there exist N_0, C", in the
version with adapted coefficients (the owner's standing convention). It is used in Prop 2.1 and
in Prop 2.4 (where N_0 is "the natural number in Proposition 2.1").

## The stability estimate of Proposition 2.1 (my reading)

Setting: (H.1) for the generator (b, sigma, f, g) with constants G, beta_1, beta_2 (and alpha, L);
uniform grid pi_N, tau_N = T/N; noise W in M^2 a martingale with E_i[Delta W_i Delta W_i^*] =
tau_N I_d; filtration F complete, right-continuous; S_N as in Definition 2.1.

Quantifiers as printed: there EXIST N_0 in N and C > 0 such that FOR ALL N >= N_0, lambda_0 in
[0, 1], all (X, Y, Z, M) in S_N solving (2.3) with lambda = lambda_0, generator (b, sigma, f, g)
and SOME sources (phi, psi, gamma) in M^2, eta in L^2(F_T; R^m), xi_0 in L^2(F_0; R^n), and all
(Xb, Yb, Zb, Mb) in S_N solving (2.3) with lambda = lambda_0, ANOTHER generator (bb, sb, fb, gb)
satisfying only (H.1)(3) (integrability), and SOME sources (phib, psib, gammab) in M^2,
etab in L^2(F_T), xib_0 in L^2(F_0; R^m) [sic: R^m printed, should be R^n since X_0 = xi_0 is in
R^n; I read it as R^n], the estimate holds:

LHS = max_{i in 0..N} ( E|X_i - Xb_i|^2 + E|Y_i - Yb_i|^2 ) + sum_{i=0}^{N-1} E|Z_i - Zb_i|^2 tau_N
      + E|M_N - Mb_N|^2
RHS = C { E|xi_0 - xib_0|^2 + E| lambda_0 (g(Xb_N, Law Xb_N) - gb(Xb_N, Law Xb_N)) + eta - etab |^2
      + sum_{i=0}^{N-1} ( E| lambda_0 (f - fb)(t_i, Thb_i, Law Thb_i) + gamma_i - gammab_i |^2 tau_N
      + E| DRIFT |^2 tau_N + E| lambda_0 (sigma - sb)(t_i, Thb_i, Law Thb_i) + psi_i - psib_i |^2 tau_N ) }
with Thb_i = (Xb_i, Yb_i, Zb_i); the generator differences are evaluated along the SECOND
solution (bar), with the law of the second solution.

DRIFT printing: arXiv v3 prints "lambda_0 ( b(..) - bb(..) + phi_i - phib_i" with the parenthesis
opened and never closed. Two readings:
 (a) lambda_0 (b - bb) + phi_i - phib_i (parallel to the f, sigma, g terms; what the proof
     appendix's notation suggests);
 (b) lambda_0 (b - bb + phi_i - phib_i) (closing at the end; this is what the journal prints - I
     checked the journal page: the parenthesis closes after phib_i).
 Reading (b) is a different and stronger claim (at lambda_0 = 0 it drops phi - phib from the
 bound) and is presumably false; reading (a) is the intended one. A faithful formalisation must
 say which it states; the arXiv text read literally is unbalanced, the journal's literal text is (b).

Constants: N_0 and C are chosen BEFORE N, lambda_0, the solutions, the second generator and all
sources, so they are uniform over all of them (they may depend on the first generator, T, and
the setting (W, F, n, m, d), not on the second generator or sources). Prop 2.4 later states its
c_0 depends only on T, L, G, alpha, beta_1, beta_2, which the paper derives from C, but Prop 2.1
itself does not print what C depends on.

Second generator: only (H.1)(3) is printed (b(., ., 0, delta_0) in M^2 etc., gb(., 0, delta_0) in
L^2(F_T)); no monotonicity, no Lipschitz, no measurability or adaptedness printed. Under the
owner's standing convention (coefficients adapted) one may read adaptedness as applying to every
generator, the second included; the printed text supports only (H.1)(3). Whether the Lean
requires the second generator to be adapted is a point to compare: requiring it is narrower than
the printed list, but within the standing convention.

Solutions: both in S_N (Definition 2.1 printed: M a martingale on [0, T], strongly orthogonal to
W, M_0 = 0; or the grid version, which contains it). Same lambda_0 for both; same G, beta_1,
beta_2 (from the first generator) in the lambda-terms of both systems. The xi_0 of the first
system is a free variable here (not the fixed one of (H.1)(3)).

What I expect the predicate to fix: the first generator, its G, beta_1, beta_2, N_0, C, the
setting. What it should quantify universally: N >= N_0, lambda_0 in [0,1], both solutions, all
sources of both, both initial conditions, the second generator (subject only to (H.1)(3), and,
under the convention, adaptedness). "Adapted" in the name: the paper's claim under the standing
convention; adaptedness of the FIRST generator is a hypothesis of Prop 2.1 under the convention;
adaptedness required of the SECOND is a further restriction (see above).
