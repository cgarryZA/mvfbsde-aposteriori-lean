## Proposition 4.1 (arXiv v3; journal Proposition 4.2), l.2666-2717 (my reading)

Setting: that of Section 4 (S0). Hypotheses: (H.1) and (H.2). (X,Y,Z) in M^2 the solution of
(1.1). For each N, i < N, Z_bar_i = tau_N^{-1} E_i[int_{t_i}^{t_{i+1}} Z_s ds].
Conclusion: there exist C > 0 and N_0 such that for all N >= N_0 (for which the discrete solution
(X^pi,Y^pi,Z^pi,M^pi) in S_N of (2.1) on pi_N exists and is unique, Theorem 2.5):
  max_{i in {0..N}} (E|X_{t_i} - X^pi_i|^2 + E|Y_{t_i} - Y^pi_i|^2)
  + sum_{i=0}^{N-1} E|Z_bar_i - Z^pi_i|^2 tau_N + E|M^pi_N|^2
  <= C (omega_bar(tau_N)^2 + R_pi(X,Y,Z)).
Quantifiers: exists C, (exists N_0,) forall N >= N_0. C does not depend on N. Within the
statement C may depend on all fixed data (generator, xi_0, omega_bar, T, the solution); the
footnote sends to Remark 3.1 for its dependence (S5). The printed text does not say what N_0
depends on.
Every term on the left: max over all grid indices including i = N; Z sum over i < N; terminal
orthogonal martingale M^pi_N. Right: omega_bar squared at tau_N, plus the regularity term R_pi.
A Lean statement may give the bound for the discrete solution named as the unique one, or for
every discrete solution in S_N (equivalent once uniqueness holds).
