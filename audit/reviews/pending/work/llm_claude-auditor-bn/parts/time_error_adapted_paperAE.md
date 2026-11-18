# Proposition 4.1 (line 2666): time discretisation error

**Hypotheses.** The Section 4 setting; (H.1) and (H.2); (X,Y,Z) the solution of (1.1) in M^2;
Zbar_i as defined. (Adapted coefficients by convention.) No other hypothesis: no extra
moment of xi_0, no regularity of the solution, no structural condition.

**Quantifiers.** There is C > 0 (independent of N; its dependence is the subject of Remark 3.1,
a separate unit) and a threshold N_0 such that for every N >= N_0 ("all sufficiently large N"):

  max_{i in {0..N}} (E|X_{t_i} - X^pi_i|^2 + E|Y_{t_i} - Y^pi_i|^2)
  + sum_{i<N} E|Zbar_i - Z^pi_i|^2 tau_N + E|M^pi_N|^2  <=  C (omega_bar(tau_N)^2 + R_pi(X,Y,Z)),

where (X^pi, Y^pi, Z^pi, M^pi) in S_N is the solution of (2.1) on pi_N (unique for large N).
C and N_0 may depend on the data of the problem (generator, xi_0, the solution, omega_bar, the
Brownian setting) but not on N. The max on the left includes i = N; the M^pi term is the value
at T. A version that asserts the inequality for every solution in S_N (rather than "the")
covers the printed claim; one that requires existence/uniqueness as a hypothesis would be
narrower unless that is provable. Equality of (1.1) at each t a.s.
