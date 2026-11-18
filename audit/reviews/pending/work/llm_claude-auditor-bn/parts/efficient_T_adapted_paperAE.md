# Theorem 4.2, inequality (4.efficient_T) (line 2735), with the continuous error err

**Hypotheses.** Section 4 setting, (H.1)-(H.2), (X,Y,Z) the solution in M^2 (adapted
coefficients by convention).

**Claim.** There exist C > 0 and N_0 such that for all N >= N_0 and every (Xh,Yh,Zh) in S^0_N:
  err(Xh,Yh,Zh) <= C (omega_bar(tau_N)^2 + R_pi(X,Y,Z) + E_pi(Xh,Yh,Zh)).
C, N_0 independent of N and of the approximation. err is (4.1): continuous-time sup on the
closed subintervals, compared with Xh_i, no Xh_N / Yh_N, Z part as an integral against Zh_i.
E_pi is (1.2) (Mh = 0) with terms for initial, terminal, forward and backward residuals.
The trial class is all of S^0_N (adapted, square integrable, piecewise constant on the grid);
a smaller class would be narrower. I expect this inequality to be true (it follows from err <=
2(err_pi + R_pi) and the err_pi version).
