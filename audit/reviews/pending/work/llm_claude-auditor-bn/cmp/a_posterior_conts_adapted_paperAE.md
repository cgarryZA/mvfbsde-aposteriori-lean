# Theorem 4.2 (whole) vs `a_posterior_conts_adapted_paperAE`

Conclusion, under one C > 0 and one N_0, for all N >= N_0 and all (Xh,Yh,Zh) in S^0_N:
 (a) errCont <= C(rho^2 + R_pi + estimator)      = (4.efficient_T) with err;
 (b) errGrid <= C(rho^2 + R_pi + estimator)      = (4.efficient_T) with err_pi ("Moreover");
 (c) estimator <= C(rho^2 + R_pi + errGrid)      = (4.reliable_T) with err_pi ("Moreover").
Missing: (d) (4.reliable_T) with the continuous error err.

My reading (locked) shows that (d) is false as printed: err does not contain Xh_N or Yh_N,
while the estimator does (forward residual at i = N-1, terminal term). Replacing Xh_N by
Xh_N + K e leaves errCont unchanged (the Lean `errCont` indeed reads only `Xh i.castSucc`,
`Yh i.castSucc`) and makes the estimator grow like K^2, for every N; the example in the common
block meets all hypotheses. So no Lean statement can carry (d) as printed; the Lean carries
exactly the three true inequalities, with the paper's quantifier order and quantities.
Everything else (hypotheses, quantities, trial class, C and N_0 before N and the approximation)
matches; see the common block.

Verdict: the statement is narrower than the printed theorem by one conjunct, which is false as
printed; the omission is the right one, but it is an omission, so coverage is partial.
