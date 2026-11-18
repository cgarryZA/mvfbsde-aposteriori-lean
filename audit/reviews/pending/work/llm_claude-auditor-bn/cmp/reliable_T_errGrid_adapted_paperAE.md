# (4.reliable_T) vs `reliable_T_errGrid_adapted_paperAE`

Conclusion: exists C > 0, N_0, for all N >= N_0 and all (Xh,Yh,Zh) in S^0_N:
estimator <= C(rho(tau_N)^2 + R_pi + errGrid). This is (4.reliable_T) with err replaced by
err_pi, i.e. the reliable half of the "Moreover" sentence of Theorem 4.2; errGrid is (4.2)
exactly (max over i in {0..N}, Z part via Zbar_i and tau_N).

The passage of this claim is the display (4.reliable_T) with the continuous error err. Read
literally that display is false (locked reading: err ignores Xh_N, Yh_N, E_pi does not; the
example of the common block meets all hypotheses). The Lean states the version the paper itself
prints in its "Moreover" sentence, which is consistent with the paper's proof. Hypotheses,
quantities and quantifier order as printed (common block).

So the statement is the printed claim with a correction: err replaced by err_pi, the error
quantity the paper itself offers for the same estimate. It does not state the err version and
does not imply it (errGrid is not bounded by a multiple of errCont, because errGrid contains
i = N); nor does it refute it.
