# Remark 4.1, decoupling-field rate vs `rmkR_rate_decoupling_paperAE`

Additional hypotheses: U : R x R^n x Measure(R^n) -> R^m, V similarly to R^{m x d}, with
 - for every t in [0,T], Y_t = U(t, X_t, law X_t) a.s. and Z_t = V(t, X_t, law X_t) a.s.
   (the printed "for all t", read a.s. as the paper's convention);
 - one K with |U(t,x,mu) - U(s,x,mu)| <= K|t-s|^{1/2} and the same for V, for t, s in [0,T],
   all x, mu in P_2 (the exponent is the real 1/2: the tool's totalisation note shows `1 / 2`
   as a division in R, so this is rpow, not the natural-number power 0);
 - one K with |U(t,x,mu) - U(t,x',mu')| <= K(|x-x'| + W_2(mu,mu')) and the same for V, for
   t in [0,T], mu, mu' in P_2.
This is the plain reading of the two bullets (constants uniform). U, V are deterministic as
printed; their values off P_2 or off [0,T] are unconstrained and unused (law X_t is in P_2 for
the solution). No measurability of U, V is assumed (none is printed).
Conclusion: exists C > 0, N_0, for all N >= N_0, R_{pi_N} <= C tau_N: R_pi = O(tau_N).
Hypotheses otherwise as in the common block, including (H.2) (the remark's setting: the
preceding sentence is under (H.1)-(H.2)).
