# Theorem 4.2 (line 2725), the whole statement

**Hypotheses.** Section 4 setting, (H.1)-(H.2), (X,Y,Z) the solution in M^2. (Adapted
coefficients by convention.)

**Quantifiers.** There is C > 0 such that for all sufficiently large N (one N_0) and every
(Xh,Yh,Zh) in S^0_N, both
 (4.efficient_T) err(Xh,Yh,Zh) <= C (omega_bar(tau_N)^2 + R_pi + E_pi(Xh,Yh,Zh)),
 (4.reliable_T)  E_pi(Xh,Yh,Zh) <= C (omega_bar(tau_N)^2 + R_pi + err(Xh,Yh,Zh)),
and ("Moreover") the same two with err replaced by err_pi. C and N_0 do not depend on N or on
the approximation; they may depend on the problem data.

**My assessment of the printed claim (my own analysis).** (4.efficient_T) with err, and both
inequalities with err_pi, are consistent with the proof. **(4.reliable_T) with err, read
literally, is false.** err does not involve Xh_N or Yh_N (its sup over [t_{i}, t_{i+1}]
compares X_t with Xh_i, i < N), whereas E_pi does: the forward residual at i = N-1 contains
Xh_N with coefficient 1 and the terminal term contains Yh_N. Fix any approximation and replace
Xh_N by Xh_N + K e (K a constant): err is unchanged and E_pi >= (K - const)^2 -> infinity, for
every N. A non-degenerate instance satisfying (H.1)-(H.2): n = m = d = 1, G = 1, b = sigma = 0,
f(x,y,z,mu) = x, g(x,nu) = x (alpha = 1, beta_1 = 0, beta_2 = 1), solution X = xi_0,
Y_t = (1 + T - t) xi_0, Z = 0. The proof's slip is bounding max_{i in {0..N}} E|delta X_i|^2 by
err. An alternative reading that rescues it (err with the piecewise-constant extension Xh_t,
so that t = T meets Xh_N) is not what the formula prints (it prints Xh_i).
So a faithful formalisation of the whole theorem must refute (4.reliable_T) with err, or state
the rest and say that this inequality is missing; a statement that asserts it as printed would
be false. Expected faithful content: efficient with err, efficient with err_pi, reliable with
err_pi; reliable with err refuted (or corrected, e.g. by adding the endpoint term).
