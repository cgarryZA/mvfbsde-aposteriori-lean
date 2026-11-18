# Theorem 4.2, (4.reliable_T) (line 2744) — this unit carries it with err_pi ("Moreover")

**Hypotheses.** Section 4 setting, (H.1)-(H.2), (X,Y,Z) the solution (adapted coefficients by
convention).

**The printed inequality** is E_pi <= C(omega_bar(tau_N)^2 + R_pi + err) with err the
continuous error (4.1). By the "Moreover" sentence it also holds with err_pi (4.2). Read
literally the err version is false (see the Theorem 4.2 reading: err does not see Xh_N, Yh_N,
while E_pi does; shifting Xh_N by a constant blows E_pi up while err stays fixed). The err_pi
version is consistent: err_pi contains i = N, and by Pythagoras
E int |Z_t - Zh_j|^2 dt = E int |Z_t - Zbar_j|^2 dt + tau E|Zbar_j - Zh_j|^2, so
err <= 2(err_pi + R_pi) style bounds and the proof's estimates of A_i, B_i give it.

**Claim to compare against (err_pi version).** There are C > 0 and N_0 with: for every
N >= N_0 and every (Xh,Yh,Zh) in S^0_N,
  E_pi(Xh,Yh,Zh) <= C (omega_bar(tau_N)^2 + R_pi(X,Y,Z) + err_pi(Xh,Yh,Zh)).
With err_pi exactly (4.2): max over i in {0..N} including N, Z part via Zbar_i and tau_N.
A Lean statement of this with err_pi covers the "Moreover" half of (4.reliable_T) and is a
correction relative to the err version of the printed display; it does not cover the err
version (which is false).
