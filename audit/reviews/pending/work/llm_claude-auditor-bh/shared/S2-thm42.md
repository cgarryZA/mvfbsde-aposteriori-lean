## Theorem 4.2 (arXiv v3; journal Theorem 4.3), l.2725-2771 (my reading)

Setting S0; (H.1), (H.2); (X,Y,Z) in M^2 the solution of (1.1).
Claim: there exists C > 0 such that for all sufficiently large N and every triple
(Xh,Yh,Zh) in S^0_N (adapted, square-integrable, piecewise constant on pi_N; no equation is
required of it):
  (4.efficient_T)  err(Xh,Yh,Zh) <= C (omega_bar(tau_N)^2 + R_pi(X,Y,Z) + E_pi(Xh,Yh,Zh)),
  (4.reliable_T)   E_pi(Xh,Yh,Zh) <= C (omega_bar(tau_N)^2 + R_pi(X,Y,Z) + err(Xh,Yh,Zh)).
"Moreover": the same two estimates also hold with err replaced by err_pi:
  (a) err_pi <= C(omega_bar^2 + R_pi + E_pi), (b) E_pi <= C(omega_bar^2 + R_pi + err_pi).
Quantifiers: exists C, exists N_0, forall N >= N_0, forall (Xh,Yh,Zh) in S^0_N. C and N_0 do not
depend on N or on the triple. Whether the "Moreover" estimates use the same C is not said; one
C serving all four can always be taken (max), so the two readings are equivalent.
Constant dependence: see S5 (Remark 3.1).

My mathematical check of the printed claims (my interpretation, not the paper's):
- (4.efficient_T) with err: follows from (a) and err <= 2(err_pi + R_pi) (l.2790). Plausible.
- (4.reliable_T) with err, as printed, is false in general: err does not involve Xh_N or Yh_N
  (the closed last interval compares X_T, Y_T with Xh_{N-1}, Yh_{N-1}), while E_pi contains
  E|Yh_N - g(Xh_N, law Xh_N)|^2 and the last increments. Changing Yh_N alone (say Yh_N := Y-part
  shifted by a large constant k at the last grid point) leaves err, omega_bar, R_pi fixed and makes
  E_pi grow like k^2, so no C works. (Yh changed only at t_N stays in S^0_N.) The proof uses
  max over i in {0..N} of E|delta X_i|^2, E|delta Y_i|^2, i.e. err_pi-type terms. So I expect the
  printed (4.reliable_T) to be refuted and a corrected statement to use err_pi (that is (b)), or
  err augmented by the endpoint terms E|X_T - Xh_N|^2 + E|Y_T - Yh_N|^2.
- (a), (b) with err_pi: plausible as printed.
Edge cases: E_pi, err, err_pi are finite for elements of S^0_N under (H.1); max over t is a
supremum of a continuous function of t for the solution.
