## Remark 4.3 (arXiv v3; journal Remark 4.6), l.3145-3234 (my reading): two assertions

Setting of Corollary 4.3 (S0, (H.1), (H.2), class C of measurable linear-growth functions,
Deep BSDE iterate (Xh^{y,z},Yh^{y,z},Zh^{y,z})), and N large enough that the discrete solution
(X^pi,Y^pi,Z^pi,M^pi) in S_N exists.

(Euler assertion) For any (y_0,(z_i)) in C:
  max_{i in {0..N}} (E|Xh_i - X^pi_i|^2 + E|Yh_i - Y^pi_i|^2)
  <= C { E|Yh_0 - Y^pi_0|^2 + sum_{i<N} E|Zh_i - Z^pi_i|^2 tau_N + E|M^pi_N|^2 }.
Derived from (H.1)(2) (Lipschitz), discrete Gronwall and Xh_0 = X^pi_0 = xi_0. The remark does not
state the quantifiers of C; I read: exists C (depending on L, T only, as the argument suggests),
for all (sufficiently large) N and all (y_0,z) in C. Only (H.1)(2) and the explicit Euler form are
used, so monotonicity and (H.2) are not needed for it.

(Loss assertion) With Z_bar_i as in Proposition 4.1:
  inf_{(y_0,z) in C} E|Yh_N - g(Xh_N, law Xh_N)|^2 = inf_{C} E_pi(Xh,Yh,Zh)
  <= C ( omega_bar(tau_N)^2 + R_pi(X,Y,Z)
         + inf_{(y_0,z) in C} { E|Yh_0 - Y_0|^2 + sum_{i<N} E|Zh_i - Z_bar_i|^2 tau_N } ).
Quantifiers: exists C (independent of N and of the class), for all sufficiently large N. The
first equality is the identity loss = E_pi for these iterates. The infima are over the class
(nonempty in practice; with an empty class both sides are +infty / undefined). The claim follows
from Theorem 3.1, the Euler assertion, triangle inequality and Proposition 4.1.
The closing sentence (what remains for convergence) is not a claim.
