## Corollary 4.3 (arXiv v3; journal Corollary 4.5), l.3023-3129 (my reading)

Setting S0; (H.1), (H.2); a class C = Y x prod_{i<N} Z_i of measurable functions y_0: R^n -> R^m,
z_i: R^n -> R^{m x d}, all of linear growth (|h(x)| <= c(1+|x|), the constant c possibly
depending on the function). For (y_0,(z_i)) in C, the Deep BSDE iterate (4.5):
Xh_0 = xi_0, Yh_0 = y_0(Xh_0), Zh_i = z_i(Xh_i), explicit Euler forward for Xh and for Yh (no
martingale term), with exact laws; Yh_N defined by the recursion. (X,Y,Z) in M^2 the solution.
Claim: exists C > 0 such that for all sufficiently large N and all (y_0,(z_i)) in C,
  err(Xh^{y,z}, Yh^{y,z}, Zh^{y,z}) <= C(omega_bar(tau_N)^2 + R_pi(X,Y,Z)
                                     + E|Yh^{y,z}_N - g(Xh^{y,z}_N, law Xh^{y,z}_N)|^2).
C depends neither on N nor on (y_0,z) nor on the class C nor on the linear-growth constants.
The class depends on N (it has N factors Z_i); I read "the class" as given for each N, and a
statement quantifying over all measurable linear-growth functions is the same claim (take the
class of all of them; conversely any class is a subclass). err as in (4.2) (no endpoint Xh_N).
Remark 3.1 governs the dependence of C (S5). This follows from (4.efficient_T) since for this
iterate E_pi reduces to the terminal loss.
