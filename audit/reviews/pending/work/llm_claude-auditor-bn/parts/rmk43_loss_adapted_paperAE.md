# Remark 4.3 (display at lines 3186-3217): the loss is controlled by the approximation
# capacity of the trial class

**Setting.** That of Corollary 4.3: Section 4 setting, (H.1)-(H.2), trial class C of measurable
functions of linear growth, scheme (4.4), (X,Y,Z) the solution, Zbar_i the conditional averages.
(Adapted coefficients by convention.) The remark does not say "for N large", but it uses
Proposition 4.1 and Theorem 3.1 with X^pi, so N large enough for X^pi to exist and Prop. 4.1 to
apply is implicit.

**Claim (as I read it).** There is C > 0 (independent of N and of the trial class) such that for
all sufficiently large N:
  inf_{C} E|Yh_N - g(Xh_N, law Xh_N)|^2  ( = inf_C E_pi(Xh,Yh,Zh) )
  <= C ( omega_bar(tau_N)^2 + R_pi(X,Y,Z)
         + inf_{(y_0,z) in C} { E|Yh_0 - Y_0|^2 + sum_{i<N} E|Zh_i - Zbar_i|^2 tau_N } ).
The equality of the two infima is part of the display (it holds element-wise, since the scheme
makes all residuals except the terminal one vanish and Xh_0 = xi_0). Here Yh_0 = y_0(xi_0) and
Zh_i = z_i(Xh_i) depend on (y_0, z) through the forward recursion.
A per-element version (for each (y_0,z): loss <= C(omega^2 + R + E|Yh_0 - Y_0|^2 + sum ...))
implies the infimum version and is what the argument proves; I would count it as a stronger
statement that recovers the printed one by taking infima. An empty class makes the printed
display trivial (both infima +infinity) or ill-defined in R; nonempty classes are the intended
case. The preceding Gronwall display of the remark is a step, not this unit.
