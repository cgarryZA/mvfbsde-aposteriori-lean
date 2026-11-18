# Comparison: lq_mean_Y_defined_H1 (clause 4)

## Common to the four mean-of-Y units (checked against the definitions shown)
- lqGenerator: b = -(1/c_a) y, sigma = s constant, f = c_x x + (hbar/c_a) * (mean of y under the law
  argument), g = c_g x; with SolvesMVFBSDE's backward equation Y_t = g(X_T) + int_t^T f ds - int_t^T Z dW
  this is dY = -(c_x X + (hbar/c_a) E[Y_t]) dt + Z dW, Y_T = c_g X_T, and dX = -(1/c_a) Y dt + s dW,
  X_0 = x_0 (lqInit). Matches (5.1). Solutions are X, Y in M^2 for the augmented Brownian filtration;
  every solution is quantified over (the paper says "the" solution; harmless).
- E[Y_t] is the integral of the coordinate of Y t: matches.
- lqEtaBar matches the printed eta-bar symbol by symbol with B = 1/c_a, D = -hbar/(2c_a),
  delta+- = -D +- sqrt(D^2+BC) and **C := c_x**. The printed "C = C_x" names an undefined constant;
  reading it as c_x is the only choice under which the formula is right (I checked that eta-bar then
  solves eta' = B eta^2 + 2D eta - c_x, eta_T = c_g, the Riccati equation of E[Y] = eta-bar E[X]).
- The paper's printed parameter list is x_0, T, c_a, sigma, c_x, hbar > 0; c_g unrestricted. All
  four units take exactly these six positivity hypotheses and leave c_g free unless stated.
- Lean's division and interval integral are total; where they matter is discussed per unit.
- Denominator: with E = exp(2 lam (T-t)), lam = sqrt((hbar/(2c_a))^2 + c_x/c_a),
  Den(t) = -(2/c_a) e^{lam (T-t)} F(T-t), F(tau) = c_a lam cosh(lam tau) + (c_g - hbar/2) sinh(lam tau)
  (checked by hand and numerically). F(0) > 0 and F/cosh is monotone in tau, so Den has no zero on
  [0,T] iff F(T) > 0. For c_g >= hbar/2 - c_a lam (a negative number; in particular c_g >= 0) no
  zero for any T; for smaller c_g a zero appears once T is large.

## This unit
Adds: there exist G, alpha, beta_1, beta_2, L with AssumptionH1 for the generator, the initial value
and the Brownian filtration. Conclusion as in clause 1 (definedness conjuncts + identity).
What the hypothesis amounts to (my computation from MonotonicityH1 as shown, which follows (H.1)(1)
as printed): sigma constant makes the Z-difference absent on the left but -beta_1 E|G* dZ|^2 on the
right, so beta_1 = 0; then alpha > 0. With G a nonzero scalar, the Y^2 term forces G > 0; the
terminal condition gives c_g G >= alpha G^2 > 0, so c_g > 0; the drift/driver inequality with
constant differences forces beta_2 G <= c_x - hbar^2/(4 c_a), so c_x > hbar^2/(4 c_a). Conversely the
paper's choice G=1, alpha=c_g, beta_1=0, beta_2=c_x - hbar^2/(4c_a) works (Lipschitz and integrability
are immediate). So the hypothesis is: c_g > 0 and c_x > hbar^2/(4 c_a). Not vacuous (the experiments'
values satisfy it).
The passage itself does not assume (H.1); the (H.1) remark is a separate sentence earlier in 5.1.
Range: narrower than printed (excludes c_g <= 0 and c_x <= hbar^2/(4 c_a), where the formula can be
defined and right). Matches the setting in which the paper later uses the example.
Verdict: narrower; coverage partial.
