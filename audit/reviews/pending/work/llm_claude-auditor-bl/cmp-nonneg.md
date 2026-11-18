# Comparison: lq_mean_Y_nonneg_cg (clause 2)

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
Adds 0 <= c_g to the paper's list. Conclusion: the identity only (no definedness conjuncts). Under
c_g >= 0, Den < 0 on [0,T] (the affine-in-E denominator has slope delta- - c_g B < 0 and value
delta- - delta+ < 0 at E = 1), eta-bar is continuous, so Lean's total division and integral agree
with the paper's. The restriction c_g >= 0 is not printed in the passage or the parameter list; it
is weaker than the c_g > 0 implied by the paper's (H.1) remark (alpha = c_g, beta_1 = 0, alpha+beta_1>0),
and includes c_g = 0, outside (H.1) but where the formula is still right.
Range: narrower than printed (excludes c_g < 0, including the c_g in [hbar/2 - c_a lam, 0) where the
formula is defined for every T, and short-T cases for smaller c_g); broader than the (H.1) range
(no condition c_x > hbar^2/(4 c_a), c_g = 0 allowed). Covers the experiments' values (c_g = 0.3).
Verdict: narrower; coverage partial.
