# Comparison: lq_mean_Y_defined (clause 1 of the mean-of-Y claim)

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
Hypotheses: exactly the paper's list (x_0,T,c_a,sigma,c_x,hbar > 0), c_g free, a solution of (5.1).
Conclusion, for every t in [0,T]: Den(t) != 0, eta-bar interval-integrable on [0,t], and the printed
identity. This is the literal printed sentence read as "the formula is defined on [0,T] and equals
E[Y_t]": the paper defines eta-bar "for t in [0,T]" and integrates it from 0 to t, so definedness on
all of [0,T] is part of what is printed. Making it explicit removes any reliance on Lean's
total division (x/0 = 0) and on the interval integral of a non-integrable function being 0.

Parameter range: the paper's own (broadest printed). It is not the paper's intended range: the
statement is false for some c_g < 0 (my analysis: for c_g strictly between -sqrt(c_x c_a) and
hbar/2 - sqrt(hbar^2/4 + c_x c_a), the decoupling Riccati of (5.2) has no blow-up, so (5.1) is
solvable for every T, while Den vanishes inside [0,T] once T is large, and Den(0) != 0 then, so the
mean boundary problem is uniquely solvable). As a refutation target this is the printed claim, but
not its weakest reading: a reader could take "the formula holds wherever it is defined" (true on
[0, t*) before the pole). The printed "for t in [0,T]" supports the unit's reading.

Representation choices: C := c_x (the printed C_x is undefined; see above); the definedness conjuncts;
"every solution in M^2" for "the solution". None changes the claim on the paper's range.
Verdict: faithful with representation choices; coverage full.
