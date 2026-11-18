# Reading (reviewer's interpretation): the formula for the mean of Y, Section 5.1 (arXiv v3, l. 3323-3335)

## Setting
The passage sits in Section 5.1 after the linear MV-FBSDE (5.1): dX = -(1/c_a) Y dt + sigma dW,
X_0 = x_0; dY = -(c_x X + (hbar/c_a) E[Y_t]) dt + Z dW, Y_T = c_g X_T, on [0,T], W a 1-d Brownian
motion. The paper's own parameter list (l. ~3263) is: x_0, T, c_a, sigma, c_x, hbar > 0.
**c_g is not in that list**: the printed text puts no sign condition on c_g.

## The claim
For all t in [0,T]: E[Y_t] = x_0 * etabar_t * exp(-(1/c_a) int_0^t etabar_u du), where
etabar_t = Num(t)/Den(t), with E(t) := exp((delta+ - delta-)(T-t)),
  Num(t) = -C (E-1) - c_g (delta+ E - delta-),
  Den(t) = (delta- E - delta+) - c_g B (E-1),
B = 1/c_a, C = "C_x", D = -hbar/(2 c_a), delta+- = -D +- sqrt(D^2 + B C).
The object is the solution (X,Y,Z) of (5.1); the claim presupposes that (5.1) has a (square
integrable, adapted) solution, so that E[Y_t] makes sense. The paper gives no proof; it refers to
Carmona-Delarue for the computation.

## The undefined constant
"C = C_x": the symbol C_x (capital) appears nowhere else; the model constant is c_x (lower case).
My reading: a typo for c_x. Evidence: with C = c_x, etabar solves the Riccati equation
etabar' = B etabar^2 + 2D etabar - C, etabar_T = c_g, which is exactly what E[Y_t] = etabar_t E[X_t]
must satisfy given d/dt E[X] = -B E[Y], d/dt E[Y] = -c_x E[X] + 2D E[Y] (I checked by hand and
numerically: at t = T the ratio is c_g; derivative matches). Any other value of C makes the
formula false. A Lean statement taking C as a free parameter, or C = c_x, should be judged on this.

## Well-definedness
With C = c_x > 0 and B > 0: D^2 + BC > 0, delta+ > 0 > delta-, E(t) >= 1. Den is affine in E with
value delta- - delta+ < 0 at E = 1 and slope delta- - c_g B.
- If c_g >= delta-/B (in particular c_g >= 0), Den < 0 on [0,T]: the formula is defined for every T.
- If c_g < delta-/B (< 0), Den vanishes at T - t = log((c_g B - delta+)/(c_g B - delta-))/(delta+ - delta-):
  the formula has a pole in [0,T] once T is that large. So on the paper's printed parameter range
  (c_g unrestricted) the formula is NOT well defined for all parameters.
Num needs nothing; the integral is of a continuous function where Den has no zero.

## Other restrictions in the passage's surroundings
- The paper claims (l. ~3283) that if -c_x + hbar^2/(4 c_a) < 0 then (5.1) satisfies (H.1) with G = 1,
  alpha = c_g, beta_1 = 0, beta_2 = c_x - hbar^2/(4c_a). (H.1)(1) needs alpha >= 0 and alpha + beta_1 > 0,
  so this claim implicitly needs c_g > 0. Under it Den < 0: the formula is well defined. (The
  formula's passage itself does not repeat this condition.)
- Experiments (l. ~3518): x_0 = 1, T = 1, c_a = 10/3, sigma = 0.7, c_x = 2, hbar = 2, c_g = 0.3, and later
  larger 1/c_a with the rest fixed. These are values used, not hypotheses of the formula.

## Parameter range (my judgement of "the paper's")
The printed passage is stated for (5.1) under the list x_0,T,c_a,sigma,c_x,hbar > 0 with c_g free; read
literally that is false/undefined for some c_g < 0. The weakest sensible readings: (a) the list plus
c_g >= 0 (or c_g > 0, implied by the (H.1) claim); (b) the list plus "Den has no zero on [0,T]"; (c)
the (H.1) range c_g > 0, c_x > hbar^2/(4 c_a). Each of (a)-(c) is narrower than the literal text;
(b) is the broadest on which the formula is defined. A Lean unit covering only (a), (b) or (c) is
narrower than the literal printed range but that literal range contains undefined cases; a unit
covering c_g free with totalised division would be "broader/mismatched" where Den = 0.
Also: does the unit assert the identity for a solution of (5.1) (any solution? the unique one?),
or only that the formula is defined / satisfies the mean ODE? Under (b), the linear two-point
boundary problem for (E[X],E[Y]) has a unique solution, so the identity holds for every
square-integrable solution of (5.1); x_0 > 0 and sigma play no role.
