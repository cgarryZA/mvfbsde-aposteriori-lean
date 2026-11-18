# Reading: denominator of eta-bar (Section 5.1, line 3323-3334) — my interpretation

The passage gives E[Y_t] = x0 * etabar_t * exp(-(1/c_a) int_0^t etabar_u du) for t in [0,T], with
etabar_t = numerator / denominator. The unit (by its name) is the denominator:

  den(t) = (delta^- e^{(delta^+ - delta^-)(T-t)} - delta^+) - c_g B (e^{(delta^+ - delta^-)(T-t)} - 1),

where B = 1/c_a, C = "C_x", delta^{+-} = -D +- sqrt(D^2 + B C), D = -hbar/(2 c_a).

Parameters: c_a, c_x, hbar, c_g, T (and t). Domain: t in [0,T] (a formula in t; it makes sense
for every real t). Conventions and edge cases:
- "C_x" is not defined anywhere in the paper (grep: only this occurrence); the model's constant
  is c_x. I read C = c_x (my interpretation; supported by the mean ODE: with E[Y] = etabar E[X],
  etabar' = B etabar^2 + 2 D etabar - c_x, whose Riccati solution has exactly this form with
  C = c_x). A Lean definition with C = c_x is the paper's intended object; any other C is not.
- sqrt(D^2 + B C): with c_a, c_x > 0 the radicand is positive, so the real square root is the
  paper's; delta^+ - delta^- = 2 sqrt(D^2 + BC) > 0.
- The denominator must be nonzero for etabar to be defined; the paper does not say so; the
  definition of the denominator itself needs no condition.
- Order of terms: exactly (delta^- E - delta^+) - c_g B (E - 1) with E = exp((delta^+ - delta^-)(T-t)).
  At t = T: den = delta^- - delta^+ < 0.
Signs to check: D is negative (D = -hbar/(2 c_a)); delta^+ = -D + sqrt, delta^- = -D - sqrt.
