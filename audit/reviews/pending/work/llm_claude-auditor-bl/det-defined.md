Representation choices and why harmless:
1. C := c_x. The printed `C = C_x` names a constant that is never defined; c_x is the only value for
   which the printed formula is the mean of Y (eta-bar then solves the mean's Riccati equation).
2. Definedness made explicit (Den(t) != 0, interval integrability on [0,t]). The printed formula
   presupposes both on [0,T]; stating them prevents Lean's total division/integral from making the
   identity hold vacuously at a pole.
3. Quantifying over every M^2 solution of (5.1) for "the" solution: under the paper's assumptions the
   solution is unique, and the mean is determined whenever the formula is defined.
Note: this is the literal (strongest printed) range with c_g free; it is false for some negative c_g,
and a refutation of it refutes the literal sentence, not the weaker reading "holds where defined".
