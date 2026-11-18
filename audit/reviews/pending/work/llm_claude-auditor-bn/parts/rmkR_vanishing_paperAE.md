# Remark 4.1, first claim (lines 2595-2604): R_pi(X,Y,Z) -> 0 as tau_N -> 0

**Setting.** Section 4: Brownian W, augmented filtration with independent F_0, generator with
(H.1); (H.2) is in force from line ~2390 ("we further assume"), though the vanishing claim does
not use it. (X,Y,Z) is the solution of (1.1) in M^2 (the remark says only "(X,Y,Z) in M^2",
but R_pi is defined for the solution and the claim is false for arbitrary M^2 processes:
an adapted square-integrable X need not be L^2-continuous in t, so the sup term need not
vanish).

**Claim.** R_{pi_N}(X,Y,Z) -> 0 as N -> infinity (tau_N = T/N -> 0). No rate, no threshold.
Reasoning offered: membership in M^2 and dominated convergence. My check: X, Y are Itô processes
with square-integrable integrands, so t -> X_t, Y_t are L^2-continuous on [0,T] and uniformly
so; the Z part tends to 0 by the standard L^2-approximation argument (Zbar_i is the
F_{t_i}-projection of the average). So the claim is true for the solution under (H.1).
Assuming (H.2) as well is within the standing assumptions at that place; assuming any extra
regularity of the solution, or that the solution is continuous in L^2 as a hypothesis, would
be narrower. Adaptedness of coefficients by convention.
