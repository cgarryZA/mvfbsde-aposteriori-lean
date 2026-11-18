1. Joint measurability of (omega, t) |-> W_t: part of the usual meaning of "process" in M^2; under the
   paper's usual conditions a cadlag modification exists, and W enters the paper only through grid
   values and martingale properties, which a modification does not change.
2. The conditional-covariance condition is for one N (a parameter): matches "for each N ... W
   satisfying for all i < N"; a statement that needs it for several N must quantify accordingly.
3. Conditional expectation of the outer product is Lean's condExp (0 if not integrable); since W_t is in
   L^2 the outer product is integrable, so the totalisation never matters.
