# Remark 4.1, vanishing vs `rmkR_vanishing_paperAE`

Conclusion: `Tendsto (N |-> R_{pi_N}(X,Y,Z)) atTop (nhds 0)` in [0, inf]: R_pi tends to 0 as
N -> infinity, i.e. as tau_N -> 0. Printed claim, no rate.
Hypotheses: the common block, for the solution of (1.1) (`PaperSolutionAE`). The remark names
only membership in M^2, but R_pi is the path regularity of the solution and the claim is about
it (for an arbitrary M^2 triple it is false); the Lean takes the solution, as my reading does.
(H.2) is assumed; it is in force at that place in Section 4 ("we further assume"), though the
argument does not need it. No regularity of the solution is assumed beyond the paper's.
The value at N = 0 (tau := T/0 = 0, empty max) does not affect the limit.
