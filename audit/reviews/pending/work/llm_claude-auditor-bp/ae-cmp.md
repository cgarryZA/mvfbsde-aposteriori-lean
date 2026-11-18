Comparison of `PaperSolutionAE S xi0 gen X Y Z` with (1.1) and Section 4's "the solution (X, Y, Z) in M^2".

Same equations, setting and laws as SolvesMVFBSDEOn (forward and backward equations for each t in [0, T]
a.s., Ito integrals of sigma(...) and Z against the d coordinates of W, ds-integrals of b, f, g(X_T, Law X_T),
joint law of (X_s, Y_s, Z_s) at every s; b, f pathwise integrable a.s.). Differences from that predicate:
- Z is only asked to be in M^2 (adapted for each t, jointly measurable, E int |Z|^2 < infinity) - exactly
  the paper's "(X, Y, Z) in M^2(0, T; ...)", with no progressive measurability.
- sigma(s, Theta_s, Law Theta_s) is asked to agree dt x dP-a.e. with SOME M^2 process D, rather than itself be
  progressive; the Ito-integral relation (via approximation in L^2(dP x ds), which is insensitive to
  dt x dP-null changes) is still asked of sigma(...) itself, so it is well determined.
So this is the closest reading of the paper's printed M^2 class, with the equations still asked at every t
(X_t, Y_t are used pointwise by R_pi, Prop 4.1, Remark 4.1 - satisfied). It does not take the laws or the
equations only for a.e. t (my reading's warning) - only measurability of the integrands is relaxed to a.e.

Representation choices (detail): as for SolvesMVFBSDEOn items 2-5, plus the a.e. representative D for
sigma(...).
