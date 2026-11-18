# Comparison: Generator.IsAdapted

Lean: for every t in [0,T] and mu in P2(Triple), (omega, theta) |-> b(omega,t,theta,mu), sigma(...), f(...)
is measurable for F_t (x) Borel; for every nu in P2(R^n), (omega, x) |-> g(omega,x,nu) is measurable for
F_T (x) Borel. Parameters: the filtration F (indexed by R), T, the generator.

Against my reading:
- (A) b, sigma, f adapted at every t in [0,T], at all arguments (theta, mu), w.r.t. F_t: matches, in the
  joint (F_t (x) Borel) form. Laws mu are deterministic, so no measurability in mu is needed: matches.
- (B) g measurable for F_T (x) Borel: matches; F_T is the right sigma-algebra for g ((H.1)(3) puts
  g(.,0,delta_0) in L^2(F_T)).
- (C) times: all t in [0,T] (not only grid times): matches what Section 4 needs; stronger than what
  Sections 2-3 need (grid times only), which is the natural standing assumption.
- (D) filtration: the same F that the statements use for M^2, E_i, S_N: it is a parameter; whether each
  statement passes the right F is for the statements' reviews.
- (E) all arguments, not only (0, delta_0): matches.

What the paper's text supports: (H.1) prints only "measurable functions" (preamble) and, in (H.1)(3),
adaptedness at the zero argument (b(.,.,0,delta_0) in M^2, g(.,0,delta_0) in L^2(F_T)). The proofs of
Theorem 3.2 (line ~1785) and Lemma A.2 (line ~4487) invoke "the adaptedness of the coefficients" to get
F_{t_i}-measurability of phi(t_i, Theta_i, P_{Theta_i}) and E[Phi_i] = 0. IsAdapted gives exactly this
composition property (an F_t-measurable Theta composed with an F_t (x) Borel measurable map is
F_t-measurable). So the text supports adaptedness of this kind, at every argument, w.r.t. the paper's F;
it does not say joint vs. separate measurability.

Representation choices (see detail): joint F_t (x) Borel measurability rather than separate
F_t-measurability in omega; per-t measurability, no joint measurability in t (progressive measurability
is not part of the definition); mu restricted to P2.
Not checked here: whether the statements' F is complete/right-continuous (not this unit).
Verdict: faithful with representation choices; coverage full.
