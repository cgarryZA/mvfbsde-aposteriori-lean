# Reading: adaptedness of the generator (standing assumption) — my interpretation

Passages: (H.1) preamble (line 920, "defines"), and its use in every statement that assumes (H.1)
(Prop 2.1 [stab_exp], Cor 2.2, Prop 2.4, Thm 2.5, Thms 3.1/3.2, Remark 3.1, Prop 4.1 [time_error],
Thm 4.2 and its parts, Cor 4.3, Remark 4.3, Lemmas A.2/A.3, prose claims).

What the paper prints. (H.1) takes b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> (R^n,
R^{n x d}, R^m) and g : Omega x R^n x P_2(R^n) -> R^m to be "measurable functions" (sigma-algebra on
Omega x ... not named; presumably F (x) Borel, with some sigma-algebra on P_2, e.g. Borel of W_2).
No adaptedness is printed in (H.1). Adaptedness appears only implicitly:
- (H.1)(3): b(.,.,0,delta_0), sigma(.,.,0,delta_0), f(.,.,0,delta_0) are in M^2(0,T;.), i.e. F-adapted
  square-integrable processes, and g(.,0,delta_0) in L^2(F_T). So adaptedness *at the zero argument* is
  printed.
- Proof of Thm 3.2 (line ~1785) and proof of Lemma A.2 (line ~4487) invoke "the adaptedness of the
  coefficients": they need that b(t_j, Theta_j, P_{Theta_j}) etc. are F_{t_j}-measurable when Theta_j is,
  so that E[Phi_i] = 0 by iterated expectations, and that the solution of the scheme is adapted.
- Section 4: the continuous MV-FBSDE (1.1) needs the integrands b(s, X_s, Y_s, Z_s, law) to be adapted
  (progressively measurable) for the Ito integral; well-posedness is quoted from Bensoussan et al.

My reading of the standing assumption the paper's arguments need:
(A) For phi in {b, sigma, f}: for every t in [0,T], the map (omega, x, y, z) -> phi(omega, t, x, y, z, mu)
    is F_t (x) Borel measurable for every fixed mu in P_2 (mu is deterministic: it is always a law). The
    weaker "for each fixed (t,x,y,z,mu), omega -> phi(...) is F_t-measurable" suffices together with
    the Lipschitz continuity in (x,y,z) of (H.1)(2), via the Caratheodory argument — but (H.1)(2) holds
    only for P-a.s. omega, so this route needs the completeness of F_t (the paper assumes F complete).
    Either form is a reasonable statement of the standing assumption; the needed consequence is:
    if Theta is F_t-measurable, phi(t, Theta, mu) is F_t-measurable (possibly up to a null set).
(B) For g: (omega, x) -> g(omega, x, nu) is F_T (x) Borel measurable (or F_T-measurable in omega for
    fixed args). Adaptedness of g is to F_T only; the paper never needs F_t for g with t < T.
(C) Times: in Sections 2-3 only grid times t_i are used (the scheme evaluates at t_i); in Section 4
    (continuous equation, Prop 4.1, Thm 4.2) all t in [0,T] are used, and progressive measurability of
    (omega, t) -> phi(omega, t, X_t, ...) is needed for the integrals. The (H.2) modulus of continuity
    in t together with adaptedness at each t gives progressive measurability for continuous-in-time
    arguments, so "adapted at every t in [0,T]" is the right statement for Section 4; "adapted at grid
    times" would suffice for Sections 2-3 only.
(D) Filtration: the paper's F = {F_t}, general complete right-continuous in Sections 2-3, and the
    augmented Brownian filtration with independent F_0 in Section 4. The notion must be relative to
    the same filtration with respect to which M^2, E_i, martingales and S_N are defined.
(E) Argument at which adaptedness must hold: all (x,y,z,mu) (not only 0, delta_0).

Open/ambiguous: whether joint measurability in (omega, x) is intended; whether mu ranges over all of
P_2; whether a.s. modifications are allowed. A definition requiring (A)-(B) at all t in [0,T] for all
arguments, w.r.t. the paper's filtration, is what I would accept as faithful to the standing assumption;
requiring something strictly stronger (e.g. predictable, or F_0-measurable / deterministic) would be
narrower; requiring adaptedness only at the zero argument would be what (H.1)(3) already prints.
