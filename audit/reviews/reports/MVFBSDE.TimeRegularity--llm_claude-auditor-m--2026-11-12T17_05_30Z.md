### RSZ:assum:time_reg: MVFBSDE.TimeRegularity
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash 3ddac8cb19cde1e80000000000000000 (pl-fp-v1:01a63cf419427446facc078647fae026531e364bd423b309ab5fddc06d79c727); source source=RSZ:assum:time_reg@bfee0ae645aea307ee1742f0fd6dc8af58ed5f0ca681caff78901d89134ea849
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:30Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:17Z):
# Reading (mine): Assumption (H.2), time regularity (arXiv v3 l. 2416-2430)

Setting: the generator (b, sigma, f) of H.1, random: phi: Omega x [0,T] x R^n x R^m x R^{m x d}
x P_2(R^{n+m+md}) -> R^n, R^{n x d}, R^m. Statement: there EXISTS a function
omega_bar: [0, inf] -> [0, inf] that is increasing, omega_bar(0) = 0 and continuous at 0, such
that for P-a.e. omega (one null set, outside all other quantifiers), for all t, s in [0,T], all
(x,y,z), all mu in P_2(R^{n+m+md}), and each phi in {b, sigma, f}:
|phi(omega,t,x,y,z,mu) - phi(omega,s,x,y,z,mu)| <= omega_bar(|t-s|).
Quantifier order: omega_bar is chosen before omega and is deterministic and common to b, sigma,
f; the a.s. set does not depend on t, s, x, ..., mu. g is not involved.
Conventions and what the text leaves open (my judgement of equivalence):
- "increasing": nondecreasing or strictly increasing; equivalent as an existence statement
  (add r |-> r to a nondecreasing one).
- values in [0, inf]: an extended-valued omega_bar; replacing it by a finite real-valued one is
  equivalent (by the triangle inequality along a chain of short time steps, |t-s| <= T, the
  increments are bounded on large |t-s| by a finite multiple of omega_bar at a small argument).
  Domain [0, inf] vs [0, inf) or [0, T]: only |t-s| in [0,T] is used; equivalent.
- norms: |.| is Euclidean on vectors and Frobenius on matrices (l. 790); another norm changes
  omega_bar by a constant factor; existence unaffected.
- continuity at 0 means omega_bar(r) -> 0 as r -> 0+.
- mu ranges over all of P_2 (not only laws of solutions); x, y, z over all of the space.
Check in Lean: existential over omega_bar outside the a.s.; the a.s. outside the universal
quantifiers over t, s, x, y, z, mu (a "for all t, s, ..., a.s." order would be a weaker
condition, a different definition); all three of b, sigma, f; no Lipschitz or Hoelder form
(that would be a stronger condition).

Comparison (verdict recorded 2026-11-12T17:04:28Z):
# Comparison: TimeRegularity

Lean: `TimeRegularity P T gen rho` with rho : [0, inf] -> [0, inf] (ENNReal -> ENNReal) and
fields: Monotone rho; rho 0 = 0; ContinuousAt rho 0; and for P-a.e. omega (one null set,
outside), for all t, s in [0,T], all triples theta, all mu in P2(Triple n m d), the extended norms
of b(omega,t,theta,mu) - b(omega,s,theta,mu), and likewise for sigma and f, are <= rho(|t - s|).
Matches my reading item by item: the modulus is deterministic and common to b, sigma, f; the a.s.
quantifier is outside all others; domain and codomain are [0, inf] exactly as printed; mu ranges
over all of P_2 of the triple space; theta over the whole space with the Euclidean norm of
`Triple` (|x|^2 + |y|^2 + |z|_F^2) and the differences in the Euclidean/Frobenius norms of `Vec`,
`Mat`; g is not involved. ContinuousAt in the order topology of [0, inf] with rho 0 = 0 is
"vanishing and continuous at 0". (`P2` is its own unit; I took it as the set of laws with finite
second moment, by its name.)
Representation choices: (1) the modulus is a parameter of the predicate; the paper's (H.2) is
"there exists rho with TimeRegularity", and its later statements name omega_bar, so a parameter
is the natural form (the existential sits in the statements that use it; not checked here).
(2) "increasing" read as monotone (nondecreasing); as an existence statement equivalent to
strictly increasing (add r |-> r).

Witness: —
Verdict: faithful with representation choices — # Representation choices

1. The modulus rho is a parameter: (H.2) is "exists rho, TimeRegularity P T gen rho". Later
   statements refer to omega_bar by name, so a parameter is how they can be stated.
2. "Increasing" read as Monotone (nondecreasing): equivalent as an existence condition, since
   rho + id is strictly increasing, vanishes and is continuous at 0, and dominates rho.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:04:41Z): # Disagreements

None with READINGS row 52. ("Increasing" as non-decreasing is the weaker hypothesis; as an
existence condition it is equivalent to strictly increasing.)
