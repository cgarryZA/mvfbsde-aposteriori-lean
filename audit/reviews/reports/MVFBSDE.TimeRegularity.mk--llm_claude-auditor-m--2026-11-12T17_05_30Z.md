### RSZ:assum:time_reg: MVFBSDE.TimeRegularity.mk
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash e48598128f38d6f10000000000000000 (pl-fp-v1:ad0cef0ec0282a3527abb7e5c4c46094310e8af1ba4e73f5a552745335cccc66); source —
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:30Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:17Z):
# Reading (mine): constructor of (H.2)

Read with TimeRegularity (l. 2418). The constructor takes a modulus omega_bar with: increasing,
omega_bar(0) = 0, continuity at 0, and the a.s. uniform bound for b, sigma and f. Judged on
whether these are exactly the fields (no extra fields, none missing).

Comparison (verdict recorded 2026-11-12T17:04:28Z):
# Comparison: TimeRegularity.mk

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

The constructor takes exactly these four conditions.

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
