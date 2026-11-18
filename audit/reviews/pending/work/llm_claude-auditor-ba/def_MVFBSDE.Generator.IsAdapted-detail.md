1. Joint F_t (x) Borel measurability in (omega, theta) instead of "omega |-> phi(omega,t,theta,mu) is
   F_t-measurable for each fixed theta". Harmless: (H.1)'s own preamble asks for joint measurability (in
   the Lean, IsMeasurable is joint too, and IsAdapted is its refinement F -> F_t); the separate form plus
   the a.s. Lipschitz continuity of (H.1)(2) and the completeness of F_t gives a jointly measurable
   version anyway; and what the proofs use is the composition property, which the joint form delivers.
   It is marginally stronger than the separate form when F_t is not complete.
2. Measurability at each fixed t, not jointly in (omega, t): adaptedness is a per-time notion; joint
   measurability in t belongs to (H.1)'s measurability (another unit), and Section 4's progressive
   measurability follows from it with (H.2)'s continuity in t.
3. mu ranges over P2 only: every law the paper inserts is the law of a square-integrable variable,
   hence in P2.
