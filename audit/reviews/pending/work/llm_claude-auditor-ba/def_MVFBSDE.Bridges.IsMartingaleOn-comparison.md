# Comparison: Bridges.IsMartingaleOn
Lean: adapted (F_t-strongly measurable) and integrable at every t in [0,T], and E[M_t | F_s] = M_s a.s.
for all 0 <= s <= t <= T. This is exactly the continuous-time reading R1 of my reading, on the closed
interval [0,T], w.r.t. the given filtration and measure. Values outside [0,T] are unconstrained (never
read). It is the literal meaning of "martingale process"; the grid reading R2 is a different Lean
predicate (not this unit). Whether a statement should use R1 or R2 is for the statements and for the
S_N units. Verdict: faithful; coverage full.
