# Reviews by llm:claude-auditor-aa (AI reviewer; not a human review)

| Unit | Verdict | Decisive reason |
|---|---|---|
| spec:MVFBSDE.PaperSpec.lq_decouple_eta_no_pole | narrower (coverage partial, basis direct) | printed eq:decouple_lq exactly, plus a condition on c_g equivalent to "the printed denominator of eta is nonzero on [0,T]" |
| spec:MVFBSDE.PaperSpec.lq_Z_eta_no_pole | narrower (partial, direct) | Z = sigma eta dt x dP-a.e. (harmless representation of "for all t"), plus the same eta no-pole condition |
| spec:MVFBSDE.PaperSpec.lq_mean_Y_etabar_no_pole | narrower (partial, direct) | printed mean formula exactly (C read as c_x), plus a condition equivalent to "the printed denominator of etabar is nonzero on [0,T]" |

Answers to the questions asked: each unit is exactly the printed claim plus the hypothesis;
each hypothesis (a single inequality at tau = T in cosh/sinh form) is equivalent to "no pole on
the closed interval [0,T]" (shown by hand: denominator = 2 e^{k tau} (a cosh + c sinh), positive
at tau = 0, sign change only through the monotone tanh factor; checked numerically on 200000
random parameter sets, 0 mismatches); and it is the weakest under which the printed formula is
defined on [0,T]. It holds automatically for c_g >= 0. No other hypothesis is added (no c_g
sign, no monotonicity, no uniqueness); all solutions are quantified.

## Problems

All three are `narrower` only because the no-pole condition is not printed. Discrepancy: one
added hypothesis per unit, exactly the domain of definition of the printed formula. Fix: none
needed in the Lean; the restriction should stay named as a restriction (it is, by the clause
label). Not checked here: that `SolvesMVFBSDE` is satisfiable (non-vacuity rests on it; the
witness only covers the constant hypotheses).
