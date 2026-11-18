# Comparison: Bridges.IsStepProcess
Lean: for all i : Fin N and t in [t_i, t_{i+1}), U t = U t_i (equality of functions of omega, i.e. for
every omega), t_i = i*T/N. Matches my reading: constant on [t_i, t_{i+1}) for i < N, value at T free.
Difference: sure (every omega) rather than a.s. constancy; the paper's convention reads equalities a.s.
Harmless: an a.s.-step process has a surely-step modification U~_t := U_{t_i} with the same grid values
a.s. and the same martingale properties; everything the paper does with S_N uses grid values and
L^2/conditional-expectation quantities, which do not see the modification. N = 0 gives Fin 0 (vacuous)
and T/0 = 0 in Lean, outside the paper's N >= 1. Measurability is not part of this predicate (as in my
reading). Verdict: faithful with representation choices; coverage full.
