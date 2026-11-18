# Comparison: Bridges.gridValues
Lean: gridValues T N U i = U (t_i) for i : Fin (N+1), t_i = i * (T/N). Matches U_i := U_{t_i},
i in {0,...,N}, exactly; t_N = N*(T/N) = T for N >= 1. No out-of-range indices (Fin (N+1)).
Verdict: faithful; coverage full.
