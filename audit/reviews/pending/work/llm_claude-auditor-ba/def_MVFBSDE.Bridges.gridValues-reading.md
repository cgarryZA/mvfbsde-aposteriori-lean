# Reading: grid values of a process — my interpretation

Source: Notation paragraph: for a process (U_t)_{0<=t<=T} and i in N = {0,...,N}, U_i := U_{t_i}, t_i =
i tau_N, tau_N = T/N; Delta U_i = U_{t_{i+1}} - U_{t_i} for i in N_{<N}.
Object: the map i |-> U_{t_i} for i = 0,...,N (N >= 1). Edge cases: t_N = T exactly; index range
0..N inclusive (N+1 values); N = 0 excluded (N in naturals starting at 1). Lean totalisation of i > N
(if indexed by naturals) is harmless if never read.
