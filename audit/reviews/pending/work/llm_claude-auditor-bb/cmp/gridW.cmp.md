Lean: `S.gridW N i = S.Wv (gridTime T N i)` for i : Fin (N+1), with gridTime T N i = i * (T/N).
Paper: the values W_{t_i}, t_i = i tau_N, tau_N = T/N, i in {0,...,N} (so Delta W_i =
W_{t_{i+1}} - W_{t_i} as in (2.1), the Deep BSDE scheme and Remark 4.3). Index range and grid
match; same W. For N = 0 (outside the paper's N in N) every grid time is 0; not used.
Verdict: faithful, coverage full.
