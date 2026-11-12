### RSZ:sec4:brownian-setting: MVFBSDE.BrownianSetting.gridW
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash c10d0970488ae6f83ef161039f9f0f35 (pl-fp-v1:2d9c44d13e68b1df2fbcfb2eda6e6de80fa2f3b8d09ccdbc7d9ab361eab2e5c7); source source=RSZ:sec4:brownian-setting@e9d0e8f191060f1f3396584ebc326e7b244b0fb029d682cd543c27eba40b85ce
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:27Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:15Z):
# Reading (mine): W on the grid

Read with the structure (l. 2373) and the grid notation (l. 745-765). For N in N and t_i = i T/N,
the paper writes W_i = W_{t_i} for i in {0,...,N} and Delta W_i = W_{t_{i+1}} - W_{t_i} for
i in {0,...,N-1}. In Section 4 the discrete results of Sections 2-3 are applied with this W as
driving martingale and the continuous filtration sampled at the grid, F_{t_i}; it satisfies
E_i[Delta W_i Delta W_i^*] = tau_N I_d. So the unit should be i |-> W_{t_i} (i = 0..N), possibly
viewed as the piecewise-constant process equal to W_{t_i} on [t_i, t_{i+1}). Check: the grid is
uniform with t_i = i T / N, i ranges over 0..N (index N gives W_T), no off-by-one, and values for
i > N are irrelevant.

Comparison (verdict recorded 2026-11-12T17:04:27Z):
# Comparison: BrownianSetting.gridW

`gridW S T N i = S.W (gridTime T N i)` for i : Fin (N+1), with gridTime T N k = k * (T / N)
(expansions of `gridTime` and `stepSize`). So W_{t_0}, ..., W_{t_N} with t_i = i T/N, indices
0..N inclusive (index N gives W_T): matches the paper's W_i = W_{t_i}, i in {0, ..., N}, no
off-by-one. Edge case N = 0: Lean's T/0 = 0 gives the single value W_0; the paper never uses
N = 0. Faithful.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:04:37Z): # Disagreements

none
