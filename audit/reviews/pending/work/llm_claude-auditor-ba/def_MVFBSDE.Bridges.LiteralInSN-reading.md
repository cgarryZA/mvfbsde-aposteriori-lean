# Reading: membership in S_N, as printed (Definition 2.1) — my interpretation

(X, Y, Z, M) is in S_N iff:
1. (X,Y,Z,M) in M^2(0,T; R^n x R^m x R^{m x d} x R^m): each component F-adapted and square-integrable
   (for step processes: E|U_{t_i}|^2 < infinity for each i), on [0,T];
2. "defined on pi_N" and constant on [t_i, t_{i+1}) for each i in N_{<N} (all four components);
3. M_0 = 0;
4. M is a martingale (see the martingale unit: literal continuous-time reading R1, grid reading R2);
5. M is strongly orthogonal to W: the R^{m x d}-valued process M_t W_t^* is a martingale (same R1/R2
   ambiguity; for a continuous W this is a condition between grid times too).
S_N^0: additionally M = 0. Parameters: N, T, the filtration F, the driver W, dimensions n, m, d.
"Literal" I take to mean: these conditions exactly as printed (R1 for martingales on [0,T]), as opposed
to a grid-only variant. Note: with R1 and a general filtration, the paper's existence construction
(Lemma 2.3) is not shown to land in S_N; that is a matter for the existence claims, not this definition.
Not part of S_N: that (X,...) solves anything; integrability of M W^* beyond what martingale requires
(M W^* in L^1 follows from both in L^2).
