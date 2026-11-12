### RSZ:cor:uniqueness_bwd_imp, RSZ:prop:moc_bwd_imp, RSZ:sec2:lambda1-implies, RSZ:thm:wp_bwd_imp: MVFBSDE.Tuple.AEEq
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash 84cc4283eb9d40c35f282846b214d233 (pl-fp-v1:eccd0f0fcff15ebcc0f606dff13c914d5ca1e3bf355b4d48bdd482894fd60e3a); source —
Reviewer: llm:claude-auditor-k (model, claude-auditor-k, self-declared); 2026-11-12T13:07:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:05:46Z):
# Reading (mine): when two solution tuples are "the same", as uniqueness is meant in
# Cor. 2.2, Prop. 2.4, Thm. 2.5 and the sentence at line 1163

The unit is a definition (by its name, an almost-everywhere equality of 4-tuples (X,Y,Z,M)) that
underlies "admits at most one solution in S_N" (Cor. 2.2), "admits a unique solution in S_N"
(Prop. 2.4, Thm. 2.5) and "well-posedness" (line 1163). The paper never states the equivalence
relation explicitly. What it gives:
- Notation (line ~727): all equalities on vector/matrix quantities are understood componentwise,
  P-almost surely.
- Def. 2.1 (line ~1105): S_N = 4-tuples (X,Y,Z,M) in M^2(0,T; R^n x R^m x R^{m x d} x R^m) on pi_N,
  constant on [t_i,t_{i+1}) for i < N, M_0 = 0, M a martingale strongly orthogonal to W.
  (A commented-out requirement "Z_T = 0" was removed: Z at t_N is unconstrained.)
- The proof of Prop. 2.4 (line ~1440) makes S_N a Banach space with the norm
  ||(x,y,z,m)||^2 = max_{i in 0..N}(E|x_i|^2 + E|y_i|^2) + sum_{i=0}^{N-1} E|z_i|^2 tau_N + E|m_N|^2.
  For S_N to be Banach under this norm, its elements must be identified when this is 0.
- Cor. 2.2 is derived from Prop. 2.1, whose left side is exactly this squared norm of the
  difference.

My reading. Two tuples (X,Y,Z,M), (X',Y',Z',M') on pi_N are identified iff
  X_i = X'_i a.s. and Y_i = Y'_i a.s. for every i in {0,...,N};
  Z_i = Z'_i a.s. for every i in {0,...,N-1} (Z at t_N is NOT compared: it does not enter the
  system and is not controlled by Prop. 2.1; with Z_N compared, Cor. 2.2 would be false, since
  Z_N can be changed freely inside S_N);
  M_N = M'_N a.s. -- equivalently, for martingales in S_N, M_i = M'_i a.s. for all i (as
  M_i = E_i[M_N]); a definition comparing M at every grid time is equivalent on S_N, one
  comparing it at all i including N is fine.
Since the processes are piecewise constant on [t_i,t_{i+1}), a.s. equality at grid times gives
a.s. equality at all t < T, so a definition over continuous time stating equality for all t in
[0,T) is equivalent; one stating it at t = T for Z is the strict version above.
dt x dP-a.e. equality on [0,T] (the usual identification in M^2) would NOT compare X_N, Y_N, M_N
at t_N = T (a Lebesgue-null time); that reading is weaker than what the paper proves and uses
(the S_N norm includes max over i in 0..N and m_N), so I take the grid-wise a.s. reading as the
paper's.

Parameters: N, the dimensions, the probability measure (a.s. w.r.t. P). The relation should be
an equivalence relation, symmetric. Edge cases: N >= 1 (grid nondegenerate).

Ambiguity to flag: whether Z_N is compared. Readings: (a) compare Z_i for i < N only (supported
by the S_N norm and by Prop. 2.1); (b) compare also Z_N (makes "at most one solution" false
literally). I take (a). For "unique solution" in Prop. 2.4 / Thm. 2.5, existence + uniqueness
modulo this relation.

Comparison (verdict recorded 2026-11-12T13:07:13Z):
# Comparison: MVFBSDE.Tuple.AEEq vs the identification behind uniqueness in S_N
# (Cor. 2.2, Prop. 2.4, Thm. 2.5, line 1163)

Lean: AEEq P u v := (forall i : Fin (N+1), u.X i =ae[P] v.X i) and (forall i : Fin (N+1),
u.Y i =ae[P] v.Y i) and (forall i : Fin N, u.Z i =ae[P] v.Z i) and (forall i : Fin (N+1),
u.M i =ae[P] v.M i), for grid-indexed tuples with X, Y, M on {0..N} and Z on {0..N-1}.

Against my locked reading:
- X_i, Y_i a.s. for all i in {0..N}: matches.
- Z_i a.s. for i in {0..N-1} only: matches my reading (a) (the Lean tuple has no Z_N at all), the
  one supported by the S_N norm in the proof of Prop. 2.4 and by Prop. 2.1. The strict reading (b)
  (compare Z_N) is impossible to express here, and would make Cor. 2.2 false, so this is the right
  choice.
- M compared at every grid index, not only at N: equivalent on S_N, since M is a martingale
  (M_i = E_i[M_N] a.s.), so M_N = M'_N a.s. iff M_i = M'_i a.s. for all i. Off S_N it is the
  stronger relation; it is only used for elements of S_N (uniqueness of solutions).
- "a.s." w.r.t. the given measure P, componentwise up to the vector norm: =ae on R^k-valued
  maps is a.s. equality of vectors, the same as componentwise a.s. equality (finitely many
  components).
- Grid-indexed processes instead of processes on [0,T] constant on [t_i,t_{i+1}): equivalent, as
  the values at grid times determine the piecewise-constant process, and a.s. at finitely many
  grid times gives indistinguishability on [0,T) (and at T for X, Y, M).
- It is NOT dt x dP equality (which would ignore t_N); the paper's norm includes the t_N values,
  so grid-wise a.s. equality is the paper's.
- No sigma-algebra parameter: a.s. equality depends only on P, so the show-pitfall does not
  apply.

The definition is one ingredient of the uniqueness claims (coverage partial).

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Processes are grid-indexed (X, Y, M on {0..N}, Z on {0..N-1}) rather than processes on [0,T]
   constant on [t_i, t_{i+1}): a piecewise-constant process on pi_N is determined by its grid
   values, and Z_N never enters the system or the S_N norm.
2. M is compared at every grid index; on S_N this is equivalent to comparing M_N (the S_N norm's
   term), because M_i = E[M_N | F_{t_i}] a.s. for a martingale.
3. Equality is a.s. equality of vectors/matrices, which is the paper's componentwise a.s.
   equality (finitely many components).

Coverage (recorded with the verdict): part of the claim, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T13:07:20Z): none. The author's account (READINGS rows 6 and 23: Z indexed by i < N, a.s. equality at every
index) matches my reading, including the reason for leaving out Z_N.
