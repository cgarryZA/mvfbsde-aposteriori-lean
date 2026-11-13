### RSZ:sec2:cor22-step2: RSZ:sec2:cor22-step2
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source de7e63f31798c7deabdfa2d77fc008e9a34cb6a9c0acab8e931ac800dde053ff
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:26Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:38Z):
# Reading of step:RSZ:sec2:cor22-step2 (my interpretation)

Context (my reading). Section 2, discrete MV-FBSDE (2.1) on the uniform grid pi_N, driven by a square-integrable martingale W with E_i[dW_i dW_i^*] = tau I_d (l.865-873). S_N (Def. 2.3, l.1095-1108): 4-tuples (X,Y,Z,M) of adapted square-integrable processes on [0,T], constant on [t_i,t_{i+1}) for i<N, M_0=0, M strongly orthogonal to W (M W^* a martingale). The value of Z at t_N=T is not constrained by the definition and does not enter (2.1) or (2.4); the line imposing Z_T=0 is commented out in the source. Equalities are a.s. (l.742-746). (H.1) (l.919-1011): measurable possibly random coefficients, monotonicity, Lipschitz (a.s., all arguments), integrability at the zero argument only; (H.1) does not state that b(t,x,y,z,mu), sigma, f are F_t-measurable (adapted) at every fixed argument. Prop. 2.1 (l.1203-1280): stability estimate, N >= N0, C uniform in N and lambda_0.

Passage l.1283-1288 (identical to cor22-step1; this unit, by its id, I read as the second part:
the conclusion). Claim: Prop. 2.1 directly implies Corollary 2.2: for N >= N0, every lambda_0,
every data, (2.4) has at most one solution in S_N.
What follows from the vanishing RHS: agreement a.s. of X_i, Y_i (i <= N), Z_i (i < N), M_N, hence
of M_i = E_i[M_N] and, by piecewise constancy, of all components on [0,T) and of X_T, Y_T, M_T.
Not controlled: Z_T = Z_N. In S_N as defined, Z_N is any F_T-measurable square-integrable value,
and (2.4) does not involve it. So two solutions differing only in Z_N are both in S_N.
Possible readings: (a) literal: S_N elements are processes, Z_T free -> 'at most one' fails;
(b) S_N modulo the null space of the S_N-norm (or with Z_T = 0 imposed, as the commented-out line
did) -> uniqueness holds.
My expected judgment: literal reading false (counterexample: a solution at lambda_0 = 0 exists by
Lemma 2.4; change Z at T only); holds under reading (b).

Comparison (verdict recorded 2026-11-13T16:32:06Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

Prop. 2.1 with equal data controls X_i, Y_i (i <= N), Z_i (i < N) and
M_N, hence M (as M_i = E_i M_N) and every component on [0,T) and X_T, Y_T, M_T. It does not
control Z_T, which is free in S_N and absent from (2.4). So 'at most one solution in S_N' does not
follow and is false literally.

In S_N as defined (Def. 2.3) the value Z_T = Z_N of the Z-component is any F_T-measurable square-integrable random variable; it enters neither (2.4) nor the S_N quantity of Prop. 2.1. The line imposing Z_T = 0 is commented out of the source. Counterexample: by Lemma 2.4 the lambda = 0 system has a solution (X,Y,Z,M) in S_N; replacing
Z_T by Z_T + 1 gives a second, different element of S_N solving the same system. Repair: state
uniqueness modulo the value of Z at T (equivalently in the quotient of S_N by the null space of the
S_N norm), or add Z_T = 0 to the definition of S_N.

Witness: —
Verdict: false as printed — In S_N as defined (Def. 2.3) the value Z_T = Z_N of the Z-component is any F_T-measurable square-integrable random variable; it enters neither (2.4) nor the S_N quantity of Prop. 2.1. The line imposing Z_T = 0 is commented out of the source. Counterexample: by Lemma 2.4 the lambda = 0 system has a solution (X,Y,Z,M) in S_N; replacing
Z_T by Z_T + 1 gives a second, different element of S_N solving the same system. Repair: state
uniqueness modulo the value of Z at T (equivalently in the quotient of S_N by the null space of the
S_N norm), or add Z_T = 0 to the definition of S_N.

Disagreements with the author's review (shown 2026-11-13T16:32:22Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md row 6 agrees with my finding: Z_N enters no equation and no norm, so with it uniqueness fails and the norm is a seminorm; the Lean drops Z_N.
