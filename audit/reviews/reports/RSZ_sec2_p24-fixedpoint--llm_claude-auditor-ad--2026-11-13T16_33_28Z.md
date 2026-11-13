### RSZ:sec2:p24-fixedpoint: RSZ:sec2:p24-fixedpoint
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source fba45dd0bba70db536e262c2052b00b6aa2164cba02ae8ef7eeeee49f28893a6
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:28Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:38Z):
# Reading of step:RSZ:sec2:p24-fixedpoint (my interpretation)

Context (my reading). Section 2, discrete MV-FBSDE (2.1) on the uniform grid pi_N, driven by a square-integrable martingale W with E_i[dW_i dW_i^*] = tau I_d (l.865-873). S_N (Def. 2.3, l.1095-1108): 4-tuples (X,Y,Z,M) of adapted square-integrable processes on [0,T], constant on [t_i,t_{i+1}) for i<N, M_0=0, M strongly orthogonal to W (M W^* a martingale). The value of Z at t_N=T is not constrained by the definition and does not enter (2.1) or (2.4); the line imposing Z_T=0 is commented out in the source. Equalities are a.s. (l.742-746). (H.1) (l.919-1011): measurable possibly random coefficients, monotonicity, Lipschitz (a.s., all arguments), integrability at the zero argument only; (H.1) does not state that b(t,x,y,z,mu), sigma, f are F_t-measurable (adapted) at every fixed argument. Prop. 2.1 (l.1203-1280): stability estimate, N >= N0, C uniform in N and lambda_0.

Passage l.1469-1473 (identical to p24-contraction; this unit, by its id, I read as the
fixed-point conclusion). Claim: the contraction and Banach's fixed point theorem imply that (2.4)
with lambda in [lambda_0, lambda_0 + c] cap [0,1] and sources bar-data has a unique solution.
Check: fixed points of I_{lambda0+c} are exactly solutions of (2.4) at lambda_0 + c (using the
uniqueness hypothesis at lambda_0 for the converse and the corrected gamma^c). For lambda in
(lambda_0, lambda_0 + c] take c' = lambda - lambda_0 <= c_0. Existence: Banach on the quotient
of S_N by the null space of the seminorm gives u with I(u) ~ u; since I(u) does not depend on
z_N, I(u) is a genuine fixed point. Uniqueness: only modulo the null space, i.e. up to the value
of Z at T (and a.s.). Banach's theorem needs completeness, asserted in p24-norm without proof.
My expected judgment: existence holds; uniqueness 'in S_N' false literally (Z_T free), true
modulo Z_T. Verdict expected: false as printed (as cor22-step2), with that repair.

Comparison (verdict recorded 2026-11-13T16:32:08Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

Fixed points of I_{lambda0+c} are exactly solutions of (2.4) at
lambda_0 + c (with gamma^c corrected); for lambda in (lambda_0, lambda_0 + c] use c' = lambda -
lambda_0. Existence holds: Banach's theorem on the quotient of S_N (complete, see p24-norm) gives u
with I(u) equivalent to u, and since I(u) does not depend on z_N, I(u) is an exact fixed point.
Uniqueness in S_N does not hold.

In S_N as defined (Def. 2.3) the value Z_T = Z_N of the Z-component is any F_T-measurable square-integrable random variable; it enters neither (2.4) nor the S_N quantity of Prop. 2.1. The line imposing Z_T = 0 is commented out of the source. The contraction only identifies fixed points up to the null space of the seminorm, so
'admits a unique solution' (in S_N) fails: from any solution, changing Z at T gives another.
Repair: uniqueness modulo Z_T (or impose Z_T = 0 in S_N). Completeness of S_N, needed for Banach's
theorem, is asserted in p24-norm without proof.

Witness: —
Verdict: false as printed — In S_N as defined (Def. 2.3) the value Z_T = Z_N of the Z-component is any F_T-measurable square-integrable random variable; it enters neither (2.4) nor the S_N quantity of Prop. 2.1. The line imposing Z_T = 0 is commented out of the source. The contraction only identifies fixed points up to the null space of the seminorm, so
'admits a unique solution' (in S_N) fails: from any solution, changing Z at T gives another.
Repair: uniqueness modulo Z_T (or impose Z_T = 0 in S_N). Completeness of S_N, needed for Banach's
theorem, is asserted in p24-norm without proof.

Disagreements with the author's review (shown 2026-11-13T16:32:26Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md row 6 agrees with my finding: Z_N enters no equation and no norm, so with it uniqueness fails and the norm is a seminorm; the Lean drops Z_N.
