### RSZ:sec4:continuous-mvfbsde: MVFBSDE.InM2
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash 76c3cb40d6d35a6e0000000000000000 (pl-fp-v1:3200ac10339a526e45e5aa7b3bf0a7a9d591d052218488829f052b9146ba8cfb); source source=RSZ:sec4:continuous-mvfbsde@3c22b3d02b4fe22c9cc0715d8055c7a56bd1faf9a6d9b45172b75f4fdaec3ad4
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:28Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:16Z):
# Reading (mine): the space M^2(0,T; R^k)

Passages: the continuous-MV-FBSDE claim (l. 2379) and the notation (l. 806): "M^2(0,T;R^n) is the
space of all F-adapted R^n-valued square integrable process". Uses in Section 4: (X,Y,Z) in M^2
is the solution class (l. 2407); Remark 4.1 (l. 2592) derives R_pi -> 0 from (X,Y,Z) in M^2 by
dominated convergence; the error ERR uses E int |Z_t - Zhat_i|^2 dt and max_t E|X_t - Xhat_i|^2;
Z bar_i = E_i[int Z ds]/tau needs Z jointly measurable and integrable; H.1(3) puts
b(.,.,0,delta_0) in M^2.
"Square integrable process" is ambiguous; readings:
(a) E int_0^T |U_t|^2 dt < infinity (the H^2 / L^2_F(0,T) space of Bensoussan et al. 2015, cited
    for well-posedness) plus joint measurability;
(b) E|U_t|^2 < infinity for every t (natural for the grid processes of Section 2);
(c) sup_t E|U_t|^2 < infinity or E sup_t |U_t|^2 < infinity.
For Z only (a) makes sense (Z is defined dt x dP-a.e.). For X, Y the paper's ERR needs each
E|X_t|^2 finite, which holds for SDE solutions anyway. The paper's own citations support (a) for
the continuous setting. Adaptedness: "F-adapted", not progressive; with joint measurability that
is equivalent up to modification. A Lean definition choosing (a) with progressive measurability
is faithful (with representation choices); choosing (c) or demanding continuity would be
narrower for Z; demanding only (b) without joint measurability would be broader. The norm on
matrices: Frobenius (l. 790); equivalent norms give the same space.

Comparison (verdict recorded 2026-11-12T17:04:28Z):
# Comparison: InM2

Lean fields (I read the source of this one declaration, `MVFBSDEContinuous/Equation.lean`
l. 39-45, since `show` prints `StronglyMeasurable (U t)` without its sigma-algebra):
- `adapted`: for each t in [0,T], `StronglyMeasurable[F t] (U t)`: U_t is F_t-measurable;
- `measurable`: (omega, s) |-> extendByZero T U s omega measurable for m0 (x) Borel;
- `sq_integrable`: E int_0^T |U_s|^2 ds < infinity (lower integrals).
My reading flagged "square integrable process" as ambiguous and found reading (a),
E int_0^T |U|^2 dt < infinity with joint measurability, supported by the paper's citations and
uses (Remark 4.1, Z bar_i, the ds integrals). Lean takes (a), with adaptedness as printed
("F-adapted", not progressive). The filtration is a parameter (the augmented F in uses).
Representation choices: the resolution of the ambiguity in favour of (a); joint measurability,
implicit in the paper, made explicit. Not narrower than (a) (no continuity, no sup-moment).
Note for users: (a) does not by itself give E|U_t|^2 < infinity at each t, which ERR, ERR_pi and
R_pi read for X and Y; for solutions of (1.1) it follows from the equations, but a statement that
needs it for a general M^2 process would need it separately. I did not check those statements
(not my units).

Witness: —
Verdict: faithful with representation choices — # Representation choices

1. "Square integrable process" read as E int_0^T |U_t|^2 dt < infinity (reading (a)), the
   M^2/H^2 space of the cited well-posedness theory and the one the paper's uses need for Z; the
   other readings (each E|U_t|^2 finite, or a sup-moment) are not chosen. Harmless for the
   continuous solution class, where X and Y have finite moments at every t by the equations.
2. Joint measurability on Omega x [0,T] (stated for the extension by zero), implicit in the
   paper, is made explicit; adaptedness is exactly "U_t is F_t-measurable for t in [0,T]".

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:04:39Z): # Disagreements

None with READINGS row 47. I note, as in my comparison, that the time-integral reading does not
give E|U_t|^2 < infinity at each t, which ERR, ERR_pi and R_pi read for X and Y (row 21 uses the
pointwise reading for grid processes); for solutions of (1.1) it follows from the equations, so
statements using those quantities should get it from SolvesMVFBSDE, or assume it, explicitly.
