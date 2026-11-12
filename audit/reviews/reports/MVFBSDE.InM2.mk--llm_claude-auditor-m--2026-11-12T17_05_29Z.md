### RSZ:sec4:continuous-mvfbsde: MVFBSDE.InM2.mk
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash 7b3a804e3e30413c0000000000000000 (pl-fp-v1:ff5630fe33a10e86ede2bcd98123472bf7d177a58f4e85500445e170ce3a91a5); source —
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:29Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:16Z):
# Reading (mine): constructor of M^2 membership

Read with InM2 (l. 2379, l. 806). The constructor bundles: F-adaptedness (or progressive
measurability) and square integrability in the chosen sense. Judged on whether its fields are
exactly those.

Comparison (verdict recorded 2026-11-12T17:04:28Z):
# Comparison: InM2.mk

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

The constructor takes exactly these three conditions.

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
