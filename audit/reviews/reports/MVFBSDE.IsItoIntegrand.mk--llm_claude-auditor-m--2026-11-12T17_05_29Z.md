### RSZ:sec4:continuous-mvfbsde: MVFBSDE.IsItoIntegrand.mk
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash d557ab3fee8db62b0000000000000000 (pl-fp-v1:1103325641edef1f1b3c03b817b43f1b1b619593b3d97039a4ead3db3f29932f); source —
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:29Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:16Z):
# Reading (mine): constructor of the integrand class

Read with IsItoIntegrand (l. 2379). The constructor bundles the two conditions: measurability
(progressive or adapted-and-jointly-measurable w.r.t. F) and E int_0^T |H|^2 dt < infinity.
Judged on whether these are exactly its fields.

Comparison (verdict recorded 2026-11-12T17:04:28Z):
# Comparison: IsItoIntegrand.mk

Lean fields (I read the source of this one declaration, `MVFBSDEContinuous/Ito.lean` l. 44-52,
to see the sigma-algebras, since `show` prints them without it):
- `measurable`: (omega, s) |-> extendByZero T H s omega is measurable for m0 (x) Borel(R);
- `progressive`: for each t in [0,T], (omega, s) |-> 1_{[0,t]}(s) H_s(omega) is strongly
  measurable for `(F t).prod Borel` = F_t (x) B(R);
- `sq_integrable`: int^- omega int^-_{[0,T]} |H_s(omega)|^2 ds dP < infinity.
This is progressive measurability on [0,T] for the filtration passed (in uses, the augmented F)
and E int_0^T |H|^2 ds < infinity: the standard class of my reading. The `measurable` field is
implied by `progressive` at t = T (F_T <= m0) and is redundant, harmless.
Representation choice: progressive measurability rather than "adapted and jointly measurable";
every adapted measurable process has a progressive modification (equal dt x dP-a.e.), so the
class is the same up to modification, which is all the paper's integrals see. Norm: whatever the
type carries (Frobenius for `Mat`). Edge: for T < 0 the conditions are vacuous; the paper has
T > 0.

The constructor takes exactly these three conditions.

Witness: —
Verdict: faithful with representation choices — # Representation choices

1. Progressive measurability (F_t (x) B on Omega x [0,t] for each t in [0,T]) instead of
   "adapted and jointly measurable": equal classes up to modification, and the paper's Ito
   integral is defined through that modification.
2. Joint measurability is stated for the extension by zero to all of R: equivalent to
   measurability on Omega x [0,T].
3. Square integrability as a lower Lebesgue integral of the extended norm: equal to
   E int_0^T |H|^2 ds < infinity.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:04:39Z): # Disagreements

none
