### RSZ:sec4:continuous-mvfbsde: MVFBSDE.extendByZero
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash 46e4150db19ea0fa3a32763fe414bd30 (pl-fp-v1:b7fca09a6623cb14c387f2555732ba53f1d4f5cdbb619e3b431efb703f461451); source source=RSZ:sec4:continuous-mvfbsde@3c22b3d02b4fe22c9cc0715d8055c7a56bd1faf9a6d9b45172b75f4fdaec3ad4
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:30Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:16Z):
# Reading (mine): extension by zero

Passage: continuous-MV-FBSDE claim (l. 2379). The paper prints no "extension by zero". In my
reading the only place such a device could correspond to is technical: integrands or processes
defined on [0,T] being extended to the half-line (or to all times) by 0 outside [0,T], or a
truncation 1_{[0,t]} H used to write int_0^t H dW as an integral over [0,T]. Judged as a
representation device: faithful only if it is harmless, i.e. the paper's integrals on [0,T] or
[0,t] are recovered exactly (both endpoints handled: an indicator of [0,t] vs [0,t) changes
nothing for dt or dW integrals). Anything it adds to statements (e.g. a different value of a
process inside [0,T]) would be a discrepancy.

Comparison (verdict recorded 2026-11-12T17:04:27Z):
# Comparison: extendByZero

Lean: extendByZero T H s omega = indicator of Icc 0 T applied to s |-> H s omega: H on [0,T], 0
elsewhere. The paper prints no such object; in my reading it is a device to integrate processes
given on [0,T] over all of R or over [0,t]. It keeps the values on the closed interval [0,T] (both
endpoints) and changes nothing inside it, so every integral over a subinterval of [0,T] is
unchanged. A representation device, harmless.

Witness: —
Verdict: faithful with representation choices — # Representation choices

1. A device not printed in the paper: values on [0,T] are kept (closed interval, both
   endpoints), values outside are set to 0. Every ds or dW integral over a subinterval of [0,T]
   is unchanged, and no statement reads the values outside [0,T].

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:04:41Z): # Disagreements

none
