### RSZ:sec4:continuous-mvfbsde: MVFBSDE.SolvesMVFBSDE.mk
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash 6eb2fe53c5ed1bc70000000000000000 (pl-fp-v1:3a5a22a4fa2ff6b601ea8a3fa4e01944d23568b19f7510ea1e49e79fd3c4fb2f); source —
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:29Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:17Z):
# Reading (mine): constructor of the solution predicate

Read with SolvesMVFBSDE (l. 2379, (1.1)). The constructor bundles: (X,Y,Z) in M^2 (each component
or the triple), the forward equation for all t in [0,T] a.s., and the backward equation for all t
in [0,T] a.s. (and whatever integrability makes the integrals meaningful, if Lean needs it
explicitly; such an extra field is harmless only if it follows from M^2 and H.1). Judged on
whether its fields are exactly these.

Comparison (verdict recorded 2026-11-12T17:04:29Z):
# Comparison: SolvesMVFBSDE.mk

Lean (parameters: setting S, T, xi0 : Omega -> R^n, generator gen, X, Y, Z), fields:
- X_mem, Y_mem: X, Y in InM2 for S.filtration on [0,T];
- Z_mem: Z an Ito integrand (progressive, L^2) for S.filtration;
- sigma_mem: s |-> sigma(omega, s, Theta_s(omega), law P Theta_s) an Ito integrand;
- b_integrable, f_integrable: a.s., s |-> b(...), f(...) integrable on [0,T];
- forward: for every t in [0,T], a.s., X_t = xi0 + int_{[0,t]} b(s, Theta_s, law Theta_s) ds
  + (int_0^t sigma(...) dW);
- backward: for every t in [0,T], a.s., Y_t = g(X_T, law X_T) + int_{[t,T]} f(...) ds
  - (int_0^T Z dW - int_0^t Z dW).
Theta = tripleProcess X Y Z; law P V = Measure.map V P (from the expansion text); the Ito
integral is `S.itoIntegral` (reviewed). Each Theta_s is measurable for s in [0,T] (X, Y adapted,
Z progressive), so the laws are genuine pushforwards.
Matches my reading: both equations; the law of the triple in b, sigma, f and the law of X_T in g;
the sign of the Z dW term; int_t^T Z dW as the difference; xi0 at t = 0 and Y_T = g(X_T, law X_T)
at t = T as consequences; "for every t, a.s." (my reading's first option); the generator is
evaluated pathwise at omega; existence/uniqueness is not built in; xi0 in L^2(F_0) and H.1 are not
part of the definition (they are hypotheses of the statements that use it).
Differences, all representation choices (detail file):
(1) Z is required progressive (IsItoIntegrand) where the paper says Z in M^2 (adapted). A paper
solution's Z has a progressive modification Z' with Z'_s = Z_s a.s. for every s (hence equal
dt x dP-a.e.), which leaves the laws, the ds integrals and the dW integral unchanged; so solutions
correspond up to modification of Z.
(2) sigma_mem, b_integrable, f_integrable state that the integrals in (1.1) exist (the Lean
Bochner integral would otherwise be 0, and the Ito integral needs its integrand class). The
printed equation presupposes them; under H.1 with Theta in M^2 the L^2 bounds follow (Lipschitz
plus b(.,.,0,delta_0) in M^2), while measurability in s of the composite is presupposed by the
paper rather than derived. They make explicit what the printed equation needs to have a meaning;
no printed solution is excluded.
(3) Integrals over closed intervals [0,t], [t,T]: same Lebesgue integrals as over (0,t], (t,T].
(4) Only "for each t, a.s.", not indistinguishability: as printed (no path regularity required).
Nothing narrower or broader beyond these. T > 0 is not required by the definition; harmless.

The constructor takes exactly these eight fields.

Witness: —
Verdict: faithful with representation choices — # Representation choices

1. Z progressive (Ito-integrand class) instead of adapted in M^2: equal up to a modification
   of Z that changes no law, no ds or dW integral, so solutions correspond up to modification.
2. Explicit existence conditions for the integrals of (1.1) (sigma(...) an Ito integrand, b(...)
   and f(...) a.s. integrable on [0,T]): the printed equation is meaningful only under them, so
   no printed solution is excluded; they also prevent the Lean integrals from defaulting to 0.
3. Closed integration intervals: same Lebesgue integrals.
4. Laws as pushforward measures (`Measure.map`), of the triple in Euclidean R^{n+m+md}.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:04:40Z): # Disagreements

None with READINGS rows 48-51. Row 48 says the progressive modification is "not used here": so
Z_mem asks progressive measurability of Z itself, where the paper asks adaptedness; I classed this
as a representation choice because solutions correspond up to a modification of Z that changes
no law and no integral, but a statement claiming uniqueness among SolvesMVFBSDE solutions would
be about a slightly smaller class than the paper's M^2 (up to modification, the same).
