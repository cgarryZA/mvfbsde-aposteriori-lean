### RSZ:eq:decouple_lq: MVFBSDE.PaperSpec.lq_decouple
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba164c32d800c17482b (pl-fp-v1:3d84b6e5a44c60f3a8d2936ec2b794e2a3d4b9c299fe2288d4a319d79c22e5ac); source source=RSZ:eq:decouple_lq@59ec7fc5bee0dc706aaae2f806295ac835a2db0073e71db9fb39e990813acb47
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:09Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:55Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_decouple (line 3310, eq. (5.2)) -- my interpretation

Common setting (my reading, Section 5.1, arXiv v3 lines 3265-3290). Equation (5.1) [subequations
(5.1a) forward, (5.1b) backward]: one-dimensional (n = m = d = 1) continuous-time MV-FBSDE driven
by a one-dimensional Brownian motion W on [0,T]:
  dX = -(1/c_a) Y dt + sigma dW, X_0 = x_0;  dY = -(c_x X + (hbar/c_a) E[Y_t]) dt + Z dW, Y_T = c_g X_T.
The paper states x_0, T, c_a, sigma, c_x, hbar > 0. It does NOT list c_g among the positive
constants (c_g is otherwise unrestricted in the printed text; the experiments use c_g = 0.3).
In the paper's generator notation (H.1 / eq. (1.1)): b(t,x,y,z,mu) = -y/c_a, sigma(...) = sigma
(constant), f(t,x,y,z,mu) = c_x x + (hbar/c_a) * (mean of the y-marginal of mu), g(x,nu) = c_g x,
xi_0 = x_0 (deterministic). The mean-field dependence is only through E[Y_t].
Equation numbers in Section 5 (counted in source order myself): (5.1) fbsde_lq, (5.2)
decouple_lq, (5.3) X^P, (5.4) X^{P-1}, (5.5) TrueError, (5.6) errorEstimate, (5.7) N,K,Lambda
choice, (5.8)-(5.12) Section 5.2.


Claim: for the solution (X,Y,Z) of (5.1), there exist deterministic functions eta, xi on [0,T]
with Y_t = eta_t X_t + xi_t for all t in [0,T] (a.s.), and for all t in [0,T] (5.2) holds:
eta_t = -A (A - c_g - (A + c_g) e^{2k(T-t)}) / (A - c_g + (A + c_g) e^{2k(T-t)}),
with k = sqrt(c_x/c_a), A = c_a k = sqrt(c_a c_x); and
xi_t = (hbar/c_a) int_t^T E[Y_s] exp(-(1/c_a) int_t^s eta_u du) ds.
Notes and ambiguities:
- Which hypotheses: the passage relies on the setting (positive parameters) and the existence of
  a (unique) solution; it does not restate -c_x + hbar^2/(4c_a) < 0 or c_g > 0. With c_g >= 0
  (indeed c_g > -A) the denominator of eta never vanishes; for c_g < -A it vanishes at some t if
  T is large, so the formula needs at least that. I read the claim for the parameters of the
  section (positive constants), and a Lean statement assuming c_g > 0 and/or the H.1 condition is
  narrower than the text read literally, but reasonably so; I will judge it as such.
- The xi formula is implicit: it involves E[Y_s] of the solution itself; it is a representation,
  not a closed form. A faithful Lean statement states xi through E[Y_s] of the same solution.
- My own check: Ito with the ansatz gives the Riccati eta' = eta^2/c_a - c_x, eta_T = c_g, and the
  linear ODE xi' = (eta/c_a) xi - (hbar/c_a) E[Y_t], xi_T = 0. I checked numerically that the
  printed eta solves the Riccati with eta_T = c_g (for the experiment's parameters) and that the
  printed xi solves the linear ODE. So (5.2) is correct as printed (given a solution with the
  affine form).
- "Y_t = eta_t X_t + xi_t for all t" -- a.s., for each t, or a.s. for all t simultaneously (both
  equivalent by continuity of paths). The solution concept: adapted, square-integrable,
  continuous-path (X,Y), Z in M^2.
- The statement is about the solution of (5.1) (existence, uniqueness of which the paper takes
  from (H.1) and the literature). A Lean statement that takes a solution as hypothesis (any
  solution) is the natural form; one that also assumes the affine form as hypothesis would be
  weaker than the "there exist eta, xi" part.

Comparison (verdict recorded 2026-11-12T22:09:16Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_decouple (5.2)

Lean: for the setting's positive parameters (c_g unrestricted), every Brownian setting and every
(X, Y, Z) with SolvesMVFBSDE S T (lqInit x0) (lqGenerator ...) X Y Z: ∀ t ∈ [0,T], a.s.,
Y_t = lqEta(t) X_t + lqXi(m)(t), m(r) = E[Y_r] of the same solution.
- lqEta is (5.2)'s η verbatim (c_α√(c_x/c_α) written out); lqXi is (h/cα) ∫_t^T m(s)
  exp(-(1/cα)∫_t^s η_u du) ds (interval integrals, t ≤ T): matches.
- SolvesMVFBSDE (read from `show`; I also read the source of `InM2` and `IsItoIntegrand` for their
  σ-algebras: `StronglyMeasurable[𝓕 t] (U t)` and progressive measurability for `(𝓕 t).prod
  Borel`): X, Y ∈ M² (adapted, jointly measurable, E∫|·|² < ∞), Z and σ(Θ) Itô integrands, b(Θ),
  f(Θ) a.s. integrable, and for each t a.s. the integral forms of (1.1); for (5.1) these are the
  forward and backward equations with laws of (X_s, Y_s, Z_s). This is a standard (possibly more
  permissive: no path continuity) solution concept; since the conclusion is per-t a.s. it is
  harmless.
- "there exist deterministic η, ξ with Y_t = η_t X_t + ξ_t" plus the formulas = the Lean's direct
  assertion with the explicit η, ξ: the same content.
Edge case (flag, not a Lean defect): for c_g < -√(c_α c_x) and T large, the denominator of η
vanishes at some t; the paper's formula is then undefined, Lean's division gives 0. The paper
does not exclude these parameters (c_g is not listed as positive), so the Lean states the printed
claim as printed; whether a solution exists there is unclear (if none does, the case is vacuous).
If the proof needs it, the honest route is a corrected clause with c_g > 0 (as for (H.1)), not a
silent hypothesis. The statement is not proved yet (no acceptance theorem).
Representation choices: per-t a.s. equality; scalar components via `.ofLp 0`; solution concept.
Verdict: faithful with representation choices, coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices: (1) "Y_t = η_t X_t + ξ_t for all t" as: for each t ∈ [0,T], almost
surely (equivalent for continuous versions, and all the paper can mean for an L² process);
(2) "there exist deterministic η, ξ ... and (5.2)" asserted directly with the explicit η and the
ξ of (5.2), with E[Y_s] of the same solution; (3) the solution concept SolvesMVFBSDE (M² processes,
integral equations per t a.s.), the paper's notion up to path regularity, harmless for a per-t
a.s. conclusion; (4) scalar components via `.ofLp 0`. Flag (not a choice): Lean's division is
total where η's denominator vanishes (only possible for c_g < -√(c_α c_x)); the paper does not
exclude those parameters.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:26Z): none
