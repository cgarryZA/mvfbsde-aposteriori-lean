### RSZ:sec5.1:Z-formula: MVFBSDE.PaperSpec.lq_Z
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba12ade926e46ece637 (pl-fp-v1:323990999a7d96f9a9bc498de14521a6fb28b1e3c5355fa147f8b5f59276cfb9); source source=RSZ:sec5.1:Z-formula@8d6139cc40cad8d06f0cca188fabc8a697d9be8023ed7cb9126535cd2e3a808d
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:09Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:56Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_Z (line 3335) -- my interpretation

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


Claim: for the solution (X,Y,Z) of (5.1), with Y_t = eta_t X_t + xi_t from (5.2), Ito's formula
implies Z is deterministic and Z_t = sigma eta_t for all t in [0,T].
- Z is an M^2 process, defined up to dt x dP-null sets; "for all t" can only mean that a version
  equals sigma eta_t, i.e. Z = sigma eta dt x dP-a.e. (or for a.e. t, a.s.). A Lean statement
  "for a.e. (t, omega)" or "for each t, a.s." (if Z is assumed to have a given version) is a
  representation choice; "for every t and every omega" for an arbitrary solution Z would be
  stronger than true and so could only hold for a chosen version.
- Hypotheses: the solution of (5.1) and its affine decoupling (from (5.2)), eta differentiable (C^1).
  Derivation: dY = (eta' X + xi' - eta(eta X + xi)/c_a) dt + eta sigma dW; uniqueness of the
  semimartingale decomposition gives Z = sigma eta. Parameters as in the setting.
- "Deterministic" is part of the claim and follows from the formula.

Comparison (verdict recorded 2026-11-12T22:09:16Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_Z

Lean: same setting and solution hypothesis; for P ⊗ (Lebesgue on [0,T])-a.e. (ω, t):
Z_t(ω) = s · lqEta(t) (as a 1×1 matrix).
Matches my reading: "Z deterministic and Z_t = σ η_t for all t" can only hold for a version of Z,
and the Lean's dP⊗dt-a.e. identification is exactly the content for an M²/Itô-integrand Z.
"Deterministic" follows. No added hypothesis (the decoupling (5.2) is not assumed; it is part of
what the proof must use, as in the paper, which derives Z from the decoupling field). c_g
unrestricted as printed (same edge-case flag on η's denominator as lq_decouple). Not proved yet.
Representation choice: a.e. equality in (ω, t) in place of "for all t".
Verdict: faithful with representation choices, coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choice: "Z_t = σ η_t for all t" as equality dP ⊗ dt-almost everywhere on Ω × [0,T];
Z is an M²/Itô-integrand process determined only up to such null sets, so this is the content of
the printed claim. "Deterministic" follows.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:27Z): none
