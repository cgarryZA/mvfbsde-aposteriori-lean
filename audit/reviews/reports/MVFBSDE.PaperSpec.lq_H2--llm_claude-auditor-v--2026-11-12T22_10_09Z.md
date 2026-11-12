### RSZ:sec5.1:H2-verification: MVFBSDE.PaperSpec.lq_H2
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba1e01240e04fe7b9c4 (pl-fp-v1:dcf5a63709f4fb12a7487c8028a1967fbebfd458735af1451a4b97def9ba8774); source source=RSZ:sec5.1:H2-verification@07ebff57a48b2d62eff991b85b8967dfdbee48416cf9dad01c5e3edadb77d163
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:09Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:55Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_H2 (line 3306, (H.2) for (5.1)) -- my interpretation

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


Claim: the generator of (5.1) satisfies (H.2) (assum:time_reg, lines 2418-2428): there is an
increasing omega_bar: [0,inf] -> [0,inf], vanishing and continuous at 0, with, for a.e. omega, all
t, s in [0,T], all (x,y,z), all mu in P_2(R^3) and phi = b, sigma, f:
|phi(t,x,y,z,mu) - phi(s,x,y,z,mu)| <= omega_bar(|t-s|). (g is not involved.)
Reason printed: all coefficients are constant in t, so omega_bar = 0 works. No hypothesis on the
parameters is needed (the sentence carries none beyond the setting). "Increasing" I read as
non-decreasing (the zero function must be admissible for the paper's own reasoning); a Lean
statement demanding strictly increasing would still be satisfiable (e.g. omega_bar(r) = r) and
thus also fine. Whether the Lean takes omega_bar on [0,inf] or [0,inf) is immaterial here.
The claim is essentially trivial; check that the Lean's (H.2) is the paper's (all three of b,
sigma, f; all mu in P_2; uniform in (x,y,z,mu)) and that it is applied to the same generator as
for (H.1).

Comparison (verdict recorded 2026-11-12T22:09:16Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_H2

Lean: ∀ x0 T cα s cx h cg with the six positivity hypotheses, ∀ Ω P (S : BrownianSetting P 1),
∃ ρ : [0,∞] → [0,∞], TimeRegularity P T (lqGenerator Ω cα s cx h cg) ρ, where TimeRegularity =
Monotone ρ ∧ ρ 0 = 0 ∧ ContinuousAt ρ 0 ∧ outside one null set, ∀ t s ∈ [0,T], ∀ θ, ∀ μ ∈ P₂:
‖φ(t,θ,μ) - φ(s,θ,μ)‖ ≤ ρ(|t-s|) for φ = b, σ, f.
Matches (H.2) (lines 2418-2428): domain [0,∞], monotone (= "increasing" read as non-decreasing,
as I expected), vanishing and continuous at 0, the three coefficients, all states and all μ ∈ P₂,
a.s. in ω. Same generator as for (H.1). c_g unrestricted (the claim needs nothing).
Representation choices: ρ valued in ENNReal with the norm in extended form (the paper's [0,∞]);
the BrownianSetting binder S is unused (only fixes the setting of the section; it cannot make the
statement vacuous in a way that matters, since the conclusion does not depend on it and settings
exist); the positivity hypotheses are the section's standing ones.
Verdict: faithful with representation choices, coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the modulus ρ takes values in [0,∞] as ENNReal and the differences are
compared in extended norm (the paper's ω̄ : [0,∞] → [0,∞]); (2) "increasing" as Monotone
(non-decreasing), the reading under which the paper's own argument (constant coefficients, ω̄ = 0)
works; (3) an unused Brownian-setting binder and the section's standing positivity hypotheses.
None changes the content.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:26Z): none
