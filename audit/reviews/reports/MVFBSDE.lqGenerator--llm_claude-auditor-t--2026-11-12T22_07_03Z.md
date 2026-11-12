### RSZ:eq:TrueError, RSZ:eq:decouple_lq, RSZ:eq:errorEstimate, RSZ:eq:fbsde_lq, RSZ:sec5.1:H1-verification, RSZ:sec5.1:H2-verification, RSZ:sec5.1:Z-formula, RSZ:sec5.1:mean-Y, RSZ:sec5.1:parameters: MVFBSDE.lqGenerator
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 40460010a5513fc7b92d5a9e1f9e5453 (pl-fp-v1:fcfe7415dfd90f067f6233a114d6f31a7912d7271bd92031afbc93283b681544); source source=RSZ:eq:fbsde_lq@0874fe9ced2f17bd792c11a428f5ee496d4782ced5b0294b8d1ca90ed8af36eb
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:59Z):
# Reading: def:MVFBSDE.lqGenerator (my interpretation)

Passage: (5.1), lines ~3268-3283, used by every Section 5.1 claim. The example in the paper's
general form (Section 2 / (H.1)), n = m = d = 1, deterministic coefficients:
- forward drift dX = -(1/c_alpha) Y dt + sigma dW:  b(omega, t, x, y, z, mu) = -(1/c_alpha) y.
  No dependence on t, x, z, mu, omega.
- forward diffusion: sigma(omega, t, x, y, z, mu) = sigma, the constant (a 1x1 matrix).
- backward: dY = -(c_x X + (hbar/c_alpha) E[Y_t]) dt + Z dW. With the paper's convention
  dY = -f dt + Z dW, f(omega, t, x, y, z, mu) = c_x x + (hbar/c_alpha) * (mean of the y-marginal
  of mu), where mu is the joint law of (X_t, Y_t, Z_t) in P_2(R^{1+1+1}); the mean is
  int y' mu(dx' dy' dz'). Sign: f enters with a minus, so f is + c_x x + ...
  The mean-field term depends ONLY on the Y-marginal mean, not on x or z marginals, and the
  coefficient of the own state y is 0 in f.
- terminal: g(omega, x, nu) = c_g x, no dependence on nu.
Edge cases: c_alpha appears as a divisor; the paper assumes c_alpha > 0, so a Lean division that
returns 0 at c_alpha = 0 is irrelevant under the claims' hypotheses. The integral of the
y-coordinate is defined for mu in P_2 (finite second moment hence first); if the Lean measure
space is all probability measures, the Bochner integral is totalised (0 when not integrable),
harmless on P_2 measures and on laws of L^2 variables. Everything else is a direct translation.
Defects to look for: sign of f; wrong marginal (mean of x instead of y); hbar/c_alpha vs
hbar*c_alpha; drift using x or Y-mean instead of own y; g depending on nu; sigma not constant.
Setting (my reading of Section 5.1 of arXiv v3, lines 3265-3530). Equation numbers, checked
against the source (\numberwithin{equation}{section}; a subequations block is one number):
(5.1) = eq:fbsde_lq (5.1a fwd, 5.1b bwd), (5.2) = eq:decouple_lq, (5.3) = eq:X^P,
(5.4) = eq:X^P-1, (5.5) = eq:TrueError, (5.6) = eq:errorEstimate, (5.7) = eq:NKLambda.
The example is scalar: n = m = d = 1. Parameters x_0, T, c_alpha, sigma, c_x, hbar are stated
positive (line ~3283); c_g is NOT in that list (it appears only in Y_T = c_g X_T and later is set
to 0.3). Grid: uniform pi_N, tau_N = T/N, t_i = i tau_N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
In the paper's general frame (Section 2, (2.1)/(H.1)) the generator is (b, sigma, f, g) with
b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> ..., g : Omega x R^n x
P_2(R^n) -> R^m, and the backward equation is Delta Y = -f tau + Z Delta W + Delta M. This is my
interpretation, not the paper's words.

Comparison (verdict recorded 2026-11-12T22:06:07Z):
# Comparison: def:MVFBSDE.lqGenerator

Verdict: faithful with representation choices.

Lean: Generator Ω 1 1 1 with b ω t θ μ = -((1/cα)•θ.y); σ ω t θ μ = oneMat s (1x1 matrix with entry s); f ω t θ μ = cx•θ.x + (h/cα)•∫θ'.y dμ; g ω x ν = cg•x. Checked against (5.1) and the convention ΔY = -f τ + Z ΔW of (2.1): b = -(1/c_α)y ✓ (own y, not x, not a mean), σ constant ✓, f = c_x x + (h̄/c_α)·(mean of the y-marginal of μ) ✓ (sign +, since dY = -(...)dt), g = c_g x, independent of ν ✓; all independent of ω and t ✓. Triple.x / Triple.y read the x- and y-blocks of the triple (Fin n ⊕ Fin m ⊕ ...), confirmed from the shown definitions. Difference: the measure argument ranges over all Measure (Triple 1 1 1), not P_2(R^3); the Bochner integral is 0 when θ'.y is not integrable (or μ not finite). On P_2 measures and on laws of L^2 triples, which is everywhere the paper evaluates f, the integral is the paper's E[Y]. No σ-algebra is involved in this definition (the pitfall does not arise).

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- Measure argument over every measure on R^3 rather than P_2(R^3); off P_2 the y-mean is Lean's totalised Bochner integral (0 if not integrable). On P_2, and on laws of L^2 triples where the paper uses f, it is exactly E[Y_t]: harmless.
- Scalars as Vec 1 / Mat 1 1 via oneMat and the EuclideanSpace triple; identifications of R with R^1, R^{1x1}.
- c_α = 0 would make 1/c_α = 0 in Lean; the paper assumes c_α > 0, so this case never arises under the claims.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:26Z): No disagreement with the author's account (READINGS row 65). One remark, not a disagreement
about this definition: the author leaves c_g unconstrained "as printed", which is right for the
definition; but the (H.1) verification with alpha = c_g, beta_1 = 0 needs alpha + beta_1 = c_g > 0,
which the paper's list of positive constants omits. That is an assumption the paper omits in the
H.1-verification claim (for the reviewer of that spec), not a defect of lqGenerator.
