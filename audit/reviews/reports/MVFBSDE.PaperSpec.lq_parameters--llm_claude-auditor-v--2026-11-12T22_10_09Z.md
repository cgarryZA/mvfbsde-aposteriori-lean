### RSZ:sec5.1:parameters: MVFBSDE.PaperSpec.lq_parameters
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba1bc53d29bc67c0767 (pl-fp-v1:800069876dc27f50e812cc1811dc050e3d1575bd22bd1b9254941ba2c44fbdf9); source source=RSZ:sec5.1:parameters@a181aa97ace36844eeb317138c1f3334dd2bf79b821178b2129ee91d0c5b09fa
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:09Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:56Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_parameters (line 3514) -- my interpretation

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


Claim: with x_0 = 1, T = 1, c_a = 10/3, sigma = 0.7, c_x = 2, hbar = 2, c_g = 0.3 (x_0 = 1 is printed
twice), (i) -c_x + hbar^2/(4 c_a) < 0 holds: -2 + 4/(40/3) = -2 + 0.3 = -1.7 < 0; and (ii) "hence
(H.1) holds" for (5.1) with these parameters. (ii) follows from the line-3294 claim, which (see
lq_H1) needs c_g > 0; here c_g = 0.3 > 0, so (ii) is true. I read (ii) as (H.1) holding (for some
constants, or with the constants of line 3294: G = 1, alpha = 0.3, beta_1 = 0, beta_2 = 1.7); either
reading is fine. Positivity of x_0, T, c_a, sigma, c_x, hbar is also met.
A faithful Lean statement concludes both the inequality and (H.1) for this generator at these
values (the (H.1) part is the substantive one). One that proves only the numerical inequality is
partial.

Comparison (verdict recorded 2026-11-12T22:08:56Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_parameters

Lean: -2 + 2²/(4·(10/3)) < 0 ∧ ∀ Ω P (S : BrownianSetting P 1), ∃ L, AssumptionH1 P S.filtration 1
(lqInit 1) (lqGenerator Ω (10/3) (7/10) 2 2 (3/10)) 1 (3/10) 0 (2 - 2²/(4·(10/3))) L.
Matches: x_0 = 1, T = 1, c_α = 10/3, σ = 0.7, c_x = 2, h̄ = 2, c_g = 0.3 (argument order of
lqGenerator is cα s cx h cg; checked against the definition), the inequality, and (H.1) with the
constants of line 3294 (G = 1, α = 0.3, β₁ = 0, β₂ = 1.7), i.e. the stronger of the two readings
I allowed. The (H.1) encoding is the one discussed for lq_H1 (per-t L²(𝓕_t) for M², measurability
per (t, μ), no a.s. in front of the expectation inequality); harmless for this deterministic,
time-constant generator.
Verdict: faithful with representation choices, coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices (each harmless for this unit):
1. (H.1)(3) M²(0,T) read as "for every t, L²(𝓕_t)" (the paper defines M² only as adapted square
   integrable processes); the coefficients at (0, δ₀) are constant here, so both readings hold.
2. Measurability read as joint (ω, θ) measurability for each t and μ ∈ P₂; the generator is
   constant in ω and continuous in θ, so any reasonable reading holds.
3. The paper's "for P-a.s. ω" in front of the expectation inequality of (H.1)(1) is dropped; it
   is void for a deterministic generator.
4. The statement quantifies over every probability space (Ω : Type) with a 1-d Brownian setting,
   in place of the paper's one fixed space; the claim does not depend on the space, and for the
   refutation one setting suffices (it exists).
5. 1×1 matrices and vectors for scalars (oneMat, oneVec, G = 1).

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:29Z): none
