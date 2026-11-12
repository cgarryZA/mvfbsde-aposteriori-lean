### RSZ:eq:TrueError, RSZ:eq:decouple_lq, RSZ:sec5.1:Z-formula, RSZ:sec5.1:euler-milstein: MVFBSDE.lqEta
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash c579c5bd5ca0bcd2797b10064fdee79d (pl-fp-v1:3aa0ddbb23d18997e66cfc6a895624cbc57a4ff39dc9241992e7c866bafdfb47); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:59Z):
# Reading: def:MVFBSDE.lqEta (my interpretation)

Passage: (5.2), first line (line ~3319), also used in (5.5), Z_t = sigma eta_t and the drift of
X^MS. Write a := sqrt(c_x / c_alpha) and A := c_alpha * a (= sqrt(c_x c_alpha) for positive
parameters), E(t) := exp(2 a (T - t)). Then for t in [0,T]
  eta_t = - A * (A - c_g - (A + c_g) E(t)) / (A - c_g + (A + c_g) E(t)).
Parameters: c_alpha, c_x, c_g, T; deterministic function of t. Check: eta_T = c_g. The Lean form
may use sqrt(c_x/c_alpha) literally or an algebraically equal expression; for c_x, c_alpha > 0,
c_alpha*sqrt(c_x/c_alpha) = sqrt(c_x c_alpha) (an equal rewriting, fine for positive params,
not for other signs). Denominator: for c_g >= 0 (indeed c_g > -A) and t <= T it is positive; Lean's
x/0 = 0 matters only outside this range. Domain t in [0,T]; values outside are irrelevant.
Defect: misplaced sign, a vs 2a in the exponent, (T - t) vs t, A vs c_alpha.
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
# Comparison: def:MVFBSDE.lqEta

Verdict: faithful.

Lean: lqEta cα cx cg T t = -cα·√(cx/cα)·((cα√(cx/cα) - cg - (cα√(cx/cα) + cg)·exp(2√(cx/cα)(T-t))) / (cα√(cx/cα) - cg + (cα√(cx/cα) + cg)·exp(2√(cx/cα)(T-t)))). Symbol by symbol the printed (5.2), first line: leading -c_α√(c_x/c_α), numerator with minus, denominator with plus, exponent 2√(c_x/c_α)(T-t). Lean's x/0 = 0 and √ of a negative = 0 only matter for parameters outside the paper's positivity range (for c_g ≥ 0 the denominator is positive). Literal transcription.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:27Z): None. I agree with READINGS row 66: the transcription is literal, and the denominator can vanish
only for c_g < 0 (more precisely c_g <= -sqrt(c_x c_alpha) region), outside what the paper uses;
whether the statements built on lqEta should take c_g >= 0 is a question for those spec units.
