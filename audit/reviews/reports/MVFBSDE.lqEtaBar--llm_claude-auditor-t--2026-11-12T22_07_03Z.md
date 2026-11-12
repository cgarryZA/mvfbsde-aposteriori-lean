### RSZ:sec5.1:mean-Y: MVFBSDE.lqEtaBar
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash fa593cbdf081d061051c8b019427bcf7 (pl-fp-v1:d088506b3a6c695537f33ad60e46df24b4784f4371e0fa498a1ae32b9088034c); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:59Z):
# Reading: def:MVFBSDE.lqEtaBar (my interpretation)

Passage: lines ~3323-3333 (the mean of Y). B := 1/c_alpha, C := "C_x", D := -hbar/(2 c_alpha),
delta^{+/-} := -D +/- sqrt(D^2 + B C), and with E(t) := exp((delta^+ - delta^-)(T - t)):
  etabar_t = [ -C (E(t) - 1) - c_g (delta^+ E(t) - delta^-) ] /
             [ (delta^- E(t) - delta^+) - c_g B (E(t) - 1) ].
Ambiguity: the paper writes C = C_x (capital), a symbol defined nowhere; the only candidate is
the parameter c_x. My reading: C = c_x (typographical slip). I checked independently that with
C = c_x, etabar solves the Riccati equation etabar' = B etabar^2 + 2D etabar - C with etabar_T =
c_g, which is what E[Y] = etabar E[X] with the means' ODE requires; so c_x is the paper's intent.
A Lean definition using c_x is a reading of a typo, to be named, not a defect.
Check: etabar_T = c_g. Denominator sign: delta^- < 0 < delta^+ for B C > 0, and at t near T the
denominator is about delta^- - delta^+ < 0; for c_g >= 0 it stays negative (both terms <= 0).
Defects: sign of D, hbar/(2 c_alpha) vs hbar/c_alpha, swapped delta^+/-, (T - t) vs t.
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

Comparison (verdict recorded 2026-11-12T22:06:08Z):
# Comparison: def:MVFBSDE.lqEtaBar

Verdict: faithful with representation choices.

Lean: let B = 1/cα, C = cx, D = -h/(2cα), δp = -D + √(D²+BC), δm = -D - √(D²+BC), E = exp((δp-δm)(T-t)); value (-C(E-1) - cg(δp E - δm)) / ((δm E - δp) - cg B (E-1)). Matches the printed formula term by term, signs and the (T - t) orientation. The one interpretation: the paper prints C = C_x, a symbol never defined; Lean uses c_x, which my reading had chosen independently (with C = c_x, η̄ solves the Riccati equation of the means with η̄_T = c_g).

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- C = c_x for the printed 'C = C_x': a reading of a typographical slip (no other C_x exists in the paper); verified independently that c_x is the value consistent with E[Y] = η̄ E[X]. This is an interpretation of the printed text, recorded as such.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:27Z): None. The author reads C = C_x as c_x, as I did independently before seeing the Lean.
