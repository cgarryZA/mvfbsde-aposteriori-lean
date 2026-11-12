### RSZ:eq:TrueError, RSZ:eq:decouple_lq, RSZ:eq:errorEstimate, RSZ:eq:fbsde_lq, RSZ:sec5.1:H1-verification, RSZ:sec5.1:Z-formula, RSZ:sec5.1:mean-Y, RSZ:sec5.1:parameters: MVFBSDE.lqInit
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash e0f0dc3e16adc144a2796695cd1b0282 (pl-fp-v1:f151692382fc65d3d990dbea03255348b3438fb95ed097ab86c827c002f288e8); source source=RSZ:eq:fbsde_lq@0874fe9ced2f17bd792c11a428f5ee496d4782ced5b0294b8d1ca90ed8af36eb
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:59Z):
# Reading: def:MVFBSDE.lqInit (my interpretation)

Passage: (5.1a), "X_0 = x_0", with x_0 > 0 a given constant. In the paper's general frame the
initial condition xi_0 is an element of L^2(F_0; R^n) (Section 2, (2.1), (H.1)(3)). For the
example, xi_0 is the deterministic random variable omega |-> x_0 in R^1 (n = 1). Later x_0 = 1.

Faithful: the constant random variable equal to x_0 (as an element of R^1 or of the library's
1-dimensional type), for an arbitrary real parameter x_0 (positivity is a hypothesis of the
claims, not of the definition). Since it is constant it is F_0-measurable and square integrable;
the definition need not assert that. Defect: a value other than x_0, a random value, dependence
on other parameters in a way that changes the value.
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
# Comparison: def:MVFBSDE.lqInit

Verdict: faithful with representation choices.

Lean: lqInit x0 : Ω → Vec 1 := fun _ => oneVec x0, the constant random variable x_0 in R^1. Matches X_0 = x_0 of (5.1a) as xi_0 in the paper's frame. No measurability or integrability is stated in the definition; for a constant map these hold for every σ-algebra, so nothing is lost. Ω is an arbitrary type; positivity of x_0 is (correctly) not part of the definition.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- Initial value as a constant map Ω → Vec 1 via oneVec: the paper's xi_0 ∈ L^2(F_0; R^1) equal to x_0; constant maps are F_0-measurable and square integrable, so the membership the paper asserts holds automatically.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:26Z): none
