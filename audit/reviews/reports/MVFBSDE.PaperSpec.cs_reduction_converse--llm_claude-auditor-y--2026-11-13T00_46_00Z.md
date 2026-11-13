### RSZ:sec5.2:reduction: MVFBSDE.PaperSpec.cs_reduction_converse
Pins: manuscript RSZ 2007.07731v3; project f27b6eba63eeb254c1c11ffd47b403e8d40bb0d5; hash ed839d34f480cba13d12facccfbe4f7f (pl-fp-v1:419d35b241cf46af9d65dd7dc311da5bbb4b15685040e2f3722c947f366bc347); source source=RSZ:sec5.2:reduction@3e3230949f8d6f5f887a8e15778b8665456e4d04d8f37520e45fcd9cc09ca8db
Reviewer: llm:claude-auditor-y (model, claude-auditor-y, self-declared); 2026-11-13T00:46:00Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T00:39:14Z):
# Reading of the Section 5.2 reduction (tex line ~4006), converse direction

My interpretation, from the paper alone.

## Setting
- System (5.6) (label eq:fbsde_cs) with kernel (5.7): kappa(x,v,x',v') = (v'-v)/(1+|x-x'|^2)^beta.
  Here beta = 0 (high-dimensional linear examples), so kappa(x,v,x',v') = v' - v; its partial
  derivatives: d_x kappa = d_{x'} kappa = 0, d_v kappa = -I_n, d_{v'} kappa = I_n.
- n in N, T > 0, gamma > 0, sigma in R^{n x n}, x0, v0 square-integrable R^n-valued (initial
  data; in the experiments uniform on [0,1]^{2n}), W n-dimensional BM. Unknowns X, V, Y^1, Y^2
  (R^n-valued) and Z^1, Z^2 (the text says "n-dimensional"; with n-dimensional W they must be
  n x n matrices; I read them as R^{n x n}).
- With beta = 0 the coefficient terms become: drift of V: E[V_t] - V_t - Y^2_t/(2 gamma);
  Y^1 driver: 0; Y^2 driver: Y^1_t - Y^2_t + E[Y^2_t] + 2(V_t - E V_t).

## The passage's claim
Since (Y^1, Z^1) = 0 and X is the time integral of V, (5.6) "reduces" to an n-dimensional linear
MV-FBSDE in (V, Y^2, Z^2):
  dV = (E[V_t] - V_t - Y^2_t/(2 gamma)) dt + sigma dW, V_0 = v0;
  dY^2 = -(-Y^2_t + E[Y^2_t] + 2(V_t - E[V_t])) dt + Z^2 dW, Y^2_T = 2(V_T - E[V_T]).
The paper solves this reduced system and uses the result as a solution of (5.6).

## The converse (what the paper relies on)
If (V, Y^2, Z^2) solves the reduced system (adapted, square integrable, the equations holding
a.s. for all t), then setting X_t = x0 + int_0^t V_s ds, Y^1 = 0, Z^1 = 0, the 6-tuple
(X, V, Y^1, Y^2, Z^1, Z^2) solves (5.6) with beta = 0. This is elementary (my check): the V and
Y^2 coefficients of (5.6) at beta = 0 do not involve X, the Y^1 equation reads dY^1 = Z^1 dW
with Y^1_T = 0 (satisfied by zeros), and the Y^1 term in the Y^2 driver vanishes.
- Quantifiers: for every n, gamma > 0, sigma, initial data and every solution of the reduced
  system. No dependence on the closed form (5.8) for alpha.
- A formal statement should: use the general (5.6) with the kernel at beta = 0 (or its
  derivatives exactly as printed: E[d_x kappa(x,v,X,V)] Y^2 and E[d_{x'} kappa(X,V,x,v) Y^2],
  etc.), not an already simplified system; otherwise the content of the converse is hidden in
  the formalisation of the coefficients. Representation of the SDEs (integral form) is fine.
- Note (not part of the claim): the text says "along with Y^2_T = 0" for the forward direction,
  where Y^1_T = 0 is meant (typo). The forward direction (every solution has Y^1 = Z^1 = 0)
  needs uniqueness for the Y^1 BSDE; it is not this unit.
- Ambiguity: whether the "solution" notion includes uniqueness or the filtration; for the
  converse only existence-type verification matters.

Comparison (verdict recorded 2026-11-13T00:45:33Z):
# Comparison: spec cs_reduction_converse against the reduction passage of Section 5.2

Full system (csGenerator, beta = 0): state (x, v) in R^{n+n}, backward (y1, y2) in R^{n+n},
z in R^{(n+n) x n}, W n-dimensional. b = (v, E'[kappa(x, v, X', V')] - y2/(2 gamma)); sigma =
(0; sigma); f = (E'[grad_x <kappa(x, v, X', V'), y2>] + E'[grad_x <kappa(X', V', x, v), Y2'>],
y1 + E'[grad_v <kappa(x, v, X', V'), y2>] + E'[grad_v <kappa(X', V', x, v), Y2'>] + 2(v - E V)),
g = (0, 2(v - E V_T)); with dY = -f dt + Z dW. Against (5.6) term by term: matches, including
which slot is differentiated and which Y2 (own or the copy's) multiplies it. csKernel is (5.7)
(rpow of exponent -beta; at beta = 0 it is v' - v). Init (x0, v0).
Choice: "d kappa Y2" is read as the gradient of <kappa, y2>, i.e. the transposed Jacobian
times y2. At beta = 0 the x-derivatives vanish and the v-derivatives are -I and I (symmetric),
so the choice does not affect this clause.

Reduced system (csReduced): b = E V - V - Y/(2 gamma), sigma, f = -Y + E Y + 2(V - E V),
g = 2(V - E V), init v0. My own substitution of beta = 0 into (5.6) gives exactly this
(y1 = 0). Matches my reading.

Hypotheses: n > 0, T > 0, gamma > 0, sigma any n x n matrix, x0, v0 in L^2 and measurable for
F_0 of the setting's filtration (I read MemL2At's source: StronglyMeasurable for the given
sigma-algebra, here S.filtration 0, and MemLp 2). The paper says "square integrable random
variables"; F_0-measurability of initial data is the paper's standing convention
(xi_0 in L^2(F_0)). (V, Y2, Z2) any solution of the reduced system in the same Brownian
setting (SolvesMVFBSDE, the same solution notion as for the full system).

Conclusion: there exist X, Y, Z solving the full system with second half of X equal to V, Y =
(0, Y2) and Z = (0; Z2) for all t and omega. This is the converse I wrote: Y1 = Z1 = 0 and the
velocity and adjoint parts are the reduced solution. The position X is not given explicitly as
x0 + int V, but SolvesMVFBSDE forces its first half to be x0 + int_0^t V ds a.s. for each t; an
existential is what "X can be obtained by integrating V" needs.

Nothing added or weakened that I can find. Representation choices: R^{n+n} packing; Z^1, Z^2
as n x n blocks (the paper's "n-dimensional" is loose); gradient reading of the kernel
products; integral form of the SDEs. The forward direction (every solution has Y1 = Z1 = 0) is
not this clause.

Verdict: faithful with representation choices; coverage partial (the converse clause of the
reduction), basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices in spec cs_reduction_converse and why each is harmless:
1. (X, V) and (Y1, Y2) packed in R^{n+n}, Z in R^{(n+n) x n} with blocks Z1, Z2: a relabelling.
2. "d_x kappa(...) Y2" read as grad_x <kappa, y2> (transposed Jacobian times y2): at beta = 0 the
   x-Jacobians are zero and the v-Jacobians are -I, I, so both readings agree.
3. X given by an existential with its velocity half equal to V: the full equation forces the
   position half to be x0 + int V.
4. Initial data required F_0-measurable: the paper's standing convention for initial values.

Coverage (recorded with the verdict): part of the claim, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T00:45:38Z): No author review is recorded. I agree with READINGS rows 71 and 72, including the gradient
(transpose) reading of the kernel products, F_0-measurability of the initial data, and the
typo Y^2_T = 0 for Y^1_T = 0 (I noted the same typo in my reading). One correction to my own
reading: I numbered the system (5.6) and the kernel (5.7). In source order they are (5.8) and
(5.9). None.
