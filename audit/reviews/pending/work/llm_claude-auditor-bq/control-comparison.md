# Comparison: rmk22_LQ_control_corrected vs Remark 2.2 (and Section 5.2's claim)

Lean: for all n > 0, T > 0, gamma > 0, sigma in R^{n x n}, every n-dimensional Brownian setting,
x0, v0 in L^2(F_0), and all G, alpha, beta_1, beta_2, L: the generator of (5.8) with beta = 0
does NOT satisfy AssumptionH1.

Generator check (beta = 0): kappa = v' - v; b = (v, E[V] - v - y^2/(2gamma)); sigma = (0, sigma);
f = (0, y^1 - y^2 + E[Y^2] + 2(v - E V)); g = (0, 2(v - E V)); matches (5.8) (the gradient form
of the f-terms equals the paper's matrix-times-vector form; at beta = 0 all are 0 or +-I).

Truth and strength: my computation (reading) shows H.1 fails for every G: sigma constant forces
beta_1 = 0, and dV = dY = 0 with dX != 0 gives 0 <= -beta_2 E|G dX|^2, so beta_2 = 0,
contradicting beta_1 + beta_2 > 0. So the printed Section 5.2 sentence "with beta = 0 ... satisfies
(H.1) and (H.2)" is false, and the Lean refutes it in its weakest reading (no choice of G or
constants, for the paper's parameters T = 1, sigma = 0.1 I, uniform x0, v0, and any gamma > 0,
which are instances of the Lean's universal quantifiers). The universal form is stronger than a
single counterexample and true.

Against Remark 2.2: the remark is hedged ("can be naturally satisfied", "see e.g."). That one
LQ control problem's Pontryagin system fails (H.1) is consistent with it and does not refute it;
it shows only that the universal reading is false. So the unit is not a statement of the remark:
it is a valid refutation of the Section 5.2 sentence. If the clause is recorded as a refutation
of Remark 2.2 itself, that refutation is not valid against the remark's printed (hedged) claim.

Caveat: the statement quantifies over Brownian settings; as a refutation it has force only if a
BrownianSetting P n exists for some Omega : Type (library definition, not checked here). A
refutation over arbitrary filtered spaces would not need it.

Verdict: mismatched, coverage related.
