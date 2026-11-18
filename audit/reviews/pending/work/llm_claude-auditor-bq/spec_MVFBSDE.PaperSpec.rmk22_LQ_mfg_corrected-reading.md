# Reading: Remark 2.2 (arXiv v3, from line 1047), the sentence on linear-quadratic problems
# (my interpretation)

Passage: (H.1) "can be naturally satisfied" by linear MV-FBSDEs arising from the stochastic
maximum principle for linear-quadratic (LQ) stochastic control problems and mean field games,
"where the monotonicity of the generator is inherited from the concavity of the Hamiltonian"
(citing Peng-Wu 1999 and Bensoussan et al. 2015). Second sentence: G matches dimensions and
helps handle indefinite Hamiltonian systems from zero-sum games (Example 3.4 of Peng-Wu).

What it asserts:
- Not a universal claim ("can be", "naturally", "see e.g."): it does NOT say every LQ problem
  yields an FBSDE satisfying (H.1). The weakest fair reading is existential/typical: there
  are LQ control problems and LQ mean field games whose SMP Hamiltonian systems are linear
  MV-FBSDEs satisfying (H.1); the mechanism named is concavity (convexity of the cost) of the
  Hamiltonian. A stronger reading (every LQ problem with a suitably concave Hamiltonian
  gives (H.1)) is not printed with its conditions and would need strict convexity
  hypotheses the remark does not state; I would count a Lean statement of that form as
  going beyond the remark unless it makes its conditions explicit and calls them a
  correction/interpretation.
- The second sentence (zero-sum games, G) is motivational and makes no checkable claim
  about this paper; a statement omitting it loses nothing material, though a reviewer
  should note it is not covered.

The paper's own examples, which a statement "of the paper's examples" would rest on:
- Section 5.1 (line ~3268): dX = -(1/c_alpha) Y dt + sigma dW, X_0 = x_0;
  dY = -(c_x X + (hbar/c_alpha) E[Y]) dt + Z dW, Y_T = c_g X_T; x_0, T, c_alpha, sigma, c_x,
  hbar > 0 (c_g's sign NOT stated; numerics use c_g = 0.3). An LQ mean field game. Printed:
  if -c_x + hbar^2/(4 c_alpha) < 0, then (H.1) holds with G = 1, alpha = c_g, beta_1 = 0,
  beta_2 = c_x - hbar^2/(4 c_alpha); (H.2) holds since coefficients are time-independent.
  My check: monotonicity: E[db dY] + E[dsigma dZ] - E[df dX]
  = -(1/c_alpha)E|dY|^2 - c_x E|dX|^2 - (hbar/c_alpha) E[dY] E[dX]
  <= -(c_x - hbar^2/(4c_alpha)) E|dX|^2 by Young and (E dY)^2 <= E dY^2. Correct. g:
  E[c_g dX dX] = c_g E|dX|^2 >= alpha E|dX|^2 with alpha = c_g. But (H.1)(1) needs
  alpha >= 0 and alpha + beta_1 > 0, so with beta_1 = 0 it needs c_g > 0, which the text
  does not state. beta_1 = 0 is forced (sigma constant, so no dZ term on the left; and G must
  be positive). So the printed claim needs c_g > 0; with c_g <= 0 it is false for every
  choice of G and constants (G must be > 0 from dX = 0 case; then alpha > 0 needs c_g > 0).
  A corrected statement: add c_g > 0 (or c_g = 0.3). Lipschitz, integrability fine (f depends
  on the law through E[Y], 1-Lipschitz in W_2 up to the factor hbar/c_alpha).
- Section 5.2 (line ~3840): Cucker-Smale control problem; with beta = 0 the kernel is
  kappa = v' - v and the system is linear. Printed: with beta = 0 the system "satisfies
  (H.1) and (H.2)". My check: state (X,V) in R^{2n}, adjoint (Y^1,Y^2), sigma constant,
  so beta_1 = 0 is forced, hence alpha > 0 and beta_2 > 0 are needed (m = n case:
  beta_1 + beta_2 > 0, alpha + beta_1 > 0). Taking dY = 0, dV = 0, dX != 0: the left side
  of (2.2) is -E<df, G dX> with df = 0 (f does not depend on X when beta = 0: f^1 = 0,
  f^2 = Y^1 - Y^2 + E[Y^2] + 2(V - E V)), so the left side is 0 while the right side is
  -beta_2 E|G dX|^2 < 0. Likewise g = (0, 2(V - E V)) gives 0 >= alpha E|G dX|^2 > 0 false.
  So the printed claim that the beta = 0 system satisfies (H.1) is false for every G
  (my computation); a corrected statement must change something (e.g. a weaker monotonicity,
  or a different claim). The remark's general sentence does not depend on this example.

For this unit (name suggests the Section 5.1 MFG example, corrected): I expect the
coefficients of Section 5.1 exactly, the hypothesis c_x > hbar^2/(4 c_alpha) with
x_0, T, c_alpha, sigma, c_x, hbar > 0, plus the correction c_g > 0, and the conclusion that
(H.1) holds with G = 1, alpha = c_g, beta_1 = 0, beta_2 = c_x - hbar^2/(4 c_alpha) (the
constants are part of the printed claim), possibly also (H.2). It is a statement of the
paper's example, not of the remark's general sentence; as coverage of Remark 2.2 it is
related/partial at best.
