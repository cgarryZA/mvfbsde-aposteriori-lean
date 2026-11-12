### RSZ:sec5.1:picard-lsmc: MVFBSDE.picardPaths
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash cedb984712567d887aa571974d511464 (pl-fp-v1:37d38cff7f3cdfb6df677f6cc0fe876ab8ed82f469987f5c3e01b846b295e81f); source source=RSZ:sec5.1:picard-lsmc@1601a8fbc6c357a3b3d043ccdd77961d3e2bc1ed62a028aee4dc3cfeeb13c0ea
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:01Z):
# Reading: def:MVFBSDE.picardPaths (my interpretation)

This unit: The forward sample paths (5.4): for a weight family alpha (the previous iteration's), samples Delta W^l_i: Xhat^l_0 = x_0, Xhat^l_{i+1} = Xhat^l_i - (1/c_alpha) (alpha_i)^* gamma(Xhat^l_i) tau_N + sigma Delta W^l_i, for i = 0..N-1, l = 1..Lambda. Same recursion as (5.3) with samples in place of Delta W.

Passage (all four Picard units share it): lines ~3400-3446, the Picard iteration with
least-squares Monte Carlo. My reading of the whole procedure:
- Inputs: N, uniform tau_N = T/N, basis gamma (K functions R -> R), sample size Lambda, number of
  iterations P, initial weights alpha^0 = (alpha^0_i)_{i=0}^{N-1} in R^{KN} (no beta^0 needed).
- Iteration p in {1..P}: given alpha^{p-1}, yhat^{p-1}_i = (alpha^{p-1}_i)^* gamma. For each i,
  (Delta W^lambda_i)_{lambda=1..Lambda} are independent copies of Delta W_i. Ambiguity: whether
  the samples are fresh for each p or the same for all p (the "let" sits inside the description
  of the p-th iteration, which suggests per-iteration samples but does not say fresh); either
  reading is admissible; a Lean definition taking samples indexed by p, or one fixed family, both
  fit if the relation is stated for given sample values.
- Forward paths (5.4): Xhat^{p-1,l}_0 = x_0, Xhat^{p-1,l}_{i+1} = Xhat^{p-1,l}_i
  - (1/c_alpha) yhat^{p-1}_i(Xhat^{p-1,l}_i) tau_N + sigma Delta W^l_i, i = 0..N-1, l = 1..Lambda.
  Uses the PREVIOUS iteration's field.
- Backward pass: yhat^p_N(x) = c_g x for all x. For i = N-1 down to 0, with
  Y^l := yhat^p_{i+1}(Xhat^{p-1,l}_{i+1}) (the CURRENT iteration's field at i+1, already updated;
  at i = N-1 it is c_g x):
    beta^p_i in argmin_{beta in R^K} sum_l | (Delta W^l_i / tau_N) Y^l - beta^* gamma(Xhat^{p-1,l}_i) |^2,
    alpha^p_i in argmin_{alpha in R^K} sum_l | Y^l + tau_N ( c_x Xhat^{p-1,l}_i
          + (hbar/c_alpha) (1/Lambda) sum_{l'} Y^{l'} ) - alpha^* gamma(Xhat^{p-1,l}_i) |^2,
    yhat^p_i := (alpha^p_i)^* gamma,  zhat^p_i := (beta^p_i)^* gamma.
  The empirical mean is over all samples (the paper reuses the letter lambda for the inner sum;
  it is a bound variable, the same mean for every outer l). Sign: + tau_N(...) since
  Y_i = Y_{i+1} + f tau - Z Delta W with f = c_x x + (hbar/c_alpha) E[Y]. The f term evaluates x
  at t_i ("backward implicit discretization for X_t") and the mean at t_{i+1}.
  "in argmin": any minimiser (least squares always has minimisers; not unique in general). A Lean
  relation "is a minimiser against every competitor in R^K" is faithful; a definition that picks
  one specific minimiser would be a choice to name.
- Repeat to p = P; the numerical solution is (5.3) with alpha^P, beta^P and the true Delta W.
Probability: independence of the samples is a statement about how they are drawn; the update
relation itself is deterministic given sample values.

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

Comparison (verdict recorded 2026-11-12T22:06:10Z):
# Comparison: def:MVFBSDE.picardPaths

Verdict: faithful with representation choices.

Lean: picardPaths cα s x0 T N Λ yhat dW : Fin (N+1) → Fin Λ → ℝ, X^l_0 = x0, X^l_{i+1} = X^l_i - (1/cα) yhat_i(X^l_i)(T/N) + s·dW_i^l. Matches (5.4) with ŷ = ŷ^{p-1} supplied by the caller (IsPicardUpdate passes weightField γ (αprev j)). Samples are given real numbers indexed by l ∈ Fin Λ (0-based for the paper's 1..Λ). Independence of the copies is a property of how samples are drawn, not of the recursion.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- Samples as given real numbers dW : Fin N → Fin Λ → ℝ, 0-based index; the paper's relation is deterministic given the samples.
- ŷ as arbitrary functions (instantiated with weightField by IsPicardUpdate).

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:32Z): none
