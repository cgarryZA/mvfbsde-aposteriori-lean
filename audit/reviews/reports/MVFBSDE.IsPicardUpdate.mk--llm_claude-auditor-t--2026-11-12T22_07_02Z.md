### RSZ:sec5.1:picard-lsmc: MVFBSDE.IsPicardUpdate.mk
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash c135009138cd11100000000000000000 (pl-fp-v1:8823240b2ca303364695ee75946fe7038bd59a4dc1fdc40d6429c9c448dd1182); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:01Z):
# Reading: def:MVFBSDE.IsPicardUpdate.mk (my interpretation)

This unit: The constructor of the structure IsPicardUpdate: it packages the structure's fields. Judged with the structure: faithful if the fields are the two minimality conditions above for every i (and nothing extra).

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

Comparison (verdict recorded 2026-11-12T22:06:09Z):
# Comparison: def:MVFBSDE.IsPicardUpdate.mk

Verdict: faithful with representation choices.

Constructor of the structure IsPicardUpdate; its type (from show) takes exactly the two fields z_argmin and y_argmin and yields IsPicardUpdate. Judged with the structure:

IsPicardUpdate is a structure (source read after lock, lines 91-108 of Hybrid.lean; the constructor's type from show confirms it) with exactly two fields. z_argmin: for every i < N and every β ∈ R^K, Σ_l (dW_i^l/τ_N · y_{i+1}(X_{i+1}^l) - (βnew_i)^*γ(X_i^l))² ≤ the same with β. y_argmin: for every i < N and every a ∈ R^K, Σ_l (y_{i+1}(X_{i+1}^l) + τ_N(c_x X_i^l + (h̄/c_α)·mean) - (αnew_i)^*γ(X_i^l))² ≤ the same with a, mean = Λ⁻¹ Σ_{l'} y_{i+1}(X_{i+1}^{l'}). Here X = picardPaths from ŷ^{p-1} = weightField γ (αprev ·) and y = extendedField c_g (weightField γ (αnew ·)), i.e. y_{i+1} = (αnew_{i+1})^*γ for i+1 < N and y_N(x) = c_g x. Against my reading: objectives, signs, empirical mean (over all samples, same for every l), τ_N and c_x X at t_i, current-iteration field at i+1, previous-iteration paths: all match. 'β ∈ argmin' is stated as 'no competitor does better', which is membership of the argmin set. The paper's backward pass is sequential; the Lean relation is simultaneous over i, which is equivalent because condition i involves αnew only at i (the minimiser) and at i+1 (already fixed by the pass): any sequence produced by the backward pass satisfies the relation, and conversely. Edge: Λ = 0 gives Λ⁻¹ = 0 and empty sums, so every weight qualifies; the paper's Λ is a positive integer ((5.7) gives Λ ≥ 2), so this is outside its range.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- argmin membership written as 'objective at the chosen weights ≤ objective at every competitor': identical to membership of the argmin set.
- The backward pass as one simultaneous relation over i < N: equivalent to the sequential pass since condition i depends on αnew only at i and i+1 (with ŷ_N = c_g x via extendedField).
- Samples as given real numbers, 0-based index l ∈ Fin Λ; independence is about drawing them, not about the update.
- Λ = 0 (degenerate, outside the paper's positive Λ) makes the relation trivial; never used by the paper.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:31Z): none
