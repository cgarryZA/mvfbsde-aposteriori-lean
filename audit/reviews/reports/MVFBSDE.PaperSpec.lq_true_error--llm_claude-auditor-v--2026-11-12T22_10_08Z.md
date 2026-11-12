### RSZ:eq:TrueError: MVFBSDE.PaperSpec.lq_true_error
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba1300261491cfc36c0 (pl-fp-v1:f7f0cc68c259d1300eda3c04a1e05c49d1e8884410025bd10582d3b064370ed4); source source=RSZ:eq:TrueError@24387a1a0148f1c3d9678f36ef8fd3cf82347812b34066b6841e21a250a56aca
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:08Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:56Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_true_error (line 3478, eq. (5.5)) -- my interpretation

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


Claim (5.5): for a numerical solution (Xhat^P, Yhat^P, Zhat^P) on the uniform grid pi_N
(tau_N = T/N), the squared error
  LHS(N) = max_{0<=i<=N} (E|X_{t_i} - Xhat_i|^2 + E|Y_{t_i} - Yhat_i|^2) + sum_{i<N} E|Z_{t_i} - Zhat_i|^2 tau_N
equals
  RHS(N) = max_{0<=i<=N} (E|X^MS_i - Xhat_i|^2 + E|eta_{t_i} X^MS_i + xi_{t_i} - Yhat_i|^2)
           + sum_{i<N} E|sigma eta_{t_i} - Zhat_i|^2 tau_N  + O(N^{-2}),
X^MS the Euler (= Milstein) scheme of (5.1a) with drift -(eta X + xi)/c_a (lq_euler_milstein).
("sigma eta_i" read as sigma eta_{t_i}; "Z_i" as Z_{t_i}, using the deterministic version Z = sigma eta.)
Ambiguities, mine:
- What the O(N^{-2}) means: |LHS(N) - RHS'(N)| <= C N^{-2} with C independent of N; does C depend
  on the numerical solution, and for which family of numerical solutions (one per N)?
- Is it true? Z term: exact (Z_{t_i} = sigma eta_{t_i}). X and Y terms: with a_i = X_{t_i} - X^MS_i
  (Euler strong error, O(N^{-1}) in L^2 for additive noise and smooth drift) and b_i = X^MS_i - Xhat_i,
  E|a+b|^2 - E|b|^2 = E|a|^2 + 2E[ab]. E|a|^2 = O(N^{-2}), but the cross term is only bounded by
  2||a|| ||b|| = O(N^{-1}) ||b||. So the remainder is O(N^{-2}) uniformly only for numerical
  solutions whose error ||b|| is itself O(N^{-1}); for a general given numerical solution (with
  error of order 1, e.g. few Picard iterations or small K) the difference is O(N^{-1}), and I see no
  reason for it to be O(N^{-2}). Read literally (any numerical solution, constant uniform), the
  printed equality is false in general; the weakest true readings are (a) O(N^{-1}) remainder, or
  (b) O(N^{-2}) + O(N^{-1}) * (the error), or (c) a remainder O(N^{-2}) in the sense of
  sqrt(LHS) - sqrt(RHS) = O(N^{-1}) (triangle inequality: |sqrt(LHS)-sqrt(RHS)| <= C/N holds). The
  paper offers no proof. I flag this as a printed claim that is at best heuristic.
- Hypotheses needed: the true solution (X,Y,Z) of (5.1) on the same probability space and with the
  same W as the numerical solution; Xhat in L^2. The paper uses it for the hybrid-scheme output but
  the equation does not depend on how Xhat is produced.
A faithful Lean statement must fix one reading and say which; if it states O(N^{-2}) uniform for
arbitrary numerical solutions it would be false; if it proves a corrected bound, it is a
corrected statement (changed), and the printed one should be refuted or flagged.

Comparison (verdict recorded 2026-11-12T22:09:16Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_true_error (5.5)

Lean: setting's positive parameters (c_g unrestricted), any solution (X, Y, Z) of (5.1), any
K : ℕ → ℕ with K N ≥ 3, x_min, x_max, any weight sequences a, b (for each N, weights in ℝ^{K N}
for i < N); ∃ C, ∀ N ≥ 1: with the hybrid-scheme triple (X̂, Ŷ, Ẑ) of those weights (driven by
the grid values of the same W), X^MS = lqXMS (Euler for drift -(1/cα)(η_t x + ξ_t), left point,
x_0 start, same increments), m = E[Y_·]:
lhs = errGrid = max_{i≤N}(E|X_{t_i}-X̂_i|² + E|Y_{t_i}-Ŷ_i|²) + Σ_{i<N} E|Z̄_i - Ẑ_i|² τ_N,
rhs = max_{i≤N}(E|X^MS_i - X̂_i|² + E|η_{t_i}X^MS_i + ξ_{t_i} - Ŷ_i|²) + Σ_{i<N} E|s η_{t_i} - Ẑ_i|² τ_N,
and lhs ≤ rhs + C/N², rhs ≤ lhs + C/N².
What matches: the right-hand side term by term; the max over 0..N and sum over 0..N-1; τ_N = T/N;
X^MS (also the definition part of lq_euler_milstein); O(N^{-2}) as a two-sided bound with C
independent of N, C allowed to depend on the solution family (weights, K, x_min, x_max): this is
reading (a) of my locked reading, the literal one. The numerical solutions are the hybrid scheme's
form with arbitrary deterministic weights, which contains the scheme's outputs; the paper's
X̂^P notation ties (5.5) to that scheme, so this is not a material narrowing.
Choice to flag: the paper's left side writes Z_i; the Lean takes Z̄_i = τ_N⁻¹ E_i[∫ Z ds] (Section
4's ERR_π, eq. (4.x) at lines 2513-2543). The paper's own wording supports this: it calls the
left side "the squared approximation error ... on the grid", the name of ERR_π. The other reading
(Z_{t_i} = σ η_{t_i}) makes the Z term exact. The two readings differ only in the Z term, by O(1/N)
cross terms; the author should record the choice in READINGS and could add a Z_{t_i} clause.
Main finding (a printed statement that looks false, not a translation defect): as I argued in my
reading, E|a+b|² - E|b|² = E|a|² + 2E[ab] with a the Euler error (O(N^{-1}) in L²) and b the
numerical error, which for fixed weight sequences (e.g. all weights 0, so b = O(1)) is O(1)
— the mean of the Euler error alone gives a cross term of order N^{-1}. So I expect
lhs - rhs = Θ(N^{-1}) in general, and the Lean statement (the printed claim, literal reading) to be
false; it is unproved. The Z̄ reading adds another O(N^{-1}) source. I would not try to prove it:
the author should test it numerically (e.g. zero weights) and, if confirmed, refute the printed
form and state a corrected clause (O(N^{-1}) remainder, or O(N^{-2}) + O(N^{-1})·(error), or
|√lhs - √rhs| ≤ C/N).
Verdict: faithful with representation choices (Z̄_i reading, supported by the text; hybrid-form
solutions with arbitrary weights; O(·) as ∃ C ∀ N ≥ 1), coverage full, basis direct — with the
separate warning that the claim it states is probably false.

Numerical evidence (my own script, exact Gaussian second moments with fine-grid quadrature, the
experiment's parameters, all weights 0 so ŷ = ẑ = 0, X̂_i = x_0 + σW_{t_i}): (i) the max terms of
lhs and rhs coincide (both attained at i = 0, where X_0 = X^MS_0 = X̂_0 and the Y-term is Y_0²),
and the Z̄-term difference Σ τ_N(|Z̄_i|² - |σ η_{t_i}|²) ≈ -0.81/N for N = 4..64; so lhs - rhs ≈
-0.81/N, not O(N^{-2}): the Lean statement, with the Z̄ reading, is false for this weight sequence.
(ii) Under the Z_{t_i} reading the per-index X+Y difference at i = N is ≈ -0.215/N (N = 4..64), so
for weights whose max sits at i = N the printed O(N^{-2}) also fails. This is numerical evidence,
not a proof; it supports refuting the printed claim and stating a corrected O(N^{-1}) clause.

Witness: —
Verdict: faithful with representation choices — Representation and reading choices:
(1) Z_i on the left of (5.5) read as Z̄_i = τ_N⁻¹ E_i[∫_{t_i}^{t_{i+1}} Z ds], i.e. the left side is
Section 4's ERR_π. Supported by the paper calling it "the squared approximation error ... on the
grid", the name of ERR_π. The other reading Z_{t_i} = σ η_{t_i} changes only the Z term. Not fully
harmless: it changes the remainder at order N^{-1}; but under either reading the printed O(N^{-2})
appears false (see comparison), so it does not decide the outcome.
(2) The numerical solutions: the hybrid scheme's form (indicator basis, K ≥ 3) with arbitrary
deterministic weights for each N; contains every output of the scheme, which (5.5)'s X̂^P denotes.
(3) O(N^{-2}) as ∃ C (after the weights), ∀ N ≥ 1, two-sided bound in [0,∞]; the literal reading.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:28Z): No disagreement on the reading (Z_i as Z̄_i, arbitrary-weight families, ∃ C after the family) or
on the assessment that the printed O(N^{-2}) is false. Additions: (1) my own numerical check (exact
Gaussian second moments, experiment parameters, all weights 0) gives lhs - rhs ≈ -0.81/N for
N = 4..64, coming entirely from the Z̄ term (the max terms coincide, both attained at i = 0); under
the Z_{t_i} reading the X+Y difference at i = N is ≈ -0.215/N. So a refutation in Lean may be
easier than the account suggests: with zero weights the X/Y maxima are equal and only the
deterministic Z̄ term, Σ τ_N (|Z̄_i|² - σ²η_{t_i}²), needs to be shown of exact order N^{-1}, which
still needs Z = ση (lq_Z). (2) I would add a clause for the Z_{t_i} reading, so that a refutation
does not rest on the Z̄ choice alone.
