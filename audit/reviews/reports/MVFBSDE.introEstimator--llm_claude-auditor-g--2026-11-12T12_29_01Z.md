### RSZ:sec3:estimator-reduces-to-intro: MVFBSDE.introEstimator
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash 18c23bb9bbdd229071b0d7ecea86fadc (pl-fp-v1:7ab498cb5f683c2f5220c550fa22864c673db0a4ae87b4ceda1b65004b79565a); source —
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:22Z):
# Reading of the introduction's estimator (1.2), as used in Section 3

This is my interpretation.

Object: for a grid pi = {0 = t_0 < ... < t_N = T} (in the Section 3 use: the uniform grid
pi_N, so Delta_j = t_{j+1} - t_j = tau_N), the data xi_0, W and the generator (b, sigma, f, g),
and a triple (Xh, Yh, Zh) of processes on the grid, the number

  E_pi(Xh, Yh, Zh) = E|Xh_0 - xi_0|^2 + E|Yh_T - g(Xh_T, law(Xh_T))|^2
    + max_{0<=i<=N-1} E| Xh_{t_{i+1}} - Xh_0
          - sum_{j=0}^{i} ( b(t_j, Th_j, law Th_j) Delta_j + sigma(t_j, Th_j, law Th_j) dW_j ) |^2
    + max_{0<=i<=N-1} E| Yh_{t_{i+1}} - Yh_0
          + sum_{j=0}^{i} ( f(t_j, Th_j, law Th_j) Delta_j - Zh_j dW_j ) |^2,

with Th_j = (Xh_{t_j}, Yh_{t_j}, Zh_{t_j}), dW_j = W_{t_{j+1}} - W_{t_j}, and Yh_T = Yh_{t_N}.
Signs: forward residual subtracts the b and sigma terms; backward residual adds f*Delta and
subtracts Zh dW. No martingale term (compare (3.1), which subtracts Mh_{i+1}).
Edge cases: maxima over i = 0..N-1; if N >= 1 they are over nonempty sets. The laws are the laws
of the triple at t_j (joint law in R^{n+m+md}) and of Xh at T. The introduction's grid is
general; Section 3's reduction claim uses it on pi_N. The coefficients in the introduction are
written for the continuous-time FBSDE (1.1) with the same signature as in (2.1).

Comparison (verdict recorded 2026-11-12T12:28:13Z):
Lean: introEstimator P t xi0 gen W X Y Z for a general grid t : Fin (N+1) -> R, with Delta_j =
t_{j+1} - t_j, Theta_j = (X_j, Y_j, Z_j), laws as Measure.map, sum over j in Iic i, maxima as iSup
over Fin N; terms: meanSq(X_0 - xi0) + meanSq(Y_N - g(X_N, law X_N)) + sup_i meanSq(X_{i+1} - X_0 -
sum (Delta_j b + sigma dW_j)) + sup_i meanSq(Y_{i+1} - Y_0 + sum (Delta_j f - Z_j dW_j)). Signs,
index ranges, laws (joint law of the triple at t_j, law of X at T = t_N) and the absence of a
martingale term match (1.2) as I read it. Y_T is Y at index N. Verdict: faithful with
representation choices.

Witness: —
Verdict: faithful with representation choices — 1. Values in ENNReal (lintegral): finite on square-integrable inputs; no totalisation to 0.
2. Law as Measure.map: the law for measurable processes, which is every case the paper considers.
3. The grid is a function on Fin (N+1) and the paper's t_N = T is not imposed: the definition is used at gridTime T N, where t_N = T holds.
4. Maxima as iSup over Fin N (finite, nonempty for N >= 1).

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:21Z): none
