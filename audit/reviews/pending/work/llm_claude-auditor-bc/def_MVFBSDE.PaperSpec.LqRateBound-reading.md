Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the "O(N^-2)" of (5.5) — my interpretation
(5.5) claims LHS = RHS + O(N^{-2}), LHS = lqTrueErr, RHS = lqRefErr (readings of those units).
O(N^{-2}): there is a constant C, not depending on N, with |LHS - RHS| <= C N^{-2} (for all N, or
for N large). What C may depend on is not stated: certainly the model constants (x0, T, c_a, sigma,
c_x, hbar, c_g); whether on the numerical solution (K, Lambda, P, the weights, the samples) is not
said. The passage precedes (5.7) and speaks of "a given numerical solution" on pi_N; the natural
asymptotic is N -> infinity. Along (5.7), j ranges over {2..9} only: an O(.) over a finite range of j
is trivially true, so a statement restricted to j in 2..9 would be vacuous; asymptotics need j
unbounded (formalisation's extension).
Remark (mine, about the printed claim, not this definition): |a+b|^2 - |b|^2 = |a|^2 + 2ab with
a = X_{t_i} - X^MS_i = O(N^-1) in L^2, b = X^MS_i - Xhat_i; the cross term is O(N^-1 ||b||), not O(N^-2)
in general, so the printed O(N^-2) is doubtful unless C may depend on the solution and ||b|| = O(N^-1),
or it is read loosely. The Z terms are identical on both sides (Z deterministic), so only X and Y
terms differ.
A definition "LqRateBound" should express: exists C (depending on what?) such that for every N (along
the parameter family) |E_true - E_ref| <= C / N^2, with the uniformity over the numerical solution
stated explicitly.
