Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the output of the hybrid scheme with the (5.7) choices (lines 3380-3460, 3530-3550)
My interpretation. Data: model constants; j, l (giving N, K, Lambda by (5.7)); P >= 1 (P = 5 in
Fig. 1, other values later: a parameter); the regression samples Delta W^lambda_i; x_min = 0,
x_max = 2.
Basis (K >= 3): gamma_1 = 1_{(-inf, x_min)}, gamma_K = 1_{[x_max, inf)}, gamma_{k+1} =
1_{[x_min + (x_max-x_min)(k-1)/(K-2), x_min + (x_max-x_min)k/(K-2))}, k = 1..K-2 (K-2 half-open
interior cells of [0,2], left-closed right-open; together a partition of R).
Initial guess: alpha^0_i = (1/K, ..., 1/K) in R^K for i = 0..N-1 (so yhat^0_i == 1/K).
Picard iteration p = 1..P, given yhat^{p-1}_i = (alpha^{p-1}_i)^T gamma:
 (5.4) Xhat^{p-1,lambda}_0 = x0, Xhat^{p-1,lambda}_{i+1} = Xhat^{p-1,lambda}_i - (1/c_a)
   yhat^{p-1}_i(Xhat^{p-1,lambda}_i) tau + sigma Delta W^lambda_i, lambda = 1..Lambda.
 Backward: yhat^p_N(x) = c_g x; for i = N-1 down to 0:
   beta^p_i in argmin_beta sum_lambda | (Delta W^lambda_i / tau) yhat^p_{i+1}(X^{p-1,lambda}_{i+1})
       - beta^T gamma(X^{p-1,lambda}_i) |^2,
   alpha^p_i in argmin_alpha sum_lambda | yhat^p_{i+1}(X^{p-1,lambda}_{i+1}) + tau ( c_x
       X^{p-1,lambda}_i + (hbar/c_a) (1/Lambda) sum_lambda' yhat^p_{i+1}(X^{p-1,lambda'}_{i+1}) )
       - alpha^T gamma(X^{p-1,lambda}_i) |^2,
   yhat^p_i = (alpha^p_i)^T gamma, zhat^p_i = (beta^p_i)^T gamma.
 Note: targets use yhat^p_{i+1} (the current iteration's, just computed) evaluated at the previous
 iteration's forward samples; regressors gamma(X^{p-1,lambda}_i); the c_x term uses X_i (not X_{i+1});
 the mean-field term is the empirical mean over lambda of yhat^p_{i+1}(X_{i+1}^{p-1,lambda}); a
 PLUS sign before tau(...).
Minimiser: "in argmin" — ANY minimiser (not unique when a cell holds no sample). A faithful
formalisation either quantifies over every selection (relation "is an output") or names a specific
one and says so (a representation choice / narrower).
Output (5.3): Xhat^P_0 = x0, Xhat^P_{i+1} = Xhat^P_i - (1/c_a) yhat^P_i(Xhat^P_i) tau + sigma
Delta W_i (the evaluation Brownian motion, not the regression samples); Yhat^P_N = c_g Xhat^P_N;
Yhat^P_i = yhat^P_i(Xhat^P_i), Zhat^P_i = zhat^P_i(Xhat^P_i) for i < N.
Samples reused across p or fresh: open (see sampleLaw).
