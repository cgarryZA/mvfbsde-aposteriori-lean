Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the right side of (5.5) without O(N^-2) — my interpretation
  E_ref = max_{0<=i<=N} ( E|X^MS_i - Xhat^P_i|^2 + E|eta_{t_i} X^MS_i + xi_{t_i} - Yhat^P_i|^2 )
          + sum_{i=0}^{N-1} E|sigma eta_{t_i} - Zhat^P_i|^2 tau_N.
("sigma eta_i" read as sigma eta_{t_i}.) X^MS: explicit Euler scheme of (5.1a) with drift
-(1/c_a)(eta_t x + xi_t): X^MS_0 = x0, X^MS_{i+1} = X^MS_i - (1/c_a)(eta_{t_i} X^MS_i + xi_{t_i}) tau_N
+ sigma Delta W_i, with the SAME increments Delta W_i as Xhat^P (they are "simultaneously" generated;
the coupling is needed for E|X^MS - Xhat|^2 to be the intended quantity). Max over i = 0..N inclusive
(at i = N: Yhat_N = c_g Xhat_N and eta_T = c_g, xi_T = 0, so the Y term equals c_g^2 E|X^MS_N - Xhat_N|^2).
eta, xi are the exact functions of (5.2) (xi involves E[Y_s], i.e. the mean formula with etabar).
Same expectation convention as lqTrueErr (over W for fixed weights).
