Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the left side of (5.5), "the squared approximation error on the grid" — my interpretation
For a given numerical solution (Xhat^P, Yhat^P, Zhat^P), i.e. given decoupling fields yhat^P_i,
zhat^P_i (weights treated as fixed; the paper calls them deterministic):
  E_true = max_{0<=i<=N} ( E|X_{t_i} - Xhat^P_i|^2 + E|Y_{t_i} - Yhat^P_i|^2 )
           + sum_{i=0}^{N-1} E|Z_{t_i} - Zhat^P_i|^2 tau_N,
X, Y, Z the exact solution of (5.1) at grid times (X_i := X_{t_i} etc.; Z_{t_i} = sigma eta_{t_i}
using the continuous version), Xhat^P driven by the SAME Brownian motion W (Delta W_i) as X. The
max is over i = 0..N INCLUDING i = N (where Yhat_N = c_g Xhat_N, Y_T = c_g X_T); the max is of the sum
of the two expectations (one max, not two separate maxima); the Z sum is over i = 0..N-1 with weight
tau_N. The expectation is over W only, for fixed weights: if the weights depend on the regression
samples, this is the conditional expectation given them (my interpretation; an expectation jointly
over the samples would be a different number: its mean). Squared, not rooted.
