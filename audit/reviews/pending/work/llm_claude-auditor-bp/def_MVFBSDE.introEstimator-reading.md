# Reading: the Introduction's a posteriori estimator, display (1.2) (my interpretation)

Object. A real number E_pi(Xh, Yh, Zh) attached to a given approximation (Xh_{t_i}, Yh_{t_i},
Zh_{t_i}) on a grid pi = {0 = t_0 < ... < t_N = T}. Only the grid values are used. Data: the
initial condition xi_0, the terminal function g, the coefficients b, sigma, f (possibly random,
(H.1)), the noise W (only its grid increments), the grid.

Parameters: N >= 1, the grid times (the Introduction's grid is general, not necessarily uniform:
Delta_j = t_{j+1} - t_j; in Sections 3-4 the grid is the uniform pi_N with Delta_j = tau_N = T/N),
the processes at grid times with values in R^n, R^m, R^{m x d}.

The four terms, in this order, summed:
1. E[ |Xh_0 - xi_0|^2 ].
2. E[ |Yh_T - g(Xh_T, Law(Xh_T))|^2 ], with Yh_T = Yh_{t_N}, Xh_T = Xh_{t_N}; the measure argument
   is the law of Xh_T alone (a law on R^n).
3. max over i = 0..N-1 of E[ | Xh_{t_{i+1}} - Xh_0 - sum_{j=0}^{i} ( b(t_j, Th_j, Law(Th_j)) Delta_j
   + sigma(t_j, Th_j, Law(Th_j)) Delta W_j ) |^2 ], where Th_j = (Xh_{t_j}, Yh_{t_j}, Zh_{t_j}) and
   Law(Th_j) is the JOINT law of the triple at t_j (a law on R^{n+m+md}); Delta W_j =
   W_{t_{j+1}} - W_{t_j}; sigma(...) Delta W_j is matrix (n x d) times vector (d).
4. max over i = 0..N-1 of E[ | Yh_{t_{i+1}} - Yh_0 + sum_{j=0}^{i} ( f(t_j, Th_j, Law(Th_j)) Delta_j
   - Zh_j Delta W_j ) |^2 ] (Zh_j means Zh_{t_j}); NO martingale term.

Where expectations sit: each term has its own expectation of a squared Euclidean norm; the max
is OUTSIDE the expectation (max of expectations, not expectation of max); the sum over j is
inside the norm. Index ranges: i from 0 to N-1 inclusive (so X/Y at t_1..t_N are tested), j from
0 to i inclusive. Signs: forward residual subtracts drift and diffusion; backward residual ADDS
f Delta_j and SUBTRACTS Zh_j Delta W_j (consistent with Delta Y = -f tau + Z Delta W).
Norms: Euclidean; for Zh (matrix) the Frobenius norm is the one in the notation section, but Zh
appears here only multiplied by Delta W_j, so the norm on matrices does not enter.

Relation to Section 3's estimator (3.1): (3.1) has a fourth argument Mh and subtracts Mh_{i+1}
inside the fourth term, uses tau_N (uniform grid) in place of Delta_j, and writes Yh_N for Yh_T.
The paper says (3.1) reduces to (1.2) for (Xh, Yh, Zh) in S^0_N, i.e. Mh = 0. So (1.2) is (3.1)
with Mh = 0 on the uniform grid. Theorem 4.2 and Corollary 4.3 / Remark 4.3 use the
three-argument (1.2) on pi_N; the numerical sections (5.x displays (errorEstimate), cs_terminal)
use the same symbol for simplified or different losses (the cs_terminal displays are terminal
losses only and do not match (1.2) in general; the paper reuses the symbol).

Edge cases / what is left open.
- Integrability: the expectations are finite only if the processes and coefficients are square
  integrable; for arbitrary inputs an expectation could be +infinity (paper silent; in Theorem
  4.2 the inputs are in S^0_N and (H.1) gives finiteness). A Lean definition using a Bochner
  integral would give 0 for a non-integrable integrand: to be checked.
- The law arguments need Law(Th_j) in P_2 (square-integrable); otherwise b etc. are not defined
  on it by (H.1)'s domain.
- Randomness of coefficients: b(t_j, ...) is evaluated at omega (omitted from notation).
- xi_0 is the equation's given initial condition, not a free variable of the approximation.
- N >= 1 so the max ranges are nonempty.
