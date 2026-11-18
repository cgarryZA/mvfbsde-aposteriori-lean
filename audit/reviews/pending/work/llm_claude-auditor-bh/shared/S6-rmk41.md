## Remark 4.1 (arXiv v3; journal Remark 4.1), l.2593-2657 (my reading): two assertions

Setting S0 with the standing (H.1) (Section 4), (X,Y,Z) the solution in M^2 of (1.1).

(Vanishing) R_pi(X,Y,Z) -> 0 as tau_N -> 0, i.e. as N -> infinity, justified by (X,Y,Z) in M^2
and dominated convergence. Note: the claim is about the solution of (1.1); for a general M^2
process it fails (no L^2-continuity of X,Y), so the justification implicitly uses that X, Y are
continuous (Ito processes) and Z is square-integrable in E int dt. (H.2) is not needed. A
statement for any solution of (1.1) with the paper's integrability would be the printed claim.

(Rate via decoupling fields) Suppose there exist U: [0,T] x R^n x P_2(R^n) -> R^m and
V: [0,T] x R^n x P_2(R^n) -> R^{m x d} with Y_t = U(t, X_t, law X_t), Z_t = V(t, X_t, law X_t)
for all t in [0,T] (a.s.), U, V 1/2-Hölder in t and Lipschitz in (x, mu) (my reading: uniform
constants, W_2 metric on measures). Then R_pi(X,Y,Z) = O(tau_N): exists C with R_pi <= C tau_N
for all N (or all large N). Standing hypotheses: (H.1), (H.2) (the remark's other case cites
(H.1)-(H.2) and the substitution uses b, sigma Lipschitz; time regularity of b, sigma is needed
for X's increments only in L^2 of the drift/diffusion, for which (H.1)(3) + (H.2) give
sup_t E|sigma(t,0)|^2 finite). My check: the claim is true under these hypotheses. The
Reisinger (2021) Malliavin assertion is a citation of another paper and not part of this
assertion. U, V are deterministic in the printed text.
