# Remark 4.1, decoupling-field rate (lines 2638-2655): R_pi = O(tau_N)

**Setting.** Section 4 setting with (H.1)-(H.2) (the preceding sentence of the remark is
"under (H.1)-(H.2)"; "Alternatively" continues in that setting); (X,Y,Z) the solution.
(Adapted coefficients by convention.)

**Additional hypothesis (the remark's).** There are deterministic functions
U : [0,T] x R^n x P_2(R^n) -> R^m and V : [0,T] x R^n x P_2(R^n) -> R^{m x d} with
 (i) Y_t = U(t, X_t, law X_t) and Z_t = V(t, X_t, law X_t) for all t in [0,T] (a.s., the paper's
     convention; for Z this fixes a version);
 (ii) U, V are 1/2-Hölder in t and Lipschitz in (x, mu) (W_2 on P_2(R^n)). The plain reading:
     |U(t,x,mu) - U(s,x,mu)| <= K|t-s|^{1/2} uniformly in (x, mu), and
     |U(t,x,mu) - U(t,x',mu')| <= K(|x-x'| + W_2(mu,mu')) uniformly in t; same for V.
No further hypothesis (no bound on U, V, no independence of b, sigma from Z).

**Claim.** R_{pi_N}(X,Y,Z) = O(tau_N): there is C (may depend on the data, U, V, the solution;
not on N) with R_{pi_N}(X,Y,Z) <= C tau_N for all N (equivalently for all large N, since each
R_pi is finite). Argument sketched: X solves an MV-SDE with Lipschitz coefficients, so
E|X_t - X_s|^2 <= C|t-s|; then Y, Z inherit via U, V; and the Z part is bounded by using
Z_{t_i} in place of Zbar_i (Zbar_i is the L^2-best F_{t_i} choice). True under these
hypotheses as far as I can check (with (H.2) giving bounded sigma(t,0,delta_0)).
A Lean statement with the Hölder/Lipschitz constants uniform as above is faithful; one assuming
more (bounded U, V, differentiability, b, sigma independent of Z) is narrower.
