## Remark 3.1 (arXiv v3; journal Remark 3.3), l.2137-2151, as it applies to Section 4 (my reading)

The remark says the constant of Theorem 3.2 depends on T, alpha, beta_1, beta_2, L of (H.1), the
spectral norm of G, the spectral norm of (G^*G)^{-1}G^* if m >= n and of (GG^*)^{-1}G if n >= m,
and in particular not explicitly on the dimensions m, n, d; "similar remarks also apply" to the
constant C of Proposition 4.1, Theorem 4.2 and Corollary 4.3.
My reading, as a statement about Section 4: for each of those results there is a choice of C
that is a function only of (T, alpha, beta_1, beta_2, L, |G|_2, the relevant pseudo-inverse
norm(s)), the same function for all dimensions n, m, d, all generators, all xi_0, all omega_bar
and all solutions satisfying the hypotheses with these constants. "Depends on" I read as
"depends only on". Ambiguities: (i) "similar" may allow the Section 4 constants to depend on a
slightly different list (e.g. through (H.2) the result's right side already carries omega_bar
explicitly, so I do not read C as depending on omega_bar); the weakest reasonable reading is that
C depends only on the (H.1) constants listed and not on the dimensions; (ii) the remark is
silent on the threshold N_0 of "sufficiently large N": a statement with N_0 depending on the
data (or uniform) — the printed remark speaks only of C. A Lean statement that makes N_0 uniform
in the data claims more than printed; one that lets N_0 depend on the instance is the printed
level. (iii) Which pseudo-inverse is used when m = n: both are listed (both conditions hold).
The quantifier order I expect: exists a function C of the listed constants, such that for all
dimensions, data satisfying the hypotheses with those constants, there is N_0 with the
estimate for all N >= N_0 (and all approximations / all (y_0,z) for Theorem 4.2 / Corollary 4.3).
