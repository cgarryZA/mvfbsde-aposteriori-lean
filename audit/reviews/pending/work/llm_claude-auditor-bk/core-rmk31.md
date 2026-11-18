# Reading of Remark 3.1 (arXiv v3, line 2137) -- my interpretation

The remark says the constant C of Theorem 3.2 depends on T, alpha, beta_1, beta_2, L of
(H.1), on ||G|| (spectral norm), on ||(G^*G)^{-1}G^*|| if m >= n and on ||(GG^*)^{-1}G|| if
n >= m (both when m = n), and "in particular" not explicitly on m, n, d. The rest (that it
can be seen from the proofs, and similar remarks for Prop. 4.x, Thm 4.x, Cor 4.x) is not part
of this unit's claim, as I read it (the "similar remarks" sentence concerns other statements).

Formal content I take it to assert: a strengthening of Theorem 3.2 in which the choice of C
is uniform: there is a function C(T, alpha, beta_1, beta_2, L, ||G||, the pseudo-inverse
norm(s)) such that, for every problem (any dimensions n, m, d, any probability space and
filtration, any driver W [or family W^N] satisfying the grid condition, any xi_0, any
generator satisfying (H.1) with these constants and this G), Theorem 3.2 holds with that C
(for all sufficiently large N, every approximation in S_N, every solution).
- "depends on" with the list read as exhaustive ("In particular ... does not depend
  explicitly on the dimensions" shows the list is meant as the complete list).
- The remark speaks of C only, not of the threshold N_0: weakest reading lets N_0 depend on
  the whole problem (data, driver), chosen after C. A version that makes N_0 also uniform
  would be stronger than printed.
- C may depend on m vs n regime only through which norms enter; if m = n both norms enter.
  Weakest reading: C may be a function of all listed quantities (both norms where defined).
  It may NOT depend on xi_0, on the integrability size of b(.,.,0,delta_0) etc., or on W.
  Note: if the remark is read literally, C does not depend on the L^2-sizes in (H.1)(3) --
  these are not "constants in (H.1)" anyway.
- Ambiguity (A1) about the driver as in Theorem 3.2: one W for all grids or one per grid;
  under either, C may not depend on it. Order: C first (from the listed constants), then the
  problem including the driver, then N_0, then N, then the tuple and solution.
- Solution space S_N on the whole interval as in Def. 2.1 (as for Theorem 3.2).
- Adapted variants: the same with adaptedness of the coefficients among the hypotheses.
