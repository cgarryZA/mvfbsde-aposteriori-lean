1. S^0_N is represented by the grid values (Xh_i, Yh_i)_{i<=N}, (Zh_i)_{i<N}, adapted to
   F_{t_i} and square integrable, with M = 0: the paper's piecewise-constant processes are
   determined by these values and err, E_pi read nothing else. Harmless.
2. All quantities take values in [0, inf] (lintegrals and suprema in ENNReal), and C(...) is
   `ENNReal.ofReal C * (...)` with C > 0: the paper's sums of nonnegative terms; when a term is
   infinite the inequality reads as in the extended reals. Harmless.
3. (H.1)(3) is stated pointwise in t; it follows from the printed (H.1)(3) and (H.2), both
   assumed (common block). The joint measurability of sigma with the W_2-Borel sigma-algebra
   is the printed measurability. Adaptedness: the owner's convention.
