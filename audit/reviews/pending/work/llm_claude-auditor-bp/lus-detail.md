1. Sources as grid families (phi_i F_{t_i}-measurable, L^2) instead of M^2 processes on [0, T]: (2.3) uses only
   phi_{t_i} etc.; every M^2 process with square-integrable grid values gives such a family and every such
   family is the grid trace of a piecewise-constant M^2 process. Under the reading of "square integrable
   process" as E int |phi|^2 dt < infinity, an M^2 source could have a non-L^2 value at a grid time; then
   (2.3) has no solution with L^2 values, so the paper's hypothesis would be unsatisfiable - the
   pointwise-L^2 reading is the only sensible one.
2. Uniqueness as a.s. equality at grid times: elements of S_N are constant on [t_i, t_{i+1}) and t_N = T is a
   grid time, so this is a.s. equality at every t in [0, T] (indistinguishability on finitely many pieces).
3. Adaptedness as strong measurability w.r.t. F_t (equivalent to measurability for finite-dimensional
   values); M_0 = 0 a.s. instead of identically (the paper's equalities are a.s.).
4. Square integrability of S_N elements read as E|U_t|^2 < infinity for every t in [0, T] (for step
   processes this also controls the value at T, which the integrated reading would not).
