# Reading: piecewise-constant (step) process on pi_N — my interpretation

Source: Definition 2.1 (S_N): processes "defined on pi_N" which "are constant on the intervals
[t_i, t_{i+1}) for i in N_{<N}"; pi_N uniform grid t_i = i T/N, N >= 1, tau_N = T/N.

Object: a process U : Omega x [0,T] -> E (E a Euclidean space) such that for every i in {0,...,N-1} and
every t in [t_i, t_{i+1}), U_t = U_{t_i}. The value at t_N = T is unconstrained (its own grid point).
Edge cases / open points:
- Pathwise for every omega, or P-a.s.? The paper says equalities are understood P-a.s. (Notation
  paragraph), so "U_t = U_{t_i} a.s. for each t" is a defensible reading; "for all omega" is stricter
  but harmless for everything the paper uses (only grid values and L^2 quantities matter).
- Alternatively the object may be represented by its grid values (U_0, ..., U_N) only ("defined on
  pi_N"); then the step property is built in. Both representations are equivalent for every statement
  in Sections 2-3 (they use only U_i), except where a continuous-time property (martingale on [0,T],
  M^2 on [0,T]) is required — see the martingale unit.
- Measurability/adaptedness is not part of "constant on intervals" itself; it comes from M^2.
