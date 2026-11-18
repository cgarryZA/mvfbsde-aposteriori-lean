# Reading: the 4-tuple (X, Y, Z, M) as a process on [0,T] — my interpretation

Source: Definition 2.1 and the statements using S_N: a 4-tuple of processes with values in R^n, R^m,
R^{m x d}, R^m respectively, "defined on pi_N", constant on [t_i, t_{i+1}). The literal tuple is the
continuous-time step process t |-> (X_t, Y_t, Z_t, M_t), with (X_t,...) = (X_i,...) for t in
[t_i, t_{i+1}) and the value at T given by the N-th grid value; equivalently the piecewise-constant
(cadlag) extension of the grid sequence. Edge cases: value at t = T is the grid value at i = N (not the
limit from the left); Z and M at t_N: Z_N is not used by the scheme (only Z_0..Z_{N-1}), M_N is used.
Representation: a product-valued process or four processes — immaterial.
