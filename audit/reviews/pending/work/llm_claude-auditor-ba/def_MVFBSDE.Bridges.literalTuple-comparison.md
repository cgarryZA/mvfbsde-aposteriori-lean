# Comparison: Bridges.literalTuple
Lean: maps four processes on [0,T] to the grid Tuple: X, Y, M at t_0..t_N (gridValues), Z at
t_0..t_{N-1}. My reading described the tuple as a step process on [0,T] (or its grid values,
"representation immaterial"). The Lean goes from the continuous-time tuple to its grid values, which is
the paper's U_i := U_{t_i} applied componentwise; Z_N is dropped.
Representation choices: grid representation of the tuple; Z only on {0..N-1}. Harmless because every
use of a 4-tuple in the paper (scheme (2.1)/(2.3), estimator (3.1), error norms of Prop 2.1 and
Thms 3.1/3.2) reads X_i, Y_i, M_i for i <= N and Z_i only for i < N; for step processes, the grid values
determine the process on [0,T) and at T. Verdict: faithful with representation choices; coverage full.
