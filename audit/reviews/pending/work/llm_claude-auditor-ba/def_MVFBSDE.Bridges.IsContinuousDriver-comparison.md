# Comparison: Bridges.IsContinuousDriver
Lean (parameters P, F, T, N, W : R -> Omega -> R^d): (1) W_t in L^2(F_t) for every t in [0,T];
(2) (omega, t) |-> W_t(omega) jointly measurable; (3) IsMartingaleOn (continuous-time martingale on
[0,T]); (4) for every i < N, E[Delta W_i Delta W_i^* | F_{t_i}] = tau_N I_d a.s., with Delta W_i the grid
increment of gridValues.
Against my reading (i)-(iii): (1) = (i), (3) = (ii) in reading R1, (4) = (iii) for one given N (W may
depend on N: N is a parameter, so a statement can quantify W per N, matching "for each N"). Continuity
of paths is not required, so piecewise-constant martingales are admitted, as Section 2 allows; the name
"Continuous" means continuous time, as I guessed.
Difference: (2) joint measurability in (omega, t) is not printed. The paper says W in M^2(0,T;R^d), a
space of "F-adapted square integrable process[es]"; the conventional meaning of a process in M^2
includes (at least) joint measurability. Under the paper's standing conditions (F complete and
right-continuous) every martingale has a cadlag, hence jointly measurable, modification, and all uses
of W are through grid increments and martingale/orthogonality conditions, which do not see a
modification. Verdict: faithful with representation choices; coverage full.
