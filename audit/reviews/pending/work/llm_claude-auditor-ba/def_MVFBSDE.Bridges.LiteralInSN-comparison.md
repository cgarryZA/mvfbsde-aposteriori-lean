# Comparison: Bridges.LiteralInSN
Lean fields: X, Y, Z, M step processes on pi_N (IsStepProcess); each X_t, Y_t, Z_t, M_t in L^2(F_t) for
t in [0,T]; M_0 = 0 a.s.; M a martingale on [0,T] (IsMartingaleOn, continuous time); M W^* (outer
product, R^{m x d}) a martingale on [0,T]. Types: R^n, R^m, R^{m x d}, R^m.
Against my reading items 1-5: 1 (M^2: adapted, square integrable at every t) matches; 2 (constant on
cells, all four components) matches; 3 matches (a.s., per the paper's convention); 4 and 5 match the
literal reading R1 on [0,T], with the strong orthogonality as in the footnote (M W^* martingale). Joint
measurability is not required, but for step processes with measurable grid values it is automatic.
This is the printed Definition 2.1 read literally, as the name and docstring say; the grid variant R2
(which the paper's proofs and existence construction actually use) is a different predicate. I note,
for the existence claims, that with a general filtration R1 is not shown by the paper's construction
(Lemma 2.3) — not a defect of this definition. Verdict: faithful; coverage full.
