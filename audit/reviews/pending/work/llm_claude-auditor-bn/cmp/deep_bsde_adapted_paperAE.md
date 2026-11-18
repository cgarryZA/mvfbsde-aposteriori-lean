# Corollary 4.3 vs `deep_bsde_adapted_paperAE`

Objects: `Trial` = (y_0, z_0..z_{N-1}); `trialFamily (Y N) (Z N)` = Y_N x prod_i Z_{N,i};
`deepState` is the scheme (4.4) exactly (Xh_0 = xi_0, Yh_0 = y_0(xi_0), Zh_i = z_i(Xh_i), explicit
Euler steps with the exact laws of Thetah_i, driven by the grid increments of W);
`terminalLoss` is E|Yh_N - g(Xh_N, law Xh_N)|^2.
Hypotheses beyond the common block: every trial in every family is measurable (`Admissible`,
the printed "parametric family of measurable functions") and of linear growth
(|phi(x)| <= K(1 + |x|), K per function), i.e. "the functions in C are of linear growth".
Conclusion: exists C > 0, N_0, for all N >= N_0 and all c in the family at N:
errCont(X,Y,Z; deepX, deepY, deepZ) <= C(rho^2 + R_pi + terminalLoss). Printed inequality,
printed error quantity err (4.1).
Quantifiers: C after the trial families, as in the printed order (the families are fixed in
the hypotheses before "there exists C"); my reading's stronger inference (C uniform over trial
classes) is not claimed here, and is the subject of the constant-dependence unit.
Difference: the Lean lets the family Y depend on N (Y : N -> Set); the paper's Y is one family.
Taking Y constant in N gives the printed claim, so this is a generalisation (broader).
No InSN0 hypothesis on the scheme's output is needed: the statement holds for every trial.
