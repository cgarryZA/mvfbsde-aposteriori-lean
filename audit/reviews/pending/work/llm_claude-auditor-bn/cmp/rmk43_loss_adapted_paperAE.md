# Remark 4.3 display vs `rmk43_loss_adapted_paperAE`

Setting: that of Corollary 4.3 (same hypotheses as the previous unit: measurable trial
functions of linear growth, Y and Z families indexed by N).
Conclusion: exists C > 0, N_0, for all N >= N_0, with infima over the trial family at N
(in [0, inf]):
 (i)  inf terminalLoss = inf estimator(deepTuple c)   (the printed equality);
 (ii) inf estimator(deepTuple c) <= C(rho^2 + R_pi + inf_c {E|Yh_0 - Y_0|^2
      + sum_{i<N} E|Zh_i - Zbar_i|^2 tau_N}).
This is the printed display: the same two infima, the same right side (Y_0 the solution at 0,
Zbar_i the conditional averages, Zh_i = z_i(Xh_i)). The threshold "N large", implicit in the
remark (it uses Proposition 4.1), is explicit. C depends on the data and on the trial families,
not on N: the remark does not say more (my reading's "independent of the class" was an
inference, not printed).
Edge case: an empty family gives top = top and top <= C(... + top); printed display then reads
the same in the extended reals. Not degenerate otherwise: a family containing one measurable
linear-growth trial meets all hypotheses with the common example.
Representation choices: as for Corollary 4.3 (Y indexed by N, values in [0, inf], grid values).
