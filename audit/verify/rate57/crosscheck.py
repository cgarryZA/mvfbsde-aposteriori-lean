"""Cross-check of exact.py against the independent Monte Carlo evaluator of rate55/sim.py:
the same weights (the ideal output of exact.py) are evaluated by both; the terms B_i and the
differences A_i - B_i should agree within the Monte Carlo error.

Usage: python3 crosscheck.py j P paths batches
"""
import sys, math
import numpy as np
sys.path.insert(0, '../rate55')
from sim import Model, evaluate
from exact import LQ, run, rule57

j, P, M, nb = (int(a) for a in sys.argv[1:5])
N, K = rule57(j)
D, A, B, Dl, W = run(LQ(), N, K, P)
mod = Model(1, 1, 10 / 3, 0.7, 2, 2, 0.3, nf=N * 2048)
w = 2 / (K - 2)
bins = lambda x: np.minimum(np.where(x < 0, 0, np.where(x >= 2, K - 1,
                                                        1 + np.floor(x / w).astype(int))), K - 1)
Dmc, se, Amc, Bmc = evaluate(mod, N, W, np.zeros_like(W), bins, M, np.random.default_rng(7), nb)
print('i   B(exact)   B(MC)      (A-B)(exact)  (A-B)(MC)')
for i in range(N + 1):
    print('%2d  %.6f  %.6f  % .3e   % .3e' % (i, B[i], Bmc[i], Dl[i], Amc[i] - Bmc[i]))
print('D exact % .4e   D MC % .4e +- %.1e' % (D, Dmc, se))
