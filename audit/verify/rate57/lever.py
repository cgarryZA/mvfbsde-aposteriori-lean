"""The free weights of cells without samples make the two sides of (5.5) equal.

For an output of the hybrid algorithm, the weight of a cell that holds no sample point of the
final forward pass is not fixed by the least-squares problems (any value gives a minimiser).
At i = 1 the two outer cells hold no sample point with probability close to one.  Changing
their weights (M0, M1) changes the i = 1 terms A_1, B_1 of the two sides of (5.5); A_1 - B_1 is
affine in (M0, M1), with slope -2 eta_1 E[e_1 1_c(X^hat_1)], and A_1, B_1 grow like M^2.  So
there are (M0, M1), as large as one likes, with A_1 = B_1 and both maxima of (5.5) at i = 1;
then the two sides of (5.5) are equal.

Usage: python3 lever.py j P      (level j of (5.7); the ideal output of exact.py)
"""
import sys
import numpy as np
from exact import LQ, run, rule57

j = int(sys.argv[1]); P = int(sys.argv[2])
mod = LQ(); N, K = rule57(j)
D0, A0, B0, Dl0, W = run(mod, N, K, P)
print('level j=%d N=%d K=%d: unmodified output D = %.4e, N^2 D = %.4f, argmax %d/%d'
      % (j, N, K, D0, N * N * D0, A0.argmax(), B0.argmax()))


def evalM(M0, M1):
    W2 = W.copy(); W2[1, 0] = M0; W2[1, K - 1] = M1
    return run(mod, N, K, P, weights=W2)


d00 = evalM(0., 0.)[3][1]; d10 = evalM(1., 0.)[3][1] - d00; d01 = evalM(0., 1.)[3][1] - d00
print('Delta_1 = %.6e + %.6e M0 + %.6e M1' % (d00, d10, d01))
# particular solution along the slope direction, plus a multiple of the null direction
g = np.array([d10, d01]); part = -d00 * g / (g @ g); null = np.array([d01, -d10]) / np.hypot(d10, d01)
for t in [0., 1e2, 1e3, 1e4, 1e5]:
    M = part + t * null
    D, A, B, Dl, _ = evalM(*M)
    print('M = (% .3e, % .3e): A_1 = %.4e  argmax A = %d, argmax B = %d, Delta_1 = % .2e, '
          'D = % .3e  (relative to A_1: % .1e)' % (M[0], M[1], A[1], A.argmax(), B.argmax(),
                                                    Dl[1], D, D / A[1]))
