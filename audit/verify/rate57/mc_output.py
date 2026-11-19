"""The two sides of (5.5) for outputs of the hybrid algorithm trained with Monte Carlo samples
as in the paper (rule (5.7), Gaussian increments, P Picard iterations, initial guess 1/K,
indicator cells on [0, 2]; a cell without samples gets weight 0, the minimum-norm minimiser).
The expectations of (5.5) are evaluated deterministically by `exact.run(..., weights=...)`.

Usage: python3 mc_output.py l P seed j1 j2 ...
"""
import sys, math
import numpy as np
from exact import LQ, run, rule57


def train(mod, N, K, Lam, P, rng, chunk=1 << 16):
    T, ca, sig, cx, h, cg, x0 = mod.T, mod.ca, mod.sig, mod.cx, mod.h, mod.cg, mod.x0
    tau = T / N; w = 2 / (K - 2)

    def bins(x):
        j = np.where(x < 0, 0, np.where(x >= 2, K - 1, 1 + np.floor(x / w).astype(int)))
        return np.minimum(j, K - 1)
    alpha = np.full((N, K), 1.0 / K)
    for p in range(P):
        dW = rng.standard_normal((N, Lam)) * math.sqrt(tau)
        X = np.empty((N + 1, Lam)); X[0] = x0
        for i in range(N):
            X[i + 1] = X[i] - alpha[i][bins(X[i])] * tau / ca + sig * dW[i]
        an = np.zeros((N, K))
        ynext = cg * X[N]
        for i in range(N - 1, -1, -1):
            b = bins(X[i]); cnt = np.bincount(b, minlength=K)
            ty = ynext + tau * (cx * X[i] + h / ca * ynext.mean())
            sy = np.bincount(b, ty, minlength=K); nz = cnt > 0
            an[i, nz] = sy[nz] / cnt[nz]
            ynext = an[i][b]
        alpha = an
    return alpha


if __name__ == '__main__':
    l = int(sys.argv[1]); P = int(sys.argv[2]); seed = int(sys.argv[3])
    mod = LQ(); rng = np.random.default_rng(seed)
    for j in [int(a) for a in sys.argv[4:]]:
        N, K = rule57(j); Lam = int(round(2 * math.sqrt(2) ** (l * (j - 1))))
        W = train(mod, N, K, Lam, P, rng)
        D, A, B, Dl, _ = run(mod, N, K, P, 16, weights=W)
        print('j=%d N=%d K=%d Lambda=%d  D=% .4e  N*D=% .5f  N^2*D=% .4f  argA=%d argB=%d'
              % (j, N, K, Lam, D, N * D, N * N * D, A.argmax(), B.argmax()), flush=True)
