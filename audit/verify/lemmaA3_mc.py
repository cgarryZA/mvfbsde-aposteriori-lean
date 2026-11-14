"""Independent numerical check of the refutation of Lemma A.3 as printed.

Re-implements, from their mathematical definitions (not from the Lean), the generator of level K
in dimension one,
    b = beta_K(t),  sigma = -z + c_K(omega, t) clip(x),  f = x,  g = x,
with beta_K = 4 sin^2(pi 64^(K+1) t / 2) on [0, 1/2] (0 elsewhere) and c_K the field of level K of
LevelSign alone, on the grid of N = 64^K steps, T = 1, from x = -1, and the tuple
    X_i = -1 - S_i,  Y_i = A_i X_i + B_i,  Z_i = 0,  M_i = -sum_{l<i} A_{l+1} e_l (|dB_l| - m),
S_i = sum_{l<i} e_l |dB_l|, A_i = 1 + (N - i)/N, B_i = -sum_{l>=i} A_{l+1} e_l m, m = E|dB|.
It checks:
  (1) the forward and backward equations of the scheme (2.1) along every path (residuals);
  (2) that M is a martingale strongly orthogonal to the driver (sample means of dM and dM dW);
  (3) the two sides of the inequality of Lemma A.3 for eps1 = g^2/704, eps2 = g^2/32, g = E|G|.
"""
import math

import numpy as np

rng = np.random.default_rng(2027)


def run(K, M, C):
    N = 64 ** K
    tau = 1.0 / N
    j0, win_end = 64 ** K - 32 ** K, 64 ** K - 32 ** K // 2
    idx = np.arange(N)
    t = idx / N
    dB = rng.standard_normal((M, N)) * math.sqrt(tau)
    # the drift at the grid times and the field of level K at the grid times
    beta = np.where(t <= 0.5, 4 * np.sin(math.pi * (64 ** (K + 1) * idx % (2 * N)) / (2 * N)) ** 2, 0)
    in_win = (idx >= j0) & (idx < win_end)
    prof = np.where(in_win, np.abs(np.sin(math.pi * idx / 2)), 0.0)       # 1 at odd, 0 at even
    c = 2.0 ** -K * prof * np.where(dB >= 0, 1.0, -1.0)                    # reads the current step
    e = 2.0 ** -K * prof
    m = math.sqrt(2 * tau / math.pi)
    S = np.concatenate([np.zeros((M, 1)), np.cumsum(e * np.abs(dB), axis=1)], axis=1)
    X = -1 - S
    A = 1 + (N - np.arange(N + 1)) / N
    B = -np.concatenate([np.cumsum((A[1:] * e * m)[::-1])[::-1], [0.0]])
    Y = A * X + B
    Mart = np.concatenate([np.zeros((M, 1)),
                           -np.cumsum(A[1:] * e * (np.abs(dB) - m), axis=1)], axis=1)
    # (1) residuals of the scheme with the generator's coefficients (Z = 0)
    fwd = X[:, 1:] - X[:, :-1] - (tau * beta + c * np.clip(X[:, :-1], -1, 1) * dB)
    bwd = Y[:, 1:] - Y[:, :-1] - (-tau * X[:, :-1] + np.diff(Mart, axis=1))
    term = Y[:, -1] - X[:, -1]
    # (2) martingale and orthogonality in the window
    dM = np.diff(Mart, axis=1)[:, in_win & (idx % 2 == 1)]
    dW = dB[:, in_win & (idx % 2 == 1)]
    # (3) the inequality: continuous solution X_t = -1 + int_0^t beta (0 from 1/2 on), Y_t = int_t^1 X
    fine = 64
    s = (np.arange(N * fine // 2) + 0.5) / (N * fine)
    bfine = 4 * np.sin(math.pi * (64 ** (K + 1) * s) / 2) ** 2
    prim = np.concatenate([[0.0], np.cumsum(bfine) / (N * fine)])[::fine]      # at t_i, i <= N/2
    xbar = np.concatenate([-1 + prim, np.zeros(N - N // 2)])                   # t_0 .. t_N
    ybar = np.concatenate([np.cumsum((xbar[:-1] * tau)[::-1])[::-1], [0.0]])   # int_t^1 xbar
    dX, dY = xbar - X, ybar - Y
    g = math.sqrt(2 / math.pi)
    eps1, eps2 = g * g / 704, g * g / 32
    lhs = np.mean(dX[:, -1] ** 2) + 0.75 * np.sum(np.mean(dX[:, :-1] ** 2, axis=0)) * tau
    sX = np.sum(np.mean(dX[:, :-1] ** 2, axis=0)) * tau
    sY = np.sum(np.mean(dY[:, :-1] ** 2, axis=0)) * tau
    rhs = eps1 * sY + eps2 * sX + C * (8 ** 2 + 2) \
        + C * math.sqrt(tau) * (sX + sY + np.mean(Mart[:, -1] ** 2))
    print(f"K = {K}, N = {N}, {M} paths, C = {C}:")
    print(f"  (1) max residuals: forward {np.abs(fwd).max():.2e}, backward {np.abs(bwd).max():.2e},"
          f" terminal {np.abs(term).max():.2e}")
    print(f"  (2) mean of dM = {dM.mean():.2e}, mean of dM dW = {(dM * dW).mean():.2e}"
          f" (scale of |dM dW|: {np.abs(dM * dW).mean():.2e})")
    print(f"      x(1/2) of the solution of (1.1) = {xbar[N // 2]:.6f}")
    print(f"  (3) left side = {lhs:.4f}; right side with C (w^2 + R) replaced by its bound 66 C"
          f" = {rhs:.4f}; without that term = {rhs - 66 * C:.4f}")
    print(f"      lower bound of the Lean proof for the left side: {(2 ** (K - 2) * g) ** 2:.4f}")


if __name__ == "__main__":
    run(K=2, M=2000, C=1.0)
    run(K=3, M=40, C=1.0)
