"""Independent numerical check of the refutation of Proposition 4.1 as printed.

Re-implements, from their mathematical definitions (not from the Lean), the field c(omega, t) of
LevelSign, the deterministic drift detDrive and the thresholds, and runs the scheme (2.1) for the
hidden forward component x2 of the generator
    b2 = detDrive(t),   sigma2 = -c(omega, t) * gate(thr(level t) - x2),   gate(u) = clip(u, 0, 1),
on the grid of N = 64^K steps, K = 3J + 2, T = 1, from x2 = -1. Times are integers i (t = i / N)
so that levels, slots and phases are exact. It checks:
  (1) the left Riemann sums of detDrive: on the grid of level 3J + 2 they stop at detSum(J + 2);
  (2) the integral of detDrive over [0, 1/2] is at least every detSum(j) (it is 1/12);
  (3) adaptedness of the scheme: whenever the diffusion term of a step is not zero, the field reads
      the increment of that step and nothing later;
  (4) the mean of x2bar(1) - x2_N against the lower bound eta * 2^(K-2) * E|G|, eta = 4^-(J+2)/4.
"""
import math
from fractions import Fraction

import numpy as np

rng = np.random.default_rng(2026)


def level(i, N):
    """Level k >= 1 with 1 - 2^-k <= i/N < 1 - 2^-(k+1), or 0."""
    if 2 * i < N or i >= N:
        return 0
    k = 1
    while not (N * (2 ** k - 1) <= i * 2 ** k and i * 2 ** (k + 1) < N * (2 ** (k + 1) - 1)):
        k += 1
    return k


def det_sum(j):
    return Fraction(1, 12) - Fraction(1, 4) ** j / 3


def thr(k):
    return -1 + det_sum((k + 1) // 3 + 2)


def det_drive(i, N):
    """detDrive(i/N): slot j = level(i/N + 1/2), value 2^-j sin^2(pi 64^(3j-1) (i/N) / 2)."""
    j = level(2 * i + N, 2 * N)
    if j == 0:
        return 0.0
    num = 64 ** (3 * j - 1) * i % (2 * N)  # the phase is pi * num / (2 N), exact modulo 2 pi
    return 2.0 ** -j * math.sin(math.pi * num / (2 * N)) ** 2


def riemann_sum(K):
    N = 64 ** K
    return sum(det_drive(i, N) for i in range(N // 2)) / N


def scheme(K, M):
    """Run the recursion on M paths; return x_N, the plateau value, and the adaptedness count."""
    N = 64 ** K
    dB = rng.standard_normal((M, N)) / math.sqrt(N)
    B = np.concatenate([np.zeros((M, 1)), np.cumsum(dB, axis=1)], axis=1)
    x = np.full(M, -1.0)
    anticipating = 0
    plateau = None
    for i in range(N):
        drift = det_drive(i, N) / N
        k = level(i, N)
        kick = 0.0
        if 1 <= k <= K:
            r = 64 ** (K - k)                      # grid steps per step of level k
            prof = abs(math.sin(math.pi * (i / r) / 2))
            if prof > 1e-12:
                m = (i // r) // 2
                lo, hi = (2 * m + 1) * r, (2 * m + 2) * r   # the increment the field reads
                sign = np.where(B[:, hi] - B[:, lo] >= 0, 1.0, -1.0)
                c = 2.0 ** -k * prof * sign
                g = np.clip(float(thr(k)) - x, 0.0, 1.0)
                if np.any(g > 0) and not (lo == i and hi == i + 1):
                    anticipating += 1
                kick = -c * g * dB[:, i]
        if 2 * i == N:
            plateau = float(x[0])
        x = x + drift + kick
    return x, plateau, anticipating


if __name__ == "__main__":
    print("(1) Riemann sums of detDrive against detSum(J + 2):")
    for K in (2, 3, 4):   # K = 2 is J = 0; K = 3, 4 are not in the family but show the pattern
        print(f"    K = {K}: sum = {riemann_sum(K):.10f}; detSum(2) = {float(det_sum(2)):.10f},"
              f" detSum(3) = {float(det_sum(3)):.10f}")
    D, n = 1_000_000_007, 400_000   # sample t = i / D uniformly in [0, 1/2); phases stay exact
    idx = rng.integers(0, D // 2, size=n)
    vals = np.array([det_drive(int(i), D) for i in idx])
    integral, err = vals.mean() / 2, vals.std() / 2 / math.sqrt(n)
    print(f"(2) integral of detDrive over [0, 1/2] (Monte Carlo): {integral:.5f} +- {err:.5f};"
          f" 1/12 = {1 / 12:.5f}")
    K, J, M = 2, 0, 4000
    x, plateau, anticipating = scheme(K, M)
    eta = 0.25 ** (J + 2) / 4
    bound = eta * 2 ** (K - 2) * math.sqrt(2 / math.pi)
    gap = (-1 + 1 / 12) - x
    print(f"(3) steps with a diffusion term that reads beyond the current step: {anticipating}")
    print(f"    plateau of x2 at t = 1/2: {plateau:.10f}; -1 + detSum(J + 2) ="
          f" {float(-1 + det_sum(J + 2)):.10f}")
    print(f"(4) K = {K}: mean of x2bar(1) - x2_N = {gap.mean():.5f} (min {gap.min():.5f});"
          f" lower bound of the Lean proof = {bound:.5f}")
    print(f"    mean square = {np.mean(gap ** 2):.6f}; bound squared = {bound ** 2:.6f}")
