"""Independent Monte Carlo check of the LevelSign / HiddenGrowth / ClipGrowth mechanism.

Re-implements the field c(omega, t) from its mathematical definition (not from the Lean), on the
grid pi_{N_K}, N_K = 64^K, T = 1, and simulates:
  (a) the Theorem 4.2 triple (hidden component x^ with a unit jump at j0, then x^ += c k(x^) dB),
  (b) the Deep BSDE output with the kick z_{j0} = sqrt(N) on the hidden row (hiddenGrowth),
  (c) the Deep BSDE output for clipGrowth (n = m = d = 1, b = 0, s = -z + c k(x), f = x, g = x),
computing the paper's quantities: the estimator E_pi (forward/backward cumulative residuals,
terminal mismatch), the error at t_{N-1} against the zero solution, and the terminal loss.
Also checks (H.2) for the field with random signs and (H.1)(1) pointwise for hiddenGrowth.
"""
import math
import numpy as np

rng = np.random.default_rng(12345)


def level_of(t):
    """Level k >= 1 with 1 - 2^-k <= t < 1 - 2^-(k+1), or 0."""
    if t < 0.5 or t >= 1.0:
        return 0
    k = 1
    while not (1 - 2.0 ** -k <= t < 1 - 2.0 ** -(k + 1)):
        k += 1
    return k


def c_on_grid(K, B):
    """c(t_j) for j = 0..N-1 on pi_{N_K}; B has shape (M, N+1), B[:, j] = B_{t_j}."""
    N = 64 ** K
    M = B.shape[0]
    c = np.zeros((M, N))
    for j in range(N):
        t = j / N
        k = level_of(t)
        if k == 0:
            continue
        Nk = 64 ** k
        if (Nk * j) % N == 0:
            prof = 0.0 if ((Nk * j) // N) % 2 == 0 else 1.0
        else:
            prof = abs(math.sin(math.pi * (Nk * j / N) / 2.0))
        if k > K:
            # profile vanishes at points of pi_{N_K}; keep honest by checking
            assert prof < 1e-9, (k, j, prof)
            continue
        if prof < 1e-12:
            continue
        m = math.floor(Nk * t / 2.0)
        r = N // Nk  # pi_{N_k} points are multiples of r on pi_{N_K}
        i1, i2 = (2 * m + 1) * r, (2 * m + 2) * r
        sgn = np.where(B[:, i2] - B[:, i1] >= 0, 1.0, -1.0)
        c[:, j] = 2.0 ** -k * prof * sgn
    return c


def clip(x):
    return np.clip(x, -1.0, 1.0)


def run(K, M):
    N = 64 ** K
    tau = 1.0 / N
    dB = rng.standard_normal((M, N)) * math.sqrt(tau)
    B = np.concatenate([np.zeros((M, 1)), np.cumsum(dB, axis=1)], axis=1)
    c = c_on_grid(K, B)
    j0 = N - 32 ** K
    out = {"K": K, "N": N, "M": M, "j0": j0}
    # anticipation: E[c(t_j) dB_j] on odd j of window K vs 0 for an adapted coefficient
    odd = [j for j in range(j0, j0 + 2 ** (5 * K - 1)) if j % 2 == 1]
    out["E[c dB]/(2^-K E|dB|) on odd window steps"] = float(
        np.mean(c[:, odd] * dB[:, odd]) / (2.0 ** -K * math.sqrt(2 * tau / math.pi)))
    # (a) Theorem 4.2 triple: X^ = (0, x), Y^ = 0, Z^ = 0
    x = np.zeros((M, N + 1))
    for i in range(N):
        if i == j0:
            x[:, i + 1] = 1.0
        else:
            x[:, i + 1] = x[:, i] + c[:, i] * clip(x[:, i]) * dB[:, i]
    # cumulative forward residual of the hidden row: x_{i+1} - x_0 - sum_j sigma_2(t_j) dB_j
    drive = np.cumsum(c * clip(x[:, :N]) * dB, axis=1)
    res = x[:, 1:] - x[:, :1] - drive
    out["(a) estimator (forward residual max_i E|.|^2)"] = float(np.max(np.mean(res ** 2, axis=0)))
    out["(a) E x_{N-1}^2 (lower bound of ERR)"] = float(np.mean(x[:, N - 1] ** 2))
    out["(a) predicted (1 + 2^{K-2} sqrt(2/pi))^2 bound on (E x)^2"] = (
        1 + 2 ** (K - 2) * math.sqrt(2 / math.pi)) ** 2
    out["(a) (E x_{N-1})^2"] = float(np.mean(x[:, N - 1]) ** 2)
    # (b) Deep BSDE, hiddenGrowth: y0 = 0, z_i = sqrt(N) 1{i = j0}; X^ = (u, v)
    u = np.zeros(M); v = np.zeros(M); y = np.zeros(M)
    vmax_err = 0.0
    for i in range(N):
        z = math.sqrt(N) if i == j0 else 0.0
        # b = -G^* y = (-y, 0); sigma = (-z, c k(v) + z); f = 0
        u, v, y = u - y * tau - z * dB[:, i], v + (c[:, i] * clip(v) + z) * dB[:, i], y + z * dB[:, i]
        if i == N - 2:
            vmax_err = float(np.mean(u ** 2 + v ** 2))
    out["(b) terminal loss E|Y_N - g|^2 (g = 0)"] = float(np.mean(y ** 2))
    out["(b) E|X^_{N-1}|^2 (lower bound of ERR)"] = vmax_err
    # (c) Deep BSDE, clipGrowth
    X = np.zeros(M); Y = np.zeros(M)
    for i in range(N):
        z = math.sqrt(N) if i == j0 else 0.0
        X, Y = X + (-z + c[:, i] * clip(X)) * dB[:, i], Y - X * tau + z * dB[:, i]
    out["(c) terminal loss = estimator E|Y_N - X_N|^2"] = float(np.mean((Y - X) ** 2))
    out["(c) E|Y0-Y0|^2 + sum E|Z-0|^2 tau (=1)"] = 1.0
    return out


def modulus(h):
    return 2 * max(2.0 ** -k * min(2.0, 2 * 64 ** k * h) for k in range(1, 40))


def check_H2(trials=200000):
    """|c(t) - c(s)| <= modulus(|t - s|) for random sign assignments, levels 1..3."""
    signs = {}

    def c(t):
        k = level_of(t)
        if k == 0:
            return 0.0
        Nk = 64 ** k
        m = math.floor(Nk * t / 2)
        if (k, m) not in signs:
            signs[(k, m)] = rng.choice([-1.0, 1.0])
        return 2.0 ** -k * abs(math.sin(math.pi * Nk * t / 2)) * signs[(k, m)]

    worst = 0.0
    for _ in range(trials):
        t = rng.uniform(0.45, 1 - 2.0 ** -4)
        h = 10 ** rng.uniform(-7, -0.5)
        s = min(max(t + rng.choice([-1, 1]) * h, 0.0), 1.0)
        if s >= 1 - 2.0 ** -4:
            continue
        r = abs(c(t) - c(s)) / modulus(abs(t - s))
        worst = max(worst, r)
    return worst


def check_H1(trials=100000):
    """(H.1)(1) pointwise for hiddenGrowth, G = (1 0), alpha = 0, beta1 = 1, beta2 = 0."""
    worst = -1e9
    for _ in range(trials):
        cc = rng.uniform(-0.5, 0.5)
        x1, x2 = rng.standard_normal(2) * 3, rng.standard_normal(2) * 3
        y1, y2, z1, z2 = rng.standard_normal(4) * 3
        b = lambda y: np.array([-y, 0.0])
        s = lambda x, z: np.array([-z, cc * float(np.clip(x[1], -1, 1)) + z])
        dy, dz = y1 - y2, z1 - z2
        Gs_dy, Gs_dz = np.array([dy, 0.0]), np.array([dz, 0.0])
        lhs = (b(y1) - b(y2)) @ Gs_dy + (s(x1, z1) - s(x2, z2)) @ Gs_dz + 0.0
        rhs = -1.0 * (dy ** 2 + dz ** 2)
        worst = max(worst, lhs - rhs)
    return worst


if __name__ == "__main__":
    for K, M in [(1, 200000), (2, 4000)]:
        for k, v in run(K, M).items():
            print(f"  {k}: {v}")
        print()
    print("H.2: max |c(t)-c(s)|/modulus =", check_H2())
    print("H.1(1): max (lhs - rhs) =", check_H1(), "(must be <= 0)")
