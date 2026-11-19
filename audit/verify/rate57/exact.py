"""Deterministic evaluation of the two sides of (5.5) for the Lambda -> infinity limit of the
hybrid algorithm of Section 5.1 under the rule (5.7).

The output ("ideal output") is the Picard iteration of lines 3400-3464 with every Monte Carlo
regression replaced by its population version: the weight of a cell is the conditional mean of
the regression target given that the forward state lies in the cell, under the law of the
forward pass of the previous iterate.  Cells of zero mass (only at i = 0) get weight 0.

Both sides of (5.5) are then computed without Monte Carlo:
  * the law of X^hat_i and the signed measures E[dW_j ; X^hat_i in dx] are propagated on a
    spatial grid aligned with the cells (midpoint masses, exact Gaussian cell kernels);
  * X and X^MS are Gaussian linear functionals of W, so E[e_i | grid increments] is explicit;
  * D_N = max_i(B_i + Delta_i) - max_i B_i, with B_i the i-th term of the right side and
    Delta_i = 2E[e_i a_i] + (1 + eta_i^2) E[e_i^2] + 2 eta_i E[e_i b_i] (see NOTES.md, Section 2).

Usage: python3 exact.py J P [msub] [ca]     (levels j = 2..J of (5.7), P Picard iterations)
Requires numpy and scipy.
"""
import math, sys
import numpy as np
from scipy.special import ndtr
from scipy.signal import fftconvolve
from scipy.linalg import expm

SQ2PI = math.sqrt(2 * math.pi)
phi = lambda z: np.exp(-0.5 * z * z) / SQ2PI


class LQ:
    def __init__(s, x0=1., T=1., ca=10 / 3, sig=0.7, cx=2., h=2., cg=0.3):
        s.x0, s.T, s.ca, s.sig, s.cx, s.h, s.cg = x0, T, ca, sig, cx, h, cg
        A = np.array([[0., -1 / ca], [-cx, -h / ca]])
        E = expm(A * T)
        # p(0) = x0, q(T) = cg p(T): q(0) = (cg E00 - E10) x0 / (E11 - cg E01)
        s.q0 = (cg * E[0, 0] - E[1, 0]) * x0 / (E[1, 1] - cg * E[0, 1])
        s.A = A

    def eta(s, t):
        ca, cx, cg, T = s.ca, s.cx, s.cg, s.T
        r = math.sqrt(cx / ca); c = ca * r
        e = np.exp(2 * r * (T - t))
        return -c * ((c - cg - (c + cg) * e) / (c - cg + (c + cg) * e))

    def pq(s, t):
        t = np.atleast_1d(t)
        out = np.array([expm(s.A * tt) @ np.array([s.x0, s.q0]) for tt in t])
        return out[:, 0], out[:, 1]


def run(mod, N, K, P, msub=16, verbose=False, weights=None):
    """Return D, A, B, Delta, W for the ideal output with P Picard iterations, or, when
    `weights` (an N x K array) is given, for the scheme with these weights."""
    T, ca, sig, cx, h, cg, x0 = mod.T, mod.ca, mod.sig, mod.cx, mod.h, mod.cg, mod.x0
    tau = T / N
    s = sig * math.sqrt(tau)
    # ---- time quantities ----
    M = 256
    tf = np.linspace(0, T, N * M + 1)
    etf = mod.eta(tf)
    # G(t) = int_0^t eta/ca  (Simpson on pairs is overkill; trapezoid with M = 256 per cell)
    Gf = np.concatenate([[0.], np.cumsum((etf[1:] + etf[:-1]) / 2 * (tf[1] - tf[0]))]) / ca
    Ff = np.exp(-Gf)                     # F(t) = exp(-G(t)); Phi(t, r) = F(t)/F(r)
    ti = np.arange(N + 1) * tau
    eta = mod.eta(ti); p, q = mod.pq(ti); xi = q - eta * p
    F = Ff[::M]
    R = np.ones(N + 1)
    for k in range(N):
        R[k + 1] = R[k] * (1 - eta[k] * tau / ca)
    d = np.empty(N + 1); d[0] = x0
    for k in range(N):
        d[k + 1] = d[k] - (eta[k] * d[k] + xi[k]) * tau / ca
    m = p - d
    g = np.empty(N); Ee2 = np.zeros(N + 1); Skc = np.zeros(N + 1); EX2 = np.zeros(N + 1)
    dtf = tf[1] - tf[0]
    trap = lambda y: (y.sum(axis=-1) - (y[..., 0] + y[..., -1]) / 2) * dtf
    cellF = [Ff[j * M:(j + 1) * M + 1] for j in range(N)]
    for j in range(N):
        g[j] = trap(F[j + 1] / cellF[j]) / tau
    for i in range(1, N + 1):
        acc = 0.; acc2 = 0.; acc3 = 0.
        for j in range(i):
            Pij = R[i] / R[j + 1]
            acc += trap((F[i] / cellF[j] - Pij) ** 2)
            kij = sig * (F[i] / F[j + 1] * g[j] - Pij)
            acc2 += kij * sig * Pij * tau
            acc3 += Pij ** 2
        Ee2[i] = m[i] ** 2 + sig ** 2 * acc
        Skc[i] = acc2
        EX2[i] = d[i] ** 2 + sig ** 2 * tau * acc3
    # ---- space grid aligned with cells ----
    w = 2 / (K - 2); dx = w / msub
    L = int(math.ceil(7 / w))
    G = (K - 2 + 2 * L) * msub
    x = -L * w + (np.arange(G) + 0.5) * dx
    cell = np.where(x < 0, 0, np.where(x >= 2, K - 1, 1 + np.floor(x / w + 1e-9).astype(int)))
    cell = np.minimum(cell, K - 1)
    starts = [np.searchsorted(cell, c, 'left') for c in range(K)]
    ends = [np.searchsorted(cell, c, 'right') for c in range(K)]
    lo_edge = np.array([-np.inf] + [(c - 1) * w for c in range(1, K - 1)] + [2.])
    hi_edge = np.array([0.] + [c * w for c in range(1, K - 1)] + [np.inf])

    def cell_of(z):
        if z < 0: return 0
        if z >= 2: return K - 1
        return min(1 + int(math.floor(z / w)), K - 2)

    def kernels(dc):
        n0 = int(math.floor((dc - 10 * s) / dx)); n1 = int(math.ceil((dc + 10 * s) / dx))
        n = np.arange(n0, n1 + 1)
        lo = (n * dx - dx / 2 - dc) / s; hi = (n * dx + dx / 2 - dc) / s
        return n0, ndtr(hi) - ndtr(lo), math.sqrt(tau) * (phi(lo) - phi(hi))

    def step(W, meas, zsource):
        """Push measures by the transition with field weights W; also return the
        dW-weighted push of zsource."""
        out = [np.zeros(G) for _ in meas]; outz = np.zeros(G)
        for c in range(K):
            a, b = starts[c], ends[c]
            if b <= a: continue
            n0, kp, kz = kernels(-W[c] * tau / ca)
            lo_i = a + n0
            segs = [mm[a:b] for mm in meas] + [zsource[a:b]]
            for idx, sg in enumerate(segs):
                if not np.any(sg): continue
                ker = kz if idx == len(meas) else kp
                conv = fftconvolve(sg, ker) if len(sg) > 64 else np.convolve(sg, ker)
                i0 = lo_i; i1 = lo_i + len(conv)
                c0, c1 = max(i0, 0), min(i1, G)
                if c1 <= c0: continue
                tgt = outz if idx == len(meas) else out[idx]
                tgt[c0:c1] += conv[c0 - i0:c1 - i0]
        return out, outz

    def first(W):
        dc = -W[cell_of(x0)] * tau / ca
        lo = (x - dx / 2 - x0 - dc) / s; hi = (x + dx / 2 - x0 - dc) / s
        return ndtr(hi) - ndtr(lo), math.sqrt(tau) * (phi(lo) - phi(hi))

    def forward_laws(Wf):
        rho = [None] * (N + 1)
        rho[1], _ = first(Wf[0])
        for i in range(1, N):
            (r,), _ = step(Wf[i], [rho[i]], np.zeros(G))
            rho[i + 1] = r
        return rho

    # ---- Picard iteration (population regression) ----
    Wf = np.full((N, K), 1.0 / K)
    for it in range(P if weights is None else 0):
        rho = forward_laws(Wf)
        Wn = np.zeros((N, K))
        for i in range(N - 1, -1, -1):
            if i == 0:
                pts = np.array([x0]); mass = np.array([1.]); cl = np.array([cell_of(x0)])
            else:
                pts = x; mass = rho[i]; cl = cell
            dshift = -Wf[i][cl] * tau / ca
            z = pts + dshift
            if i == N - 1:
                u = cg * z
            else:
                Wnext = Wn[i + 1]
                u = np.zeros_like(z)
                for c2 in range(K):
                    u += Wnext[c2] * (ndtr((hi_edge[c2] - z) / s) - ndtr((lo_edge[c2] - z) / s))
            Mmean = np.sum(u * mass)
            num = np.bincount(cl, u * mass, minlength=K)
            numx = np.bincount(cl, pts * mass, minlength=K)
            den = np.bincount(cl, mass, minlength=K)
            ok = den > 1e-250
            Wn[i, ok] = (num[ok] + tau * cx * numx[ok]) / den[ok] + tau * h / ca * Mmean
        Wf = Wn
    if weights is not None:
        Wf = np.array(weights, float)
    # ---- evaluation under the true Brownian motion ----
    B = np.zeros(N + 1); Dl = np.zeros(N + 1)
    yh0 = Wf[0][cell_of(x0)]
    B[0] = (eta[0] * x0 + xi[0] - yh0) ** 2
    rho, nu = first(Wf[0])
    muP = nu / R[1]; muF = g[0] * nu / F[1]
    for i in range(1, N + 1):
        yv = Wf[i][cell] if i < N else cg * x
        EX = np.sum(x * rho); EXX = np.sum(x * x * rho)
        EY = np.sum(yv * rho); EYY = np.sum(yv * yv * rho)
        Ea = d[i] - EX
        EXMSXh = d[i] * EX + sig * R[i] * np.sum(x * muP)
        EXMSY = d[i] * EY + sig * R[i] * np.sum(yv * muP)
        Ea2 = EX2[i] - 2 * EXMSXh + EXX
        Eb2 = (eta[i] ** 2 * EX2[i] + 2 * eta[i] * xi[i] * d[i] + xi[i] ** 2
               - 2 * eta[i] * EXMSY - 2 * xi[i] * EY + EYY)
        B[i] = Ea2 + Eb2
        Km = sig * F[i] * muF - sig * R[i] * muP
        Eea = m[i] * Ea + Skc[i] - np.sum(x * Km)
        EeX = m[i] * d[i] + Skc[i]
        EeY = m[i] * EY + np.sum(yv * Km)
        Eeb = eta[i] * EeX + xi[i] * m[i] - EeY
        Dl[i] = 2 * Eea + (1 + eta[i] ** 2) * Ee2[i] + 2 * eta[i] * Eeb
        if i < N:
            (rho2, muP2, muF2), nu = step(Wf[i], [rho, muP, muF], rho)
            rho = rho2; muP = muP2 + nu / R[i + 1]; muF = muF2 + g[i] * nu / F[i + 1]
    A = B + Dl
    D = A.max() - B.max()
    return D, A, B, Dl, Wf


def rule57(j):
    N = int(round(2 * math.sqrt(2) ** (j - 1)))
    K = max(int(math.ceil(math.sqrt(2) ** (j - 1) - 1e-12)), 3)
    return N, K


if __name__ == '__main__':
    J = int(sys.argv[1]); P = int(sys.argv[2])
    msub = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    ca = float(sys.argv[4]) if len(sys.argv) > 4 else 10 / 3
    mod = LQ(ca=ca)
    for j in range(2, J + 1):
        N, K = rule57(j)
        D, A, B, Dl, W = run(mod, N, K, P, msub)
        print('j=%d N=%d K=%d  D=% .4e  N*D=% .5f  N^2*D=% .4f  argmaxA=%d argmaxB=%d '
              'maxB=%.5f  Delta_N*N=% .5f' % (j, N, K, D, N * D, N * N * D, A.argmax(),
                                              B.argmax(), B.max(), Dl[-1] * N), flush=True)
