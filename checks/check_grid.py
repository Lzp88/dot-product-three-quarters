"""Checks for Section 6 of the paper (infinite places, random grid).

Part 1 (numerical integration):
  the function F of Section 6.1: 0 <= F <= 1, F(v) = 0 for v >= sqrt 2,
  F(v) >= 1 - 2v, and Lemma 6.1 (the grid represents the logarithm).

Part 2 (exact identities on random data):
  the parametrization of Section 4.1 at an embedding, the identity for 2 W_ij
  and the splitting W = Y - K with Y >= 0.

Part 3 (Monte Carlo over the random dyadic grid: scale phase, offset,
rotation; Whitney cells with a_0 = 1/100; signed forest), on clustered
configurations of signed points +-z_i:
  Lemma 6.2 (b), (c)   kernel identities             (in expectation)
  Lemma 6.4            forest and grid               (per sample / expectation)
  Lemma 6.5 (i), (ii)  forest and W                  (per sample)
  Lemma 6.5 (iii)      Y_ij <= E L(z_i, -z_j) + c_1  (in expectation)
  Lemma 6.6            w S <= D + 2B + 2wn           (per sample)
  Theorem 4.2          the trace estimate and the joint estimate in the form
                       reached before Lemma 6.6 is applied (in expectation)

Monte Carlo statements are tested up to sampling noise; the tolerance is
printed.  These are consistency tests on examples, not a proof.
"""
import math
import sys

import numpy as np
from scipy.integrate import quad

rng = np.random.default_rng(20261128)
LOG2 = math.log(2.0)
A0 = 0.01
B0 = A0 / (2 + 2 * math.sqrt(2) * A0)
C0 = -0.5 * math.log(1 - A0 ** 2 / 2)
C1 = math.log(2 / B0) + 5 * LOG2
KMIN, KMAX = -26, 8
MC_TOL = 0.3
FAILURES = []


def report(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILURES.append(name)


# ----------------------------------------------------------------- Part 1
def F(v):
    f = lambda t: max(1 - abs(v * math.cos(t)), 0) * max(1 - abs(v * math.sin(t)), 0)
    kinks = [math.pi / 4]
    if v > 1:                                   # where v cos t = 1 or v sin t = 1
        kinks += [math.acos(1 / v), math.asin(1 / v)]
    return quad(f, 0, math.pi / 2, points=sorted(kinks), limit=200)[0] * 2 / math.pi


def check_F():
    print("Part 1: the function F and Lemma 6.1")
    vs = np.concatenate([np.linspace(0, 1.6, 81), [math.sqrt(2), 2.0, 5.0]])
    values = np.array([F(v) for v in vs])
    report("0 <= F <= 1 and F(v) >= 1 - 2v",
           (values >= -1e-9).all() and (values <= 1 + 1e-9).all()
           and (values >= 1 - 2 * vs - 1e-9).all())
    report("F(v) = 0 for v >= sqrt 2", all(abs(F(v)) < 1e-9 for v in (math.sqrt(2), 1.5, 3.0)))
    G = lambda v: 1 - F(v)
    cF = 0.5 * LOG2 - quad(lambda v: G(v) / v, 0, math.sqrt(2), limit=200)[0]
    worst = 0.0
    ok = True
    for _ in range(12):
        r = math.exp(rng.uniform(-2, 2))
        S = r * math.exp(rng.uniform(0, 5))
        lhs = quad(lambda s: F(r / s) / s, r / math.sqrt(2), S, limit=400)[0]
        eta = lhs - (math.log(S) - math.log(r) + cF)
        ok &= -1e-6 <= eta <= 2 * r / S + 1e-6
        worst = max(worst, eta * S / (2 * r))
    report("truncated integral: 0 <= eta <= 2r/S", ok,
           f"c_F = {cF:.6f}, max eta S/(2r) = {worst:.3f}")
    ok = True
    for _ in range(8):
        r, r2 = math.exp(rng.uniform(-2, 2)), math.exp(rng.uniform(-2, 2))
        top = 2000 * max(r, r2)
        val = quad(lambda s: (F(r / s) - F(r2 / s)) / s, min(r, r2) / math.sqrt(2), top,
                   limit=600)[0]
        ok &= abs(val - math.log(r2 / r)) < 5e-3     # the tail beyond `top` is O(1/1000)
    report("integral of F(r/s) - F(r'/s) equals log(r'/r)", ok)


# ----------------------------------------------------------------- Part 2
def exact(z):
    n = len(z)
    W = np.zeros((n, n)); Y = np.zeros((n, n)); K = np.zeros((n, n)); Qoff = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            s = abs(z[i] + z[j])
            W[i, j] = math.log(2 * math.sqrt(abs(z[i] * z[j])) / s)
            Y[i, j] = math.log(2 * max(abs(z[i]), abs(z[j])) / s)
            K[i, j] = 0.5 * abs(math.log(abs(z[i])) - math.log(abs(z[j])))
            Qoff[i, j] = math.log(s / abs(z[i] - z[j]))
    return W, Y, K, Qoff


def check_identities():
    print("Part 2: exact identities")
    ok = True
    for _ in range(200):
        n = 5
        w = rng.normal(size=n) + 1j * rng.normal(size=n)       # complex angles
        x, y = np.cos(w), np.sin(w)                              # x^2 + y^2 = 1
        zeta = x + 1j * y
        z = zeta ** 2
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                c = x[i] * x[j] + y[i] * y[j]
                dlt = x[i] * y[j] - y[i] * x[j]
                ok &= abs(c - (z[i] + z[j]) / (2 * zeta[i] * zeta[j])) < 1e-8 * (1 + abs(c))
                ok &= abs(dlt - 1j * (z[i] - z[j]) / (2 * zeta[i] * zeta[j])) < 1e-8 * (1 + abs(dlt))
                ok &= abs(-math.log(abs(c))
                          - math.log(2 * math.sqrt(abs(z[i] * z[j])) / abs(z[i] + z[j]))) < 1e-8
    report("sigma(c_ij), sigma(Delta_ij) and W_sigma in terms of the points z_i", ok)
    ok = True
    for _ in range(200):
        z = np.exp(rng.uniform(-2, 2, 6) + 1j * rng.uniform(0, 2 * math.pi, 6))
        W, Y, K, _ = exact(z)
        ok &= np.allclose(W, Y - K) and (Y >= -1e-12).all() and (K + 1e-12 >= np.maximum(-W, 0)).all()
        for i in range(6):
            for j in range(6):
                rhs = -2 * math.log(abs(z[i] + z[j])) + math.log(abs(2 * z[i])) + math.log(abs(2 * z[j]))
                ok &= abs(2 * W[i, j] - rhs) < 1e-9
    report("2 W_ij identity, W = Y - K, Y >= 0, K >= (-W)_+", ok)


# ----------------------------------------------------------------- Part 3
def max_matching(Wabs):
    n = len(Wabs)
    best = [0.0] * (1 << n)
    for mask in range(1, 1 << n):
        i = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << i)
        value = best[rest]
        m2 = rest
        while m2:
            j = (m2 & -m2).bit_length() - 1
            m2 &= m2 - 1
            value = max(value, Wabs[i][j] + best[rest & ~(1 << j)])
        best[mask] = value
    return best[(1 << n) - 1]


def configuration(n, spread):
    """Points with close opposite partners, close partners of equal sign, and loners."""
    z = []
    kind = -1
    while len(z) < n:
        base = np.exp(rng.uniform(-spread, spread) + 1j * rng.uniform(0, 2 * np.pi))
        kind = (kind + 1) % 3
        z.append(base)
        nearby = 1 + 10.0 ** rng.uniform(-5, -2.3) * np.exp(1j * rng.uniform(0, 2 * np.pi))
        if kind == 0 and len(z) < n:
            z.append(-base * nearby)
        elif kind == 1 and len(z) < n:
            z.append(base * nearby)
    return np.array(z[:n])


def simulate(n, samples, label, spread=1.0):
    z = configuration(n, spread)
    W, Y, K, Qoff = exact(z)
    lam = np.log(np.abs(z))
    pts = np.concatenate([z, -z])
    sign = np.concatenate([np.ones(n), -np.ones(n)])
    idx = np.arange(2 * n) % n
    Q0 = np.zeros((n, n)); P = np.zeros((n, n))       # Q - I and the psi-sum
    EN = ED = EB = ES = 0.0
    EL = np.zeros((n, n))
    viol = dict(forest_le_occupied=0, compare_i=0, compare_ii=0, occupancy=0)
    for _ in range(samples):
        tau = rng.uniform(0, LOG2)
        rot = np.exp(1j * rng.uniform(0, 2 * np.pi))
        top = math.exp(tau) * 2.0 ** KMAX
        off = rng.uniform(0, top) + 1j * rng.uniform(0, top)
        w = pts * rot + off                             # the origin sits at `off`
        whitney = [None] * (2 * n)
        occ = 0.0
        Dn = Nn = Bn = 0.0
        Lpair = np.zeros((2 * n, 2 * n))
        for k in range(KMIN, KMAX + 1):
            s = math.exp(tau) * 2.0 ** k
            cx = np.floor(w.real / s).astype(np.int64)
            cy = np.floor(w.imag / s).astype(np.int64)
            cells = {}
            for b in range(2 * n):
                cells.setdefault((cx[b], cy[b]), []).append(b)
            for (ax, ay), mem in cells.items():
                dx = max(ax * s - off.real, 0.0, off.real - (ax + 1) * s)
                dy = max(ay * s - off.imag, 0.0, off.imag - (ay + 1) * s)
                admissible = s <= A0 * math.hypot(dx, dy)
                if admissible:
                    for b in mem:
                        whitney[b] = (k, ax, ay)
                if len(mem) < 2:
                    continue
                chi = np.zeros(n); psi = np.zeros(n)
                for b in mem:
                    chi[idx[b]] += sign[b]
                    psi[idx[b]] += 1
                Q0 += np.outer(chi, chi)
                P += np.outer(psi, psi)
                occ += chi.sum() ** 2
                if admissible:
                    pos = sum(1 for b in mem if sign[b] > 0)
                    neg = len(mem) - pos
                    Nn += len(mem); Dn += (pos - neg) ** 2; Bn += 2 * pos * neg
                    for b in mem:
                        for c in mem:
                            if b != c:
                                Lpair[b, c] += LOG2
        Nn *= LOG2; Dn *= LOG2; Bn *= LOG2
        if Dn > LOG2 * occ + 1e-9:
            viol["forest_le_occupied"] += 1
        roots = {}
        for b in range(2 * n):
            roots.setdefault(whitney[b], []).append(b)
        S = sum(len(m) ** 2 for m in roots.values())
        if LOG2 * S > Dn + 2 * Bn + 2 * LOG2 * n + 1e-9:
            viol["occupancy"] += 1
        for mem in roots.values():
            for b in mem:
                for c in mem:
                    if b == c or idx[b] == idx[c]:
                        continue
                    i, j = idx[b], idx[c]
                    if sign[b] != sign[c] and Lpair[b, c] > W[i, j] + 1e-9:
                        viol["compare_i"] += 1
                    if sign[b] == sign[c] and W[i, j] > C0 + 1e-12:
                        viol["compare_ii"] += 1
        EN += Nn; ED += Dn; EB += Bn; ES += S
        EL += Lpair[:n, n:]                              # L(z_i, -z_j)
    Q0 *= LOG2 / (2 * samples); P *= LOG2 / (2 * samples)
    EN /= samples; ED /= samples; EB /= samples; ES /= samples; EL /= samples
    offd = ~np.eye(n, dtype=bool)
    basis = np.linalg.qr(np.eye(n) - np.ones((n, n)) / n)[0][:, : n - 1]
    trQ = n + np.trace(Q0)
    E = n + Q0.sum()
    print(f" configuration {label}: n = {n}, {samples} grid samples, "
          f"max W = {W.max():.2f}, tr Q = {trQ:.2f}, E = {E:.2f}")
    err_b = np.max(np.abs(Q0[offd] - Qoff[offd]))
    report("Lemma 6.2(b)  Q_ij = log|z_i+z_j|/|z_i-z_j|", err_b < MC_TOL,
           f"max error {err_b:.3f}, tolerance {MC_TOL}")
    err_c = np.max(np.abs(basis.T @ (2 * W + Q0 - P) @ basis))
    eig_c = np.linalg.eigvalsh(basis.T @ (W + (np.eye(n) + Q0) / 2) @ basis).min()
    report("Lemma 6.2(c)  2W + (Q - I) equals the psi-sum on zero-sum vectors", err_c < MC_TOL,
           f"max error {err_c:.3f}; estimated min eigenvalue of W + Q/2 on zero-sum "
           f"vectors {eig_c:.3f}, the lemma needs >= 0")
    report("Lemma 6.4  D <= w sum over occupied cells (per sample)",
           viol["forest_le_occupied"] == 0)
    report("Lemma 6.4  E D <= 2(E - n)", ED <= 2 * (E - n) + MC_TOL,
           f"{ED:.2f} <= {2 * (E - n):.2f}")
    bound = 2 * LOG2 * n * (math.log2(4 / B0) + 2)
    report("Lemma 6.4  2 tr(Q - I) - E N <= 2wn(log2(4/b_0) + 2)",
           2 * np.trace(Q0) - EN <= bound, f"{2 * np.trace(Q0) - EN:.2f} <= {bound:.2f}")
    report("Lemma 6.5(i)  L(z_i,-z_j) <= W_ij in a common Whitney cell (per sample)",
           viol["compare_i"] == 0)
    report("Lemma 6.5(ii)  W_ij <= c_0 for equal signs in a common Whitney cell (per sample)",
           viol["compare_ii"] == 0)
    gap = np.max((Y - EL)[offd])
    report("Lemma 6.5(iii)  Y_ij <= E L(z_i,-z_j) + c_1", gap <= C1,
           f"max(Y - E L) = {gap:.2f}, c_1 = {C1:.2f}")
    report("Lemma 6.6  w S <= D + 2B + 2wn (per sample)", viol["occupancy"] == 0)
    mW = max_matching(np.abs(W))
    const = 2 + 2 * LOG2 * (math.log2(4 / B0) + 2)
    report("Theorem 4.2  trace: 2 tr Q - C n <= E + (15/2) m(W)",
           2 * trQ - const * n <= E + 7.5 * mW + MC_TOL,
           f"{2 * trQ - const * n:.2f} <= {E + 7.5 * mW:.2f}")
    kappa0 = 1 + 3 * C1
    near = sum(1 for i in range(n) for j in range(n) if abs(lam[i] - lam[j]) <= kappa0)
    lhs = K.sum() + n * n + 3 * W.sum()
    rhs = 1.5 * EB + (1 + 3 * C1) * near
    report("Theorem 4.2  joint: sum K + n^2 + 3 sum W <= (3/2) E B + (1+3c_1) #near pairs",
           lhs <= rhs + MC_TOL, f"{lhs:.2f} <= {rhs:.2f}")


if __name__ == "__main__":
    check_F()
    check_identities()
    print("Part 3: Monte Carlo over the random grid")
    simulate(6, 1500, "A")
    simulate(8, 1500, "B")
    simulate(5, 1500, "C", spread=3.0)
    simulate(7, 1500, "D", spread=0.2)
    print("ALL CHECKS PASSED" if not FAILURES else f"FAILED: {FAILURES}")
    sys.exit(1 if FAILURES else 0)
