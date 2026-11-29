"""Checks for Sections 4 and 5 where only finite places are needed, in exact arithmetic.

Two families of directions are used (Remark 4.4):

  rational unit vectors      the number field is Q;
  rational slopes            directions of integer points; the unit vectors lie
                             in a totally real field, every embedding maps them
                             to +-themselves, and the construction can be run
                             over Q with half-integer valuations of the cosines.

For every prime p the script builds the classes modulo p^k, the fixed tree,
the mixed orbits and the signed forest of Section 5, and tests

  Lemma 5.1    the three congruence facts (a), (b), (c);
  Lemma 5.2    V = B + C,  R + B <= D,  C_ij > 0 => K_ij = 0,  and the
               common fixed endpoint of a root;
  Theorem 4.1  W = C - K with C = W_+ and K = (-W)_+ a pseudometric,
               Q >= 0,  Q_ij <= ord(Delta_ij) - ord(c_ij),
               W + Q/2 >= 0 on zero-sum vectors, the trace estimate, and the
               joint estimate (with Z(W) replaced by an explicit witness);

and then, summing over the primes with weights log p,

  Section 4.3  the product formula, the gap  Q_ij <= -log cot|theta_i-theta_j|,
               the dimension count, the summed budgets from the proof of
               Proposition 3.4, and the conclusion  n <= 420 rho^2.

These are consistency tests on examples, not a proof.
"""
import itertools
import math
import random
import sys
from fractions import Fraction

import numpy as np
from sympy import factorint

rng = random.Random(20261128)
FAILURES = []
STATS = {}
COUNTS = {"places": 0, "places with an odd d_i": 0}


def flag(name, ok):
    STATS.setdefault(name, [0, 0])
    STATS[name][0] += 1
    if not ok:
        STATS[name][1] += 1
        if name not in FAILURES:
            FAILURES.append(name)


def ordp(x, p):
    """p-adic valuation of a rational number (infinity at zero)."""
    x = Fraction(x)
    if x == 0:
        return math.inf
    k, num, den = 0, x.numerator, x.denominator
    while num % p == 0:
        num //= p
        k += 1
    while den % p == 0:
        den //= p
        k -= 1
    return k


def max_matching(weight, n):
    best = [0] * (1 << n)
    for mask in range(1, 1 << n):
        i = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << i)
        value = best[rest]
        m2 = rest
        while m2:
            j = (m2 & -m2).bit_length() - 1
            m2 &= m2 - 1
            cand = weight(i, j) + best[rest & ~(1 << j)]
            if cand > value:
                value = cand
        best[mask] = value
    return best[(1 << n) - 1]


def rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows if any(r)]
    rk = 0
    cols = len(rows[0]) if rows else 0
    for c in range(cols):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def canonical(x, y, q, p):
    """Canonical representative of the class of a primitive vector modulo q = p^k."""
    if q == 1:
        return ()
    x %= q
    y %= q
    if x % p:
        return (1, y * pow(x, -1, q) % q)
    return (x * pow(y, -1, q) % q, 1)


def iota(cls, q, p):
    if q == 1:
        return ()
    return canonical(-cls[1], cls[0], q, p)


def local_place(vecs, p, unit):
    """The construction of Section 5 at the prime p.

    `vecs` are nonzero vectors with rational coordinates spanning the
    directions.  They are scaled to primitive vectors v_i, and
    W_ij = V_ij - (d_i + d_j)/2 is the valuation of the cosine (a half-integer
    when d_i + d_j is odd).  If `unit` is true the vectors are unit vectors and
    the statements specific to that case are tested as well.
    """
    n = len(vecs)
    m = [-min(ordp(vecs[i][0], p), ordp(vecs[i][1], p)) for i in range(n)]
    v = [(vecs[i][0] * Fraction(p) ** m[i], vecs[i][1] * Fraction(p) ** m[i]) for i in range(n)]
    dot = lambda a, b: a[0] * b[0] + a[1] * b[1]
    det = lambda a, b: a[0] * b[1] - a[1] * b[0]
    d = [ordp(dot(v[i], v[i]), p) for i in range(n)]
    COUNTS["places"] += 1
    COUNTS["places with an odd d_i"] += any(x % 2 for x in d)
    if unit:
        flag("unit vectors: exponents m_i are nonnegative and d_i = 2 m_i",
             all(m[i] >= 0 and d[i] == 2 * m[i] for i in range(n)))
    V = [[ordp(dot(v[i], v[j]), p) for j in range(n)] for i in range(n)]
    D = [[ordp(det(v[i], v[j]), p) if i != j else math.inf for j in range(n)] for i in range(n)]
    H = 1 + max([d[i] for i in range(n)] +
                [V[i][j] for i in range(n) for j in range(n) if i != j] +
                [D[i][j] for i in range(n) for j in range(n) if i != j])

    def residue(x, q):
        x = Fraction(x)
        return x.numerator * pow(x.denominator, -1, q) % q if q > 1 else 0

    cls = [[canonical(residue(v[i][0], p ** k), residue(v[i][1], p ** k), p ** k, p)
            for k in range(H + 1)] for i in range(n)]
    io = [[iota(cls[i][k], p ** k, p) for k in range(H + 1)] for i in range(n)]

    # Lemma 5.1
    for k in range(H + 1):
        for i in range(n):
            flag("Lemma 5.1(c)", (cls[i][k] == io[i][k]) == (k <= d[i]))
            for j in range(n):
                flag("Lemma 5.1(a)", (V[i][j] >= k) == (cls[j][k] == io[i][k]))
                if i != j:
                    flag("Lemma 5.1(b)", (D[i][j] >= k) == (cls[j][k] == cls[i][k]))

    B = [[min(d[i], d[j], D[i][j]) if i != j else 0 for j in range(n)] for i in range(n)]
    K = [[Fraction(d[i] + d[j], 2) - B[i][j] if i != j else Fraction(0) for j in range(n)]
         for i in range(n)]

    # mixed orbits, nodes, roots, signs
    nodes = []                       # (level, {class: [indices]})
    for k in range(1, H + 1):
        orbits = {}
        for i in range(n):
            if cls[i][k] != io[i][k]:
                orbits.setdefault(frozenset((cls[i][k], io[i][k])), {}) \
                      .setdefault(cls[i][k], []).append(i)
        for members in orbits.values():
            if len(members) == 2:
                nodes.append((k, members))
    eps = [1] * n
    for k, members in nodes:
        some = next(iter(members.values()))[0]
        is_root = cls[some][k - 1] == io[some][k - 1]
        if is_root:
            everyone = sorted(i for idx in members.values() for i in idx)
            positive = cls[everyone[0]][k]
            for i in everyone:
                flag("root level is d_i + 1", k == d[i] + 1)
                eps[i] = 1 if cls[i][k] == positive else -1
            flag("Lemma 5.2(iv)", len({(d[i], cls[i][d[i]]) for i in everyone}) == 1)
    M = [[0] * n for _ in range(n)]
    C = [[0] * n for _ in range(n)]
    for k, members in nodes:
        (ca, ia), (cb, ib) = members.items()
        flag("signs are constant on classes and opposite on the two classes",
             len({eps[i] for i in ia}) == 1 and len({eps[i] for i in ib}) == 1
             and eps[ia[0]] != eps[ib[0]])
        for i in ia + ib:
            for j in ia + ib:
                M[i][j] += 1
        for i in ia:
            for j in ib:
                C[i][j] += 1
                C[j][i] += 1
    R = [[M[i][j] - C[i][j] for j in range(n)] for i in range(n)]
    Q = [[eps[i] * eps[j] * M[i][j] for j in range(n)] for i in range(n)]
    flag("Q = R - C", all(Q[i][j] == R[i][j] - C[i][j] for i in range(n) for j in range(n)))

    # Lemma 5.2
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            flag("Lemma 5.2(i)", V[i][j] == B[i][j] + C[i][j])
            flag("Lemma 5.2(ii)", R[i][j] + B[i][j] <= D[i][j])
            if C[i][j] > 0:
                flag("Lemma 5.2(iii)", d[i] == d[j] and cls[i][d[i]] == cls[j][d[j]]
                     and K[i][j] == 0)

    # Theorem 4.1
    W = [[V[i][j] - Fraction(d[i] + d[j], 2) if i != j else Fraction(0) for j in range(n)]
         for i in range(n)]
    if unit:
        flag("unit vectors: W_ij = ord(c_ij) and the gap bound is ord(Delta_ij) - ord(c_ij)",
             all(W[i][j] == ordp(dot(vecs[i], vecs[j]), p) and
                 D[i][j] - V[i][j] == ordp(det(vecs[i], vecs[j]), p) - ordp(dot(vecs[i], vecs[j]), p)
                 for i in range(n) for j in range(n) if i != j))
    flag("W = C - K, C = W_+, K = (-W)_+",
         all(W[i][j] == C[i][j] - K[i][j] and C[i][j] == max(W[i][j], 0)
             and K[i][j] == max(-W[i][j], 0) for i in range(n) for j in range(n)))
    flag("K is a pseudometric",
         all(K[i][j] <= K[i][k] + K[k][j] for i in range(n) for j in range(n) for k in range(n)))
    flag("gap  Q_ij <= D_ij - V_ij",
         all(Q[i][j] <= D[i][j] - V[i][j] for i in range(n) for j in range(n) if i != j))
    Qf = np.array(Q, dtype=float)
    Wf = np.array([[float(x) for x in row] for row in W])
    flag("Q is positive semidefinite", np.linalg.eigvalsh(Qf).min() >= -1e-9)
    P = np.eye(n) - np.ones((n, n)) / n
    flag("W + Q/2 >= 0 on zero-sum vectors",
         np.linalg.eigvalsh(P @ (Wf + Qf / 2) @ P).min() >= -1e-9)
    trQ = sum(Q[i][i] for i in range(n))
    E = sum(map(sum, Q))
    mW = max_matching(lambda i, j: abs(W[i][j]), n)
    mminus = max_matching(lambda i, j: max(-W[i][j], 0), n)
    flag("trace  tr Q <= E/2 + (5/2) m(W)", trQ <= Fraction(E, 2) + Fraction(5, 2) * mW)
    sumK = sum(map(sum, K))
    sumW = sum(map(sum, W))
    flag("spreading  n m_-(W) <= sum K", n * mminus <= sumK)

    # explicit witness for Z(W): bottom-up matching in the forest, one sign per root
    forest = {}
    for k, members in nodes:
        U = frozenset(i for idx in members.values() for i in idx)
        forest[U] = forest.get(U, 0) + 1
    partner = {}
    for U in sorted(forest, key=len):
        pos = [x for x in sorted(U) if eps[x] > 0 and x not in partner]
        neg = [x for x in sorted(U) if eps[x] < 0 and x not in partner]
        for x, y in zip(pos, neg):
            partner[x] = y
            partner[y] = x
    roots = [U for U in forest if not any(U < T for T in forest)]
    root_of = {x: r for r, U in enumerate(roots) for x in U}
    vw = [eps[x] if x in partner else 0 for x in range(n)]
    zlow = Fraction(0)
    for signs in itertools.product((1, -1), repeat=min(len(roots), 12)):
        vt = [signs[root_of[x]] * vw[x] if x in root_of and root_of[x] < 12 else 0
              for x in range(n)]
        if sum(vt) != 0:
            continue
        val = -sum(vt[i] * W[i][j] * vt[j] for i in range(n) for j in range(n))
        zlow = max(zlow, val)
    flag("joint  sum K + 3 sum W <= 6 (E + Z), with a witness for Z",
         sumK + 3 * sumW <= 6 * (E + zlow))
    flag("joint  n m_-(W) + 3 sum W <= 6 (E + Z), with a witness for Z",
         n * mminus + 3 * sumW <= 6 * (E + zlow))
    if all(W[i][j] == 0 for i in range(n) for j in range(n)):
        flag("W = 0 implies Q = 0", not nodes)
    return W, Q, mW, mminus, zlow


def configuration(kind, n, bmax):
    """n distinct directions with angles in an interval of width at most pi/6."""
    slopes = set()
    if kind == "unit":
        # u = ((1 - s^2)/(1 + s^2), 2s/(1 + s^2)) has angle 2 arctan s <= pi/6
        while len(slopes) < n:
            b = rng.randint(4, bmax)
            a = rng.randint(1, max(1, int(0.26 * b)))
            if Fraction(a, b) <= Fraction(26, 100):
                slopes.add(Fraction(a, b))
        vecs = []
        for s in sorted(slopes):
            a, b = s.numerator, s.denominator
            vecs.append((Fraction(b * b - a * a, a * a + b * b), Fraction(2 * a * b, a * a + b * b)))
        return vecs
    # primitive integer vectors (b, a) with slope a/b <= 0.57 < tan(pi/6)
    while len(slopes) < n:
        b = rng.randint(2, bmax)
        a = rng.randint(1, max(1, int(0.57 * b)))
        if Fraction(a, b) <= Fraction(57, 100):
            slopes.add(Fraction(a, b))
    return [(Fraction(s.denominator), Fraction(s.numerator)) for s in sorted(slopes)]


def run_configuration(kind, n, bmax, label):
    vecs = configuration(kind, n, bmax)
    unit = kind == "unit"
    g = [[vecs[i][0] * vecs[j][0] + vecs[i][1] * vecs[j][1] for j in range(n)] for i in range(n)]
    dt = [[vecs[i][0] * vecs[j][1] - vecs[i][1] * vecs[j][0] for j in range(n)] for i in range(n)]
    # squared cosines and squared cotangents are rational in both cases
    cos2 = [[g[i][j] ** 2 / (g[i][i] * g[j][j]) for j in range(n)] for i in range(n)]
    cot2 = [[g[i][j] ** 2 / dt[i][j] ** 2 if i != j else None for j in range(n)] for i in range(n)]
    flag("directions in the band sqrt(3)/2 <= c_ij < 1",
         all(g[i][j] > 0 and 4 * cos2[i][j] >= 3 and cos2[i][j] < 1
             for i in range(n) for j in range(n) if i != j)
         and (not unit or all(g[i][i] == 1 for i in range(n))))
    primes = set()
    for i in range(n):
        for x in vecs[i]:
            if x != 0:
                primes |= set(factorint(abs(x.numerator))) | set(factorint(x.denominator))
        for j in range(i, n):
            for x in (g[i][j], dt[i][j]):
                if x != 0:
                    primes |= set(factorint(abs(x.numerator))) | set(factorint(x.denominator))
    primes.discard(1)
    primes = sorted(primes)
    outside = [q for q in (3, 7, 11, 13, 10007) if q not in primes][:2]
    local = {p: local_place(vecs, p, unit) for p in primes + outside}
    for q in outside:
        flag("primes outside the support give W = 0",
             all(x == 0 for row in local[q][0] for x in row))

    # Section 4.3: sum over the primes with weights log p
    logp = {p: math.log(p) for p in primes}
    Wsum = sum(logp[p] * np.array([[float(x) for x in row] for row in local[p][0]])
               for p in primes)
    Qsum = sum(logp[p] * np.array(local[p][1], dtype=float) for p in primes)
    logc = np.array([[0.5 * math.log(cos2[i][j]) if i != j else 0.0 for j in range(n)]
                     for i in range(n)])
    flag("product formula  sum_p log p W_p = log c", np.abs(Wsum - logc).max() < 1e-9)
    cot = np.array([[0.5 * math.log(float(cot2[i][j])) if i != j else 0.0 for j in range(n)]
                    for i in range(n)])
    off = ~np.eye(n, dtype=bool)
    gap = 0.5 * math.log(3)
    flag("gap  Q_ij <= -log cot|theta_i - theta_j| <= -g",
         (Qsum[off] <= -cot[off] + 1e-9).all() and (-cot[off] <= -gap + 1e-12).all())
    flag("sum_p log p Q_p is positive semidefinite", np.linalg.eigvalsh(Qsum).min() >= -1e-9)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    # the rank of the cosines equals the rank of their squares
    rho = rank([[ordp(cos2[i][j], p) for p in primes] for (i, j) in pairs])
    r = rank([[ordp(cos2[i][j], p) for (i, j) in pairs] for p in primes])
    flag("dimension of the span of the W_p is at most rho", r <= rho and rho >= 1)
    T = float(np.trace(Qsum))
    E = float(Qsum.sum())
    S_m = sum(logp[p] * float(local[p][2]) for p in primes)
    J = n * sum(logp[p] * float(local[p][3]) for p in primes)
    S_z = sum(logp[p] * float(local[p][4]) for p in primes)
    flag("matching budget  sum mu m(W_p) <= (2 rho / n) J", S_m <= 2 * rho / n * J + 1e-9)
    flag("joint budget  J <= 7 C_2 rho T  (C_2 = 6)", J <= 42 * rho * T + 1e-9)
    flag("quadratic budget  sum mu Z(W_p) <= 3 rho T, with witnesses for Z",
         S_z <= 3 * rho * T + 1e-9)
    flag("summed trace  T <= E/2 + (5/2) sum mu m(W_p)", T <= E / 2 + 2.5 * S_m + 1e-9)
    flag("conclusion  n <= 420 rho^2", n <= 420 * rho ** 2)
    print(f"  [{label}] n = {n}, {len(primes)} primes, rho = {rho}, "
          f"T = {T:.2f}, E = {E:.2f}, n T / (rho J) = {n * T / (rho * J) if J else float('inf'):.3f}, "
          f"n / rho^2 = {n / rho ** 2:.3f}")


if __name__ == "__main__":
    cases = [(3, 12), (4, 15), (5, 20), (6, 25), (7, 30), (8, 40), (9, 40),
             (4, 60), (6, 60), (8, 80), (5, 9), (10, 45)]
    print("Rational unit vectors: local construction at every prime and global assembly")
    for number, (n, bmax) in enumerate(cases, 1):
        run_configuration("unit", n, bmax, f"unit vectors {number}")
    print("Rational slopes (directions of integer points): finite places of Q only")
    for number, (n, bmax) in enumerate(cases, 1):
        run_configuration("slope", n, bmax, f"rational slopes {number}")
    print(f"Places examined: {COUNTS['places']}, of which "
          f"{COUNTS['places with an odd d_i']} have an odd d_i (half-integer valuations)")
    print("Summary of the individual tests (number of instances, failures):")
    for name, (count, bad) in STATS.items():
        print(f"  [{'PASS' if bad == 0 else 'FAIL'}] {name}  ({count} instances, {bad} failures)")
    print("ALL CHECKS PASSED" if not FAILURES else f"FAILED: {FAILURES}")
    sys.exit(1 if FAILURES else 0)
