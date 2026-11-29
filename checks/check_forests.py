"""Checks for Section 3 of the paper (no number theory).

  Lemma 3.1  maximal inequality: the sharp envelope is computed by linear
             programming, and  sum_l mu_l lambda*(l) <= r  is tested.
  Lemma 3.3  spreading:  n m_-(W) <= sum K  for pseudometrics K >= (-W)_+.
  Lemma 3.5  signed forests: identities (i), the bottom-up matching (ii),
             the trace inequality (iii) and the balanced witness (iv).
  Lemma 3.6  projection to the indices: the random-priority selection, the
             inequality J <= (2m-1) m(W), and the witness behind the second
             inequality of the lemma.

Lemma 3.5 and Lemma 3.6 are tested in exact rational arithmetic on random
signed forests.  These are consistency tests on examples, not a proof.
"""
import itertools
import random
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

rng = random.Random(20261128)
nprng = np.random.default_rng(20261128)
FAILURES = []


def report(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILURES.append(name)


def max_matching(weight, n):
    """Maximum of sum of weight(i, j) over matchings of {0..n-1} (weights >= 0)."""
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


def m_abs(W):
    n = len(W)
    return max_matching(lambda i, j: abs(W[i][j]), n)


def m_minus(W):
    n = len(W)
    return max_matching(lambda i, j: max(-W[i][j], 0), n)


# ---------------------------------------------------------------- Lemma 3.1
def check_maximal_inequality(trials=60):
    print("Lemma 3.1 (maximal inequality)")
    worst_sharp = 0.0
    worst_random = 0.0
    for _ in range(trials):
        L = rng.randint(3, 9)
        r = rng.randint(1, min(4, L))
        mu = nprng.uniform(0.2, 3.0, L)
        B = nprng.normal(size=(L, r))            # V = column space of B
        # sharp envelope: lambda*(l) = max h(l) over h in V with ||h|| <= 1
        total = 0.0
        for l0 in range(L):
            # variables: a (r, free), t (L, >= 0);  |B a| <= t,  mu.t <= 1
            c = np.concatenate([-B[l0], np.zeros(L)])
            A_ub = np.block([[B, -np.eye(L)], [-B, -np.eye(L)],
                             [np.zeros((1, r)), mu[None, :]]])
            b_ub = np.concatenate([np.zeros(2 * L), [1.0]])
            bounds = [(None, None)] * r + [(0, None)] * L
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
            assert res.status == 0
            total += mu[l0] * (-res.fun)
        worst_sharp = max(worst_sharp, total / r)
        # a random finite family
        fam = B @ nprng.normal(size=(r, 40))
        lhs = float(np.sum(mu * np.max(np.abs(fam), axis=1)))
        rhs = r * float(np.max(mu @ np.abs(fam)))
        worst_random = max(worst_random, lhs / rhs)
    report("sum_l mu_l lambda*(l) <= r for the sharp envelope",
           worst_sharp <= 1 + 1e-7, f"max ratio {worst_sharp:.6f}")
    report("inequality for random families", worst_random <= 1 + 1e-9,
           f"max ratio {worst_random:.4f}")


# ---------------------------------------------------------------- Lemma 3.3
def check_spreading(trials=300):
    print("Lemma 3.3 (spreading)")
    worst = None
    for _ in range(trials):
        n = rng.randint(2, 9)
        pts = [(rng.randint(0, 12), rng.randint(0, 12)) for _ in range(n)]
        scale = Fraction(1, rng.randint(1, 4))
        K = [[scale * (abs(p[0] - q[0]) + abs(p[1] - q[1])) for q in pts] for p in pts]
        W = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    w = -K[i][j] * Fraction(rng.randint(0, 8), 8)
                else:
                    w = Fraction(rng.randint(0, 20), 4)
                W[i][j] = W[j][i] = w
        gap = sum(map(sum, K)) - n * m_minus(W)
        worst = gap if worst is None else min(worst, gap)
    report("n m_-(W) <= sum_{i,j} K_ij", worst >= 0, f"min slack {float(worst):.3f}")


# ------------------------------------------------------------ signed forests
def random_forest(N):
    """A random laminar family on range(N) with positive rational weights."""
    nodes = {}

    def add(S):
        S = frozenset(S)
        nodes[S] = nodes.get(S, 0) + Fraction(rng.randint(1, 6), rng.randint(1, 3))

    def split(S):
        S = list(S)
        if len(S) < 2 or rng.random() < 0.15:
            return
        rng.shuffle(S)
        parts = rng.randint(2, min(3, len(S)))
        cuts = sorted(rng.sample(range(1, len(S)), parts - 1))
        blocks = [S[a:b] for a, b in zip([0] + cuts, cuts + [len(S)])]
        for block in blocks:
            if rng.random() < 0.85:
                add(block)
                if rng.random() < 0.3:          # the same subset at another level
                    add(block)
                split(block)

    labels = list(range(N))
    rng.shuffle(labels)
    k = rng.randint(1, max(1, N // 2))
    cuts = sorted(rng.sample(range(1, N), k - 1)) if k > 1 else []
    for a, b in zip([0] + cuts, cuts + [N]):
        block = labels[a:b]
        if rng.random() < 0.9:
            add(block)
        split(block)
    return nodes


def forest_data(nodes, eps, N):
    M = [[Fraction(0)] * N for _ in range(N)]
    for U, w in nodes.items():
        for x in U:
            for y in U:
                M[x][y] += w
    C = [[M[x][y] if eps[x] != eps[y] else Fraction(0) for y in range(N)] for x in range(N)]
    Q = [[eps[x] * eps[y] * M[x][y] for y in range(N)] for x in range(N)]
    return M, C, Q


def bottom_up_matching(nodes, eps):
    partner = {}
    for U in sorted(nodes, key=len):
        pos = [x for x in sorted(U) if eps[x] > 0 and x not in partner]
        neg = [x for x in sorted(U) if eps[x] < 0 and x not in partner]
        for x, y in zip(pos, neg):
            partner[x] = y
            partner[y] = x
    return partner


def roots_of(nodes):
    return [U for U in nodes if not any(U < V for V in nodes)]


def check_signed_forests(trials=400):
    print("Lemma 3.5 (signed forests), exact arithmetic")
    ok = dict(i=True, ii=True, iii=True, iv=True)
    tight_iii = None
    for _ in range(trials):
        N = rng.randint(2, 12)
        nodes = random_forest(N)
        if not nodes:
            continue
        eps = [rng.choice((-1, 1)) for _ in range(N)]
        M, C, Q = forest_data(nodes, eps, N)
        a = {U: sum(1 for x in U if eps[x] > 0) for U in nodes}
        b = {U: len(U) - a[U] for U in nodes}
        trQ = sum(Q[x][x] for x in range(N))
        oneQone = sum(map(sum, Q))
        sumC = sum(map(sum, C))
        ok["i"] &= trQ == sum(w * len(U) for U, w in nodes.items())
        ok["i"] &= oneQone == sum(w * (a[U] - b[U]) ** 2 for U, w in nodes.items())
        ok["i"] &= sumC == 2 * sum(w * a[U] * b[U] for U, w in nodes.items())
        partner = bottom_up_matching(nodes, eps)
        pairs = {frozenset((x, y)) for x, y in partner.items()}
        J = sum(w * min(a[U], b[U]) for U, w in nodes.items())
        for U in nodes:
            ok["ii"] &= sum(1 for p in pairs if p <= U) == min(a[U], b[U])
        ok["ii"] &= all(eps[x] != eps[y] for x, y in partner.items())
        ok["ii"] &= sum(C[min(p)][max(p)] for p in pairs) == J
        lhs = sum(w * len(U) for U, w in nodes.items() if len(U) >= 2)
        rhs = Fraction(1, 2) * sum(w * (a[U] - b[U]) ** 2 for U, w in nodes.items()
                                   if len(U) >= 2) + Fraction(5, 2) * J
        ok["iii"] &= lhs <= rhs
        tight_iii = rhs - lhs if tight_iii is None else min(tight_iii, rhs - lhs)
        v = [eps[x] if x in partner else 0 for x in range(N)]
        for R in roots_of(nodes):
            ok["iv"] &= sum(v[x] for x in R) == 0
        ok["iv"] &= sum(v) == 0
        vCv = sum(v[x] * C[x][y] * v[y] for x in range(N) for y in range(N))
        ok["iv"] &= -vCv >= Fraction(1, 2) * sumC - Fraction(1, 4) * oneQone
    report("(i) trace, quadratic form and opposite mass", ok["i"])
    report("(ii) every node contains exactly min(a_U, b_U) pairs", ok["ii"])
    report("(iii) trace inequality", ok["iii"], f"min slack {float(tight_iii):.3f}")
    report("(iv) balanced witness", ok["iv"])


def check_projection(trials=300):
    print("Lemma 3.6 (projection to the indices), exact arithmetic")
    ok = dict(J=True, trace=True, keep=True, match=True, chain=True, witness=True)
    min_keep_margin = None
    for _ in range(trials):
        N = rng.randint(3, 11)
        nodes = random_forest(N)
        if not nodes:
            continue
        eps = [rng.choice((-1, 1)) for _ in range(N)]
        M, C, Q = forest_data(nodes, eps, N)
        roots = roots_of(nodes)
        root_of = {}
        for idx, R in enumerate(roots):
            for x in R:
                root_of[x] = idx
        m = rng.choice((1, 2, 3))
        # fibers of size <= m; two labels of one fiber never share a root
        fibers = []
        order = list(range(N))
        rng.shuffle(order)
        for x in order:
            options = [f for f in fibers if len(f) < m and
                       all(root_of.get(y, ('none', y)) != root_of.get(x, ('none', x))
                           for y in f)]
            if options and rng.random() < 0.6:
                rng.choice(options).append(x)
            else:
                fibers.append([x])
        n = len(fibers)
        if n < 2 or n > 11:
            continue
        pi = {x: i for i, f in enumerate(fibers) for x in f}
        W = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                lower = max([C[x][y] for x in fibers[i] for y in fibers[j]
                             if eps[x] != eps[y] and x in root_of and
                             root_of.get(x) == root_of.get(y)] + [Fraction(0)])
                if lower > 0:
                    w = lower + Fraction(rng.randint(0, 6), 4)
                else:
                    w = Fraction(rng.randint(-12, 12), 4)
                W[i][j] = W[j][i] = w
        a = {U: sum(1 for x in U if eps[x] > 0) for U in nodes}
        b = {U: len(U) - a[U] for U in nodes}
        J = sum(w * min(a[U], b[U]) for U, w in nodes.items())
        mW = m_abs(W)
        ok["J"] &= J <= (2 * m - 1) * mW
        lhs = sum(w * len(U) for U, w in nodes.items() if len(U) >= 2)
        rhs = Fraction(1, 2) * sum(w * (a[U] - b[U]) ** 2 for U, w in nodes.items()
                                   if len(U) >= 2) + Fraction(5, 2) * (2 * m - 1) * mW
        ok["trace"] &= lhs <= rhs
        partner = bottom_up_matching(nodes, eps)
        pairs = sorted({tuple(sorted((x, y))) for x, y in partner.items()})
        # random priorities
        draws = 300
        kept_count = {p: 0 for p in pairs}
        for _ in range(draws):
            prio = {p: rng.random() for p in pairs}
            kept = []
            for p in pairs:
                idx = {pi[p[0]], pi[p[1]]}
                rivals = [q for q in pairs if {pi[q[0]], pi[q[1]]} & idx]
                if prio[p] == min(prio[q] for q in rivals):
                    kept.append(p)
            used = [pi[x] for p in kept for x in p]
            ok["match"] &= len(used) == len(set(used))
            ok["match"] &= sum(C[p[0]][p[1]] for p in kept) <= mW
            for p in kept:
                kept_count[p] += 1
        for p in pairs:
            freq = kept_count[p] / draws
            margin = freq - 1 / (2 * m - 1) + 4 * (0.25 / draws) ** 0.5
            min_keep_margin = margin if min_keep_margin is None else min(min_keep_margin, margin)
            ok["keep"] &= margin >= 0
        # the witness behind the second inequality
        v = [eps[x] if x in partner else 0 for x in range(N)]
        sumC = sum(map(sum, C))
        oneQone = sum(map(sum, Q))
        vCv = sum(v[x] * C[x][y] * v[y] for x in range(N) for y in range(N))
        H = sum(max(W[pi[x]][pi[y]], 0) for R in roots for x in R for y in R
                if eps[x] == eps[y])
        avg = sum(-v[x] * v[y] * W[pi[x]][pi[y]] for R in roots for x in R for y in R)
        ok["chain"] &= avg >= -vCv - H >= Fraction(1, 2) * sumC - Fraction(1, 4) * oneQone - H
        if len(roots) <= 10:
            best = None
            for signs in itertools.product((1, -1), repeat=len(roots)):
                vt = [Fraction(0)] * n
                for x in range(N):
                    if x in root_of:
                        vt[pi[x]] += Fraction(signs[root_of[x]] * v[x], m)
                ok["witness"] &= sum(vt) == 0 and all(abs(t) <= 1 for t in vt)
                val = -sum(vt[i] * W[i][j] * vt[j] for i in range(n) for j in range(n))
                best = val if best is None else max(best, val)
            # Z(W) >= best >= avg / m^2, which gives the second inequality
            ok["witness"] &= m * m * best >= avg
            ok["witness"] &= sumC <= 2 * m * m * best + Fraction(1, 2) * oneQone + 2 * H
    report("J <= (2m-1) m(W)", ok["J"])
    report("first inequality (trace) after projection", ok["trace"])
    report("kept pairs project to a matching of weight <= m(W)", ok["match"])
    report("each pair is kept with probability >= 1/(2m-1) (Monte Carlo)",
           ok["keep"], f"min margin incl. 4 sigma {min_keep_margin:.3f}")
    report("chain  m^2 E[-v~ W v~] >= -v C v - H >= sum C/2 - 1Q1/4 - H", ok["chain"])
    report("second inequality with Z(W) replaced by the best explicit witness", ok["witness"])


if __name__ == "__main__":
    check_maximal_inequality()
    check_spreading()
    check_signed_forests()
    check_projection()
    print("ALL CHECKS PASSED" if not FAILURES else f"FAILED: {FAILURES}")
    sys.exit(1 if FAILURES else 0)
