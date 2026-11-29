"""Checks for Section 2 of the paper, in exact integer arithmetic.

Positive real numbers are modelled by integer exponent vectors with respect
to multiplicatively independent generators, so products become sums of
vectors and the multiplicative rank becomes the rank of an integer matrix.

  Lemma 2.2  |HH| >= (1 + r/2) h  for a set H containing 1.
  Lemma 2.3  (dot products pay for rank)  rho <= 2|T|/h - 2, where T
             contains all products g_ij A_i A_j and rho is the rank of the
             numbers g_ij / sqrt(g_ii g_jj).
  Exponent   the arithmetic of the conditional exponent
             (2 beta - 1) / (3 beta - 2).

These are consistency tests on examples, not a proof.
"""
import random
import sys
from fractions import Fraction

rng = random.Random(20261128)
FAILURES = []


def report(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILURES.append(name)


def rank(rows):
    """Rank over Q of a list of integer vectors."""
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


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def random_vector(dim, size, sparse=False):
    if sparse:
        v = [0] * dim
        v[rng.randrange(dim)] = rng.randint(-size, size)
        return tuple(v)
    return tuple(rng.randint(-size, size) for _ in range(dim))


def check_freiman(trials=2000):
    print("Lemma 2.2 (weak form of Freiman's lemma)")
    worst = None
    equal = 0
    for _ in range(trials):
        dim = rng.randint(1, 4)
        h = rng.randint(1, 12)
        H = {tuple([0] * dim)}
        while len(H) < h:
            if rng.random() < 0.5 and len(H) > 1:      # structured: extend a progression
                a, b = rng.sample(sorted(H), 2)
                H.add(tuple(2 * x - y for x, y in zip(a, b)))
            else:
                H.add(random_vector(dim, 2))
        H = sorted(H)
        r = rank(H)
        HH = {add(x, y) for x in H for y in H}
        slack = Fraction(len(HH)) - (1 + Fraction(r, 2)) * len(H)
        worst = slack if worst is None else min(worst, slack)
        equal += slack == 0
    report("|HH| >= (1 + r/2) h", worst >= 0,
           f"min slack {float(worst):.2f}, equality in {equal} of {trials} trials")


def check_rank_cost(trials=600):
    print("Lemma 2.3 (dot products pay for rank)")
    worst = None
    for _ in range(trials):
        dim = rng.randint(2, 5)
        d = rng.randint(2, 5)
        h = rng.randint(1, 7)
        mode = rng.choice(("random", "progressions", "cosets"))
        if mode == "random":
            A = [sorted({random_vector(dim, 2) for _ in range(40)})[:h] for _ in range(d)]
            A = [a for a in A if len(a) == h]
            if len(A) < 2:
                continue
            d = len(A)
            g = [[random_vector(dim, 2) for _ in range(d)] for _ in range(d)]
        else:
            q = tuple([1] + [0] * (dim - 1))            # a common ratio
            A = []
            for _ in range(d):
                start = rng.randint(-2, 2)
                A.append([tuple((start + k) * x for x in q) for k in range(h)])
            if mode == "progressions":
                g = [[random_vector(dim, 1, sparse=True) for _ in range(d)] for _ in range(d)]
            else:                                       # few cosets of <q>
                reps = [random_vector(dim, 2) for _ in range(rng.randint(1, 3))]
                g = [[add(rng.choice(reps), tuple(rng.randint(-2, 2) * x for x in q))
                      for _ in range(d)] for _ in range(d)]
        # g need not be symmetric in the lemma; symmetrize half of the time
        if rng.random() < 0.5:
            for i in range(d):
                for j in range(i):
                    g[i][j] = g[j][i]
        T = {add(add(g[i][j], x), y) for i in range(d) for j in range(d)
             for x in A[i] for y in A[j]}
        # rank of g_ij / sqrt(g_ii g_jj) = rank of the squares 2 g_ij - g_ii - g_jj
        coeff = [tuple(2 * a - b - c for a, b, c in zip(g[i][j], g[i][i], g[j][j]))
                 for i in range(d) for j in range(d)]
        rho = rank(coeff)
        slack = Fraction(2 * len(T), h) - 2 - rho
        worst = slack if worst is None else min(worst, slack)
    report("rho <= 2|T|/h - 2", worst >= 0, f"min slack {float(worst):.2f}")


def check_exponent():
    print("Conditional exponent")
    ok = True
    for num, den in ((2, 1), (3, 2), (5, 4), (11, 10)):
        beta = Fraction(num, den)
        # N << t D^(1-1/beta) and D << t^2/N give N^(2-1/beta) << t^(3-2/beta)
        expo = (2 - 1 / beta) / (3 - 2 / beta)
        ok &= expo == (2 * beta - 1) / (3 * beta - 2)
    ok &= (2 * Fraction(2) - 1) / (3 * Fraction(2) - 2) == Fraction(3, 4)
    ok &= (2 * Fraction(3, 2) - 1) / (3 * Fraction(3, 2) - 2) == Fraction(4, 5)
    report("(2 beta - 1)/(3 beta - 2): 3/4 at beta = 2 and 4/5 at beta = 3/2", ok)


if __name__ == "__main__":
    check_freiman()
    check_rank_cost()
    check_exponent()
    print("ALL CHECKS PASSED" if not FAILURES else f"FAILED: {FAILURES}")
    sys.exit(1 if FAILURES else 0)
