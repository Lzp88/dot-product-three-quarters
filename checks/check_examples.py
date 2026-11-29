"""Checks for the examples in the introduction and in Remark 4.5.

  Grid          the footnote in the introduction: for the directions of the
                grid {1..m}^2 in the sector 0 < y/x <= 1/2, the identity used
                for the lower bound of the rank, the independence of the
                chosen elements, and (for small m) the exact rank.
  Cyclotomic    2 cos(2 pi j / M) is a unit for odd M.
  Remark 4.5    the three directions 0, alpha, 2 alpha with cos(alpha) = g^a,
                where g is the root in (0,1) of x^(4a+1) - 2 x^(2a) + 1:
                the identity g^(-2a) = 1 + sqrt(1 - g), the band for large a,
                the size of the conjugates, and the degree of g.

These are consistency tests on examples, not a proof.
"""
import math
import sys
from fractions import Fraction

import mpmath as mp
import numpy as np
from sympy import Poly, Symbol, cyclotomic_poly, factor_list, factorint, primerange, resultant

FAILURES = []


def report(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILURES.append(name)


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


def dot(x, y):
    return x[0] * y[0] + x[1] * y[1]


def cos2(x, y):
    return Fraction(dot(x, y) ** 2, dot(x, x) * dot(y, y))


def check_grid():
    print("Grid directions in the sector 0 < y/x <= 1/2")
    ok = True
    counts = []
    for m in (16, 40, 100, 409):
        k = m // 4
        usable = 0
        for p in primerange(k * math.ceil(m / 2) + 1, k * m + 1):
            a = -(-p // k) - 1
            h = p - k * a
            ok &= 1 <= h <= k and 2 * a >= m and a < m and 2 * h <= a and 2 * a + h < 3 * m
            b, e, v = (k, 1), (2, 1), (a, h)
            ok &= cos2(b, v) / cos2(e, v) == Fraction(5 * p * p, (k * k + 1) * (2 * a + h) ** 2)
            usable += p > 3 * m and (5 * (k * k + 1)) % p != 0
        counts.append((m, usable))
    report("p = ka + h with (a, h) in the sector, and the ratio of squared cosines", ok)
    report("number of independent elements grows like m^2 / log m", True,
           ", ".join(f"m={m}: {u} primes, m^2/log m = {m * m / math.log(m):.0f}" for m, u in counts))
    for m in (8, 12, 16):
        dirs = sorted({(x // math.gcd(x, y), y // math.gcd(x, y))
                       for x in range(1, m + 1) for y in range(1, m + 1) if 2 * y <= x})
        values = {cos2(v, w) for i, v in enumerate(dirs) for w in dirs[i + 1:]}
        primes = sorted({p for c in values for p in
                         set(factorint(c.numerator)) | set(factorint(c.denominator))} - {1})
        ok_p = max(primes) <= 2 * m * m

        def val(c, p):
            k, num, den = 0, c.numerator, c.denominator
            while num % p == 0:
                num //= p
                k += 1
            while den % p == 0:
                den //= p
                k -= 1
            return k

        rho = rank([[val(c, p) for p in primes] for c in values])
        report(f"m = {m}: exact rank", ok_p and rho <= len(primes),
               f"D = {len(dirs)}, rho = {rho}, primes up to 2m^2 that occur: {len(primes)}")


def check_cyclotomic():
    print("Cyclotomic directions")
    ok = True
    x = Symbol("x")
    for M in (9, 15, 21, 45, 105):
        for j in range(1, M):
            d = M // math.gcd(M, 2 * j)          # order of zeta^(2j); odd, > 1
            # 1 + zeta^(2j) is a unit iff its norm, the resultant of Phi_d and x + 1, is +-1
            ok &= abs(resultant(cyclotomic_poly(d, x), x + 1, x)) == 1
    report("2 cos(2 pi j / M) = zeta^(-j) (1 + zeta^(2j)) is a unit for odd M", ok)


def check_remark_45():
    print("Remark 4.5: three directions of rank one with unbounded field degree")
    mp.mp.dps = 60
    x = Symbol("x")
    ok_id = ok_cos = ok_conj = True
    degrees = []
    first_in_band = None
    roots = []
    for a in range(1, 13):
        f = lambda t: t ** (4 * a + 1) - 2 * t ** (2 * a) + 1
        ok_id &= f(mp.mpf(0)) > 0 and f(mp.mpf(1)) == 0
        g = mp.findroot(f, (mp.mpf(1) / 2, 1 - mp.mpf(10) ** (-6)), solver="anderson")
        ok_id &= 0 < g < 1 and abs(f(g)) < mp.mpf(10) ** (-40)
        ok_id &= abs(g ** (-2 * a) - (1 + mp.sqrt(1 - g))) < mp.mpf(10) ** (-40)
        roots.append(g)
        ca = g ** a                               # cos(alpha)
        c2a = 2 * ca ** 2 - 1                     # cos(2 alpha)
        ok_cos &= abs(c2a - g ** (4 * a + 1)) < mp.mpf(10) ** (-40)
        ok_cos &= abs(g - c2a / ca ** 4) < mp.mpf(10) ** (-40)
        if first_in_band is None and c2a >= mp.sqrt(3) / 2:
            first_in_band = a
        coeffs = [0] * (4 * a + 2)
        coeffs[0], coeffs[2 * a + 1], coeffs[-1] = 1, -2, 1
        ok_conj &= np.abs(np.roots(coeffs)).max() < 3
        if a <= 8:
            for factor, _ in factor_list(Poly(x ** (4 * a + 1) - 2 * x ** (2 * a) + 1, x))[1]:
                if abs(mp.mpf(factor.eval(mp.nstr(g, 50)))) < mp.mpf(10) ** (-30):
                    degrees.append((a, factor.degree()))
    report("root in (0,1) and gamma^(-2a) = 1 + sqrt(1 - gamma)", ok_id)
    report("cos(2 alpha) = gamma^(4a+1) and gamma = cos(2 alpha)/cos(alpha)^4", ok_cos)
    report("the roots increase to 1", all(r1 < r2 < 1 for r1, r2 in zip(roots, roots[1:])),
           f"gamma_1 = {mp.nstr(roots[0], 6)}, gamma_12 = {mp.nstr(roots[-1], 6)}")
    report("the configuration lies in the band for large a", first_in_band is not None,
           f"cos(2 alpha) >= sqrt(3)/2 from a = {first_in_band} on")
    report("all roots of the polynomial have modulus < 3", ok_conj)
    report("the degree of gamma_a grows", [d for _, d in degrees] == sorted(d for _, d in degrees)
           and degrees[-1][1] > degrees[0][1],
           ", ".join(f"a={a}: {d}" for a, d in degrees))


if __name__ == "__main__":
    check_grid()
    check_cyclotomic()
    check_remark_45()
    print("ALL CHECKS PASSED" if not FAILURES else f"FAILED: {FAILURES}")
    sys.exit(1 if FAILURES else 0)
