"""Test OEIS supercongruence conjectures numerically, and measure how strong they really are.

For each claim  a(n p^r) == a(n p^(r-1)) (mod p^e(r))  we compute v_p of the difference for many n, r and
primes p. A difference with valuation below e(r) is a counterexample. If every valuation is above e(r),
the stronger exponent is reported: a candidate for a sharper conjecture.

Usage: python3 projects/supercongruence-survey/scripts/supercong.py [ids]
"""
import sys
from functools import lru_cache
from math import comb, factorial

LIMIT = 400  # largest index computed


def vp(x, p):
    if x == 0:
        return 10**9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def poly_mul(a, b, N):
    out = [0] * min(len(a) + len(b) - 1, N + 1)
    for i, x in enumerate(a):
        if x == 0 or i > N:
            continue
        for j, y in enumerate(b[: N + 1 - i]):
            out[i + j] += x * y
    return out


def poly_pow(a, e, N):
    res, base = [1], a[: N + 1]
    while e:
        if e & 1:
            res = poly_mul(res, base, N)
        e >>= 1
        if e:
            base = poly_mul(base, base, N)
    return res


def coeff_pow(poly, n):
    """[x^n] poly^n"""
    c = poly_pow(poly, n, n)
    return c[n] if n < len(c) else 0


@lru_cache(None)
def trinomial_row(n):
    row = [1]
    for _ in range(n):
        row = [(row[k - 2] if k >= 2 else 0) + (row[k - 1] if 1 <= k <= len(row) else 0) +
               (row[k] if k < len(row) else 0) for k in range(len(row) + 2)]
    return tuple(row)


def trinomial_row_fast(n):
    # (1+x+x^2)^n by binary powering
    return poly_pow([1, 1, 1], n, 2 * n)


@lru_cache(None)
def partitions_series(N):
    """coefficients of prod_{k>=1} 1/(1-x^k) up to x^N"""
    p = [1] + [0] * N
    for k in range(1, N + 1):
        for i in range(k, N + 1):
            p[i] += p[i - k]
    return p


def series_pow(s, e, N):
    """s^e for a power series with s[0] = 1, any integer e (negative allowed), mod x^(N+1)."""
    # use log/exp-free recurrence: if g = s^e then s*g' = e*s'*g
    g = [0] * (N + 1)
    g[0] = 1
    from fractions import Fraction
    gF = [Fraction(1)] + [Fraction(0)] * N
    for m in range(1, N + 1):
        acc = Fraction(0)
        for k in range(1, m + 1):
            if k < len(s) and s[k]:
                acc += s[k] * (e * k - (m - k)) * gF[m - k]
        gF[m] = acc / m
    assert all(x.denominator == 1 for x in gF)
    return [int(x) for x in gF]


@lru_cache(None)
def eta_k_series(N, w):
    """prod_{k>=1} 1/(1-x^k)^(k^w) up to x^N (w = 0: partitions, w = 1: plane partitions)."""
    s = [1] + [0] * N
    for k in range(1, N + 1):
        for _ in range(k ** w):
            for i in range(k, N + 1):
                s[i] += s[i - k]
    return s


SEQ = {}


def seq(name):
    def deco(f):
        SEQ[name] = lru_cache(None)(f)
        return f
    return deco


@seq("A132303")
def _(n): return sum(t ** 3 for t in trinomial_row_fast(n))
@seq("A132304")
def _(n): return sum(t ** 4 for t in trinomial_row_fast(n))
@seq("A132305")
def _(n): return sum(t ** 5 for t in trinomial_row_fast(n))
@seq("A228960")
def _(n): return coeff_pow([1, 1, 0, 1, 1], n)
@seq("A177316")
def _(n): return sum(comb(n, k) ** 2 * comb(n + k - 1, k) ** 2 for k in range(n + 1)) if n else 1
@seq("A098274")
def _(n): return sum(comb(n, k) ** 2 * comb(n + k, n) * comb(n + 2 * k, n) for k in range(n + 1))
@seq("A246437")
def _(n): return ((-1) ** n + trinomial_row_fast(n)[n]) // 2
@seq("A240688")
def _(n):
    # [x^n] ((1+x+x^2+x^3)/(1-x^2))^n
    inv = [1 if i % 2 == 0 else 0 for i in range(n + 1)]
    f = poly_mul([1, 1, 1, 1], inv, n)
    return coeff_pow(f, n)
@seq("A172434")
def _(n):
    f = factorial(n)
    return sum((f // (factorial(i) * factorial(j) * factorial(n - i - j))) ** 4
               for i in range(n + 1) for j in range(n + 1 - i))
@seq("A219562")
def _(n): return sum(comb(n + k, k) ** 4 for k in range(n + 1))
@seq("A008485")
def _(n): return series_pow(partitions_series(n), n, n)[n]
@seq("A008705")
def _(n): return series_pow(partitions_series(n), -n, n)[n]
@seq("A255672")
def _(n): return series_pow(eta_k_series(n, 1), n, n)[n]
@seq("A091527")
def _(n):
    from fractions import Fraction
    # Gamma(1+n/2)/Gamma(1+3n/2) with half-integers handled exactly (sqrt(pi) cancels)
    def gamma_half(m2):  # Gamma(1 + m2/2) / sqrt(pi)^(m2 odd)
        if m2 % 2 == 0:
            return Fraction(factorial(m2 // 2))
        k = (m2 + 1) // 2  # Gamma(k + 1/2) = (2k)! / (4^k k!) sqrt(pi)
        return Fraction(factorial(2 * k), 4 ** k * factorial(k))
    v = Fraction(factorial(3 * n), factorial(n) ** 2) * gamma_half(n) / gamma_half(3 * n)
    assert v.denominator == 1
    return int(v)


# claims: (sequence, shift, p_min, exponent(r), r_min, description)
CLAIMS = [
    ("A132303", 0, 5, lambda r: 2 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(2r)"),
    ("A132304", 0, 5, lambda r: 2 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(2r)"),
    ("A132305", 0, 5, lambda r: 2 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(2r)"),
    ("A228960", 0, 5, lambda r: 2 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(2r)"),
    ("A177316", 0, 5, lambda r: 3 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(3r)"),
    ("A098274", 0, 5, lambda r: 3 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(3r)"),
    ("A098274", -1, 5, lambda r: 3 * r, 1, "a(np^r-1) == a(np^(r-1)-1) mod p^(3r)"),
    ("A246437", 0, 5, lambda r: 2 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(2r)"),
    ("A240688", 0, 5, lambda r: 2 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(2r)"),
    ("A172434", 0, 5, lambda r: 3 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(3r)"),
    ("A255672", 0, 3, lambda r: 2 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(2r)"),
    ("A091527", 0, 5, lambda r: 3 * r, 1, "a(np^r) == a(np^(r-1)) mod p^(3r)"),
]
SPECIAL = [  # single-value claims a(k p) == c(p) mod p^e
    ("A008485", lambda p: p, lambda p: p + 1, 2, 3, "a(p) == p+1 mod p^2"),
    ("A008705", lambda p: p, lambda p: -1 - p, 2, 3, "a(p) == -1-p mod p^2"),
    ("A008705", lambda p: 2 * p, lambda p: p - 1, 2, 3, "a(2p) == p-1 mod p^2"),
]
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]


def run(ids=None):
    for sid, shift, pmin, e, rmin, desc in CLAIMS:
        if ids and sid not in ids:
            continue
        a = SEQ[sid]
        worst, tests, margins = None, 0, []
        for p in PRIMES:
            if p < pmin:
                continue
            for r in range(rmin, 6):
                for n in range(1, 8):
                    hi = n * p ** r + shift
                    if hi > LIMIT:
                        break
                    lo = n * p ** (r - 1) + shift
                    v = vp(a(hi) - a(lo), p)
                    tests += 1
                    margins.append((v - e(r), p, n, r, v))
                    if v < e(r) and (worst is None or v - e(r) < worst[0]):
                        worst = (v - e(r), p, n, r, v)
        mn = min(margins) if margins else None
        status = "COUNTEREXAMPLE" if worst else "holds"
        print(f"{sid} {desc}: {tests} tests, {status}; smallest margin {mn[0]} at p={mn[1]} n={mn[2]} r={mn[3]}"
              f" (v_p = {mn[4]})" + (f"; FAILS at p={worst[1]} n={worst[2]} r={worst[3]}" if worst else ""), flush=True)
    for sid, idx, val, e, pmin, desc in SPECIAL:
        if ids and sid not in ids:
            continue
        a = SEQ[sid]
        bad = [p for p in PRIMES if p >= pmin and idx(p) <= LIMIT and vp(a(idx(p)) - val(p), p) < e]
        vals = [vp(a(idx(p)) - val(p), p) for p in PRIMES if p >= pmin and idx(p) <= 200]
        print(f"{sid} {desc}: primes up to {max(p for p in PRIMES if idx(p) <= 200)}, "
              f"{'FAILS at ' + str(bad) if bad else 'holds'}; valuations {vals}", flush=True)


if __name__ == "__main__":
    run(set(sys.argv[1:]) or None)
