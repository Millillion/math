"""Numerical test of the cyclotomic Jacobsthal theorem.

F(x) = prod_d (1 - x^d)^(e_d), c(N, K) = [x^K] F(x)^N. Claim, for odd primes p dividing no d:
  (a) if p^(r-1) || N (r >= 1) then c(Np, Kp) == c(N, K)  (mod p^(2r)) for every K >= 0;
  (b) c(Np, K) == 0 (mod p^r) whenever p does not divide K.
"""


def vp(x, p):
    """p-adic valuation (a huge number for x = 0)"""
    if x == 0:
        return 10**9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def poly_mul(a, b, N):
    """product of coefficient lists, truncated at x^N"""
    out = [0] * min(len(a) + len(b) - 1, N + 1)
    for i, x in enumerate(a):
        if x == 0 or i > N:
            continue
        for j, y in enumerate(b[: N + 1 - i]):
            out[i + j] += x * y
    return out

def series(spec, N, M):
    """coefficients of F^N up to x^M, spec = {d: e}"""
    out = [1] + [0] * M
    for d, e in spec.items():
        E = e * N
        # (1 - x^d)^E as a series
        f = [0] * (M + 1)
        c = 1
        for j in range(0, M // d + 1):
            f[j * d] = c * (-1) ** j
            c = c * (E - j) // (j + 1) if True else 0
        out = poly_mul(out, f, M)
    return out

def gbinom_series_ok():
    pass

SPECS = {
    "Phi3": {3: 1, 1: -1},                 # 1 + x + x^2
    "Phi6": {6: 1, 3: -1, 2: -1, 1: 1},    # 1 - x + x^2
    "(1+x)(1+x^3)": {2: 1, 1: -1, 6: 1, 3: -1},
    "Phi5": {5: 1, 1: -1},
    "Phi7": {7: 1, 1: -1},
    "Phi12": {12: 1, 6: -1, 4: -1, 2: 1},
    "(1+x+x^2+x^3)/(1-x^2)": {4: 1, 1: -1, 2: -1},
    "1/((1-x)(1-x^3))^2": {1: -2, 3: -2},
    "Phi3^2*Phi4/Phi10": {3: 2, 1: -2 - 1 + 1, 4: 1, 2: -1 + 1, 10: -1, 5: 1},
}

def test(name, spec, primes=(5, 7, 11, 13, 17, 19), Nmax=60):
    worst_a, worst_b, tests = None, None, 0
    for p in primes:
        if any(d % p == 0 for d in spec):
            continue
        for N in range(1, Nmax + 1):
            if N * p > 400:
                break
            r = vp(N, p) + 1
            M = N * p * max(1, sum(d * abs(e) for d, e in spec.items()) // 2 + 2)
            M = min(M, 2 * N * p * max(spec) + 10)
            big = series(spec, N * p, M)
            small = series(spec, N, M // p + 1)
            for K in range(0, len(small)):
                if K * p >= len(big):
                    break
                v = vp(big[K * p] - small[K], p)
                tests += 1
                if v < 2 * r and (worst_a is None or v - 2 * r < worst_a[0]):
                    worst_a = (v - 2 * r, p, N, K)
            for K in range(len(big)):
                if K % p:
                    v = vp(big[K], p)
                    if v < r and (worst_b is None or v - r < worst_b[0]):
                        worst_b = (v - r, p, N, K)
    print(f"{name:26s} {tests:6d} tests  (a): {'OK' if not worst_a else 'FAIL ' + str(worst_a)}"
          f"  (b): {'OK' if not worst_b else 'FAIL ' + str(worst_b)}", flush=True)

if __name__ == "__main__":
    for name, spec in SPECS.items():
        test(name, spec)
    print("-- controls: p divides some d, or p = 3 --")
    test("Phi5 at p=5", SPECS["Phi5"] | {}, primes=(5,)) if False else None
    for name, spec, primes in [("Phi5 with p=5", {5: 1, 1: -1}, (5,)), ("Phi3 with p=3", {3: 1, 1: -1}, (3,)),
                               ("(1+x) with p=3", {2: 1, 1: -1}, (3,))]:
        # bypass the divisibility filter for controls
        worst = None
        for p in primes:
            for N in range(1, 30):
                if N * p > 300: break
                r = vp(N, p) + 1
                big = series(spec, N * p, 3 * N * p); small = series(spec, N, 3 * N)
                for K in range(len(small)):
                    if K * p < len(big):
                        v = vp(big[K * p] - small[K], p)
                        if v < 2 * r and (worst is None or v - 2 * r < worst[0]): worst = (v - 2 * r, p, N, K)
        print(f"{name:26s} (a): {'OK' if not worst else 'FAIL ' + str(worst)}")
