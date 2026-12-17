"""Prove (or refute) OEIS "Conjecture: D-finite with recurrence ..." claims for sequences
whose ordinary generating function f(x) is given in closed form in the entry's name.

Method. A recurrence  sum_k p_k(n) a(n-k) = 0  holding for n >= n0 is the same as saying that
    G(x) = sum_n [ sum_k p_k(n) a(n-k) ] x^n = sum_k x^k p_k(theta + k) f(x),   theta = x d/dx,
is a polynomial of degree < n0. We compute G exactly from the closed form with sympy. If G
simplifies to a polynomial P, the recurrence holds for every n > deg P, and the few n up to deg P
are checked directly against the series coefficients. Before that, the series of f is compared
with the terms in the OEIS entry, so a mis-parsed name cannot produce a false "proof".

Usage: python3 projects/oeis-recurrences/scripts/dfinite.py            # all candidates, writes the project's results/dfinite.jsonl
       python3 projects/oeis-recurrences/scripts/dfinite.py A105696    # one entry, verbose
"""
import json, pathlib, re, signal, sys
import sympy as sp
from sympy.parsing.sympy_parser import (parse_expr, standard_transformations,
                                        implicit_multiplication_application, convert_xor)

PROJECT = pathlib.Path(__file__).resolve().parent.parent
ROOT = PROJECT.parent.parent  # repository root (holds data/)
x, n = sp.symbols("x n")
TR = standard_transformations + (implicit_multiplication_application, convert_xor)
ALLOWED = {"x": x, "sqrt": sp.sqrt, "exp": sp.exp, "log": sp.log, "n": n}


def gf_from_name(name):
    """Return sympy expression of the o.g.f. in an 'Expansion of ...' name, or None."""
    if re.search(r"e\.g\.f|exponential", name, re.I):
        return None
    m = re.match(r"(?:Expansion of|G\.f\.:?)\s*(?:g\.f\.:?\s*|o\.g\.f\.:?\s*)?(.*)", name)
    if not m:
        return None
    s = m.group(1)
    s = re.split(r"\s+in powers of|\s*[,;]\s|\.\s|\.$|\s+where\b", s)[0].strip().rstrip(".")
    if re.search(r"[A-Za-wyz]\(|\b[A-Zac-wyz]\b", re.sub(r"sqrt|exp|log", "", s)):
        return None  # refers to another function (c(x), C, ...) we do not define
    try:
        e = parse_expr(s, local_dict=ALLOWED, transformations=TR)
    except Exception:
        return None
    return e if e.free_symbols <= {x} else None


def parse_recurrence(text):
    """'... recurrence: n*a(n) +(-3*n+2)*a(n-1) ... =0' -> {k: p_k(n)}"""
    m = re.search(r"recurrence:?\s*(.*?)=\s*0", text)
    if not m:
        return None
    s = m.group(1)
    syms = {}

    def rep(mm):
        k = -int(mm.group(1).replace(" ", "")) if mm.group(1) else 0
        syms.setdefault(k, sp.Symbol(f"A{k + 1000}"))
        return f"A{k + 1000}"

    s = re.sub(r"a\(n\s*([+-]\s*\d+)?\)", rep, s)
    try:
        e = sp.expand(parse_expr(s, local_dict={"n": n, **{str(v): v for v in syms.values()}},
                                 transformations=TR))
    except Exception:
        return None
    lo = min(syms)  # normalise so the largest index is a(n) (k >= 0 means a(n-k))
    rec = {}
    for k, v in syms.items():
        rec[k - lo] = sp.expand(e.coeff(v).subs(n, n + lo))
    if sp.expand(e - sum(e.coeff(v) * v for v in syms.values())) != 0:
        return None
    return rec


def terms_of(entry):
    return [int(t) for t in entry["terms"].split(",") if t.strip()]


def offset_of(seqfile):
    for line in seqfile.read_text(errors="replace").splitlines():
        if line.startswith("%O"):
            return int(line.split()[2].split(",")[0])
    return 0


def prove(entry, verbose=False):
    out = {"id": entry["id"], "name": entry["name"], "claim": entry["text"]}
    f = gf_from_name(entry["name"])
    rec = parse_recurrence(entry["text"])
    if f is None or rec is None:
        out["status"] = "unparsed"
        return out
    seqfile = ROOT / "data/raw/oeisdata/seq" / entry["id"][:4] / f"{entry['id']}.seq"
    off = offset_of(seqfile)
    terms = terms_of(entry)
    N = min(len(terms), 40)
    ser = sp.series(f, x, 0, off + N).removeO()
    coeffs = [sp.nsimplify(ser.coeff(x, off + i)) for i in range(N)]
    if coeffs != terms[:N]:
        # 'Expansion of' with offset 0 sometimes lists terms from a(0) regardless of %O.
        ser0 = sp.series(f, x, 0, N).removeO()
        if [ser0.coeff(x, i) for i in range(N)] == terms[:N]:
            off = 0
        else:
            out["status"] = "gf-mismatch"
            return out
    # a(m) = [x^m] f for all m (a(m) = 0 for m < 0); recurrence index n is the same m.
    theta = lambda g: sp.expand(x * sp.diff(g, x))
    G = 0
    for k, p in rec.items():
        poly = sp.Poly(p.subs(n, n + k), n)  # p_k(theta + k)
        term, power = 0, f
        for c in reversed(poly.all_coeffs()):
            term += c * power
            power = theta(power)
        G += x**k * term
    Gs = sp.simplify(sp.together(G))
    out["G"] = str(Gs)
    if verbose:
        print("f =", f, "\nrecurrence:", rec, "\nG =", Gs)
    if not (Gs.is_polynomial(x) or Gs == 0):
        Gs2 = sp.radsimp(sp.cancel(Gs))
        if not Gs2.is_polynomial(x):
            out["status"] = "G-not-polynomial"
            return out
        Gs = Gs2
    P = sp.Poly(sp.expand(Gs), x) if Gs != 0 else None
    degP = P.degree() if P is not None and not P.is_zero else -1
    # The recurrence fails exactly at the n where P has a nonzero coefficient.
    bad = [i for i in range(degP + 1) if P.coeff_monomial(x**i) != 0] if degP >= 0 else []
    K = max(rec)
    # Independent cross-check: apply the recurrence to the OEIS terms themselves.
    a = lambda m: terms[m - off] if m - off >= 0 else 0
    for m in range(off, off + len(terms)):
        resid = sum(p.subs(n, m) * a(m - k) for k, p in rec.items())
        expect = P.coeff_monomial(x**m) if P is not None and m <= degP else 0
        if resid != expect:
            out["status"] = f"crosscheck-failed-at-{m}"
            return out
    out["order"] = K
    out["fails_at_n"] = bad
    out["holds_for_n_ge"] = (max(bad) + 1) if bad else 0
    out["status"] = "proved" if all(b < K + off for b in bad) else "proved-with-exceptions"
    return out


def candidates():
    for line in open(ROOT / "data/conjectures.jsonl"):
        r = json.loads(line)
        if re.search(r"conjectur\w*:? *d-finite|d-finite.*conjectur", r["text"], re.I) \
                and not r["entry_mentions_proof"]:
            yield r


if __name__ == "__main__":
    def _alarm(*_): raise TimeoutError
    signal.signal(signal.SIGALRM, _alarm)
    want = set(sys.argv[1:])
    res = []
    for r in candidates():
        if want and r["id"] not in want:
            continue
        signal.alarm(90)  # nested radicals can make simplification run for hours
        try:
            o = prove(r, verbose=bool(want))
        except TimeoutError:
            o = {"id": r["id"], "status": "timeout"}
        except Exception as e:
            o = {"id": r["id"], "status": f"error: {type(e).__name__}"}
        signal.alarm(0)
        print(o["id"], o["status"], o.get("holds_for_n_ge", ""), flush=True)
        res.append(o)
    if not want:
        (PROJECT / "results").mkdir(exist_ok=True)
        with open(PROJECT / "results/dfinite.jsonl", "w") as fh:
            for o in res:
                fh.write(json.dumps(o) + "\n")
