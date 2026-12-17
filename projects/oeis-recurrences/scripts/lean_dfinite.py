"""Write a Lean proof for each D-finite recurrence that scripts/dfinite.py proved.

Python only *finds* the proof; Lean checks it.

Statement. The OEIS gives f as a formula with square roots. Each square root sqrt(B) becomes a power
series s with  s^2 * den(B) = num(B)  and a fixed constant term (the principal branch), and f becomes
f * den(f) = num(f). These hypotheses say exactly "f is the expansion of the formula in the entry's
name"; each of them determines its series uniquely. The theorem: the coefficients of any such f obey
the conjectured recurrence for every n from the first n where it is true.

Proof. With theta = X d/dX, the recurrence  sum_k p_k(n) a(n-k) = 0  is the coefficient of x^n in
G = sum_k X^k p_k(theta + k) f, so it is enough that G equals a polynomial P of low degree. Writing
the hypotheses and their theta-derivatives as E_i = 0, pseudo-division finds a polynomial identity
    M * (G - P) = sum_i A_i * E_i
with M a product of factors that are visibly nonzero (X, or a nonzero constant term). Lean checks the
identity with `linear_combination`, cancels M, and reads off coefficient n.

Usage: python3 projects/oeis-recurrences/scripts/lean_dfinite.py [ids]   -> lean/OeisRecurrences/<id>.lean
"""
import json, pathlib, sys
import sympy as sp

sys.path.insert(0, str(pathlib.Path(__file__).parent))
import dfinite as D

ROOT = D.ROOT
x, n = D.x, D.n
OUTDIR = D.PROJECT / "lean/OeisRecurrences"
RAD_NAMES = ["s", "t", "u", "v"]

THETA = ("map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, "
         "Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add")
COEFF = ("map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', "
         "coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, "
         "sub_zero, zero_sub, neg_zero")


def nested(j, base):
    s = base
    for i in range(j):
        s = f"θ {s}" if i == 0 else f"θ ({s})"
    return s


def lean_poly(expr, atoms):
    """Polynomial with integer coefficients -> Lean text. atoms: list of (sympy symbol, lean text)."""
    gens = [a for a, _ in atoms]
    P = sp.Poly(sp.expand(expr), *gens)
    if P.is_zero:
        return "0"
    out = []
    for mon, c in sorted(P.terms(), reverse=True):
        c = sp.Rational(c)
        assert c.q == 1, f"non-integer coefficient {c}"
        parts = [txt if e == 1 else f"{txt} ^ {e}" for (sym, txt), e in zip(atoms, mon) if e]
        body = " * ".join(parts)
        a = abs(c)
        term = body if (a == 1 and body) else (f"{a} * {body}" if body else f"{a}")
        out.append(("- " if c < 0 else "+ ") + term)
    s = " ".join(out)
    return s[2:] if s.startswith("+ ") else "-" + s[2:]


def nat_poly(p):
    return f"({sp.sstr(sp.expand(p)).replace('**', '^').replace('n', '(n : ℚ)')})"


def lean_rat(c):
    c = sp.Rational(c)
    return str(c.p) if c.q == 1 else f"({c.p} / {c.q})"


def integer_pair(a, b):
    """Scale a = b to integer coefficients."""
    gens = sorted((a - b).free_symbols | {x}, key=str)
    m = sp.lcm([sp.fraction(sp.Rational(c))[1] for e in (a, b) for c in sp.Poly(sp.expand(e), *gens).coeffs()] or [1])
    return sp.expand(a * m), sp.expand(b * m)


SYMS = []


def build(entry_id):
    global SYMS
    row = next(json.loads(l) for l in open(ROOT / "data/conjectures.jsonl")
               if json.loads(l)["id"] == entry_id and "recurrence" in json.loads(l)["text"])
    res = D.prove(row)
    assert res["status"].startswith("proved"), res
    f = D.gf_from_name(row["name"])
    rec = D.parse_recurrence(row["text"])
    K = max(rec)

    # 1. square roots, innermost first
    rads = []  # (symbol, substituted base, original base)

    def sym_for(base_sub, base_orig):
        for s_, b, _ in rads:
            if sp.simplify(b - base_sub) == 0:
                return s_
        s_ = sp.Symbol(RAD_NAMES[len(rads)])
        rads.append((s_, base_sub, base_orig))
        return s_

    def sub(e):
        if e.is_Atom:
            return e
        args = [sub(a) for a in e.args]
        if e.is_Pow and e.exp.is_Rational and e.exp.q == 2:
            return sym_for(args[0], e.base) ** e.exp.p
        return e.func(*args)

    f_sub = sub(f)
    SYMS = [s_ for s_, _, _ in rads]
    r0 = {}
    hyps = []
    for s_, b, b0 in rads:
        c = sp.series(b0, x, 0, 2).removeO().coeff(x, 0)
        root = sp.sqrt(c)
        assert root.is_Rational and root != 0, f"{entry_id}: radicand {b0} has constant term {c}"
        r0[s_] = root
        num, den = sp.fraction(sp.together(b))
        L, R = integer_pair(s_**2 * den, num)
        hyps.append((s_, L, R, b0))
    fn, fd = sp.fraction(sp.together(f_sub))
    FL, FR = integer_pair(sp.Symbol("f") * fd, fn)
    ser = sp.series(f, x, 0, 30).removeO()

    # 2. atoms
    r = max(sp.Poly(p, n).degree() for p in rec.values())
    satoms = {s_: sp.symbols(f"{s_}0:{r + 1}") for s_ in SYMS}
    fat = sp.symbols(f"f0:{r + 1}")
    to_atoms = {s_: satoms[s_][0] for s_ in SYMS}
    to_atoms[sp.Symbol("f")] = fat[0]
    all_atoms = [(x, "X")] + [(satoms[s_][j], nested(j, str(s_))) for s_ in SYMS for j in range(r + 1)] + \
                [(fat[j], nested(j, "f")) for j in range(r + 1)]

    def theta(e):
        out = x * sp.diff(e, x)
        for s_ in SYMS:
            out += sum(sp.diff(e, satoms[s_][j]) * satoms[s_][j + 1] for j in range(r))
        out += sum(sp.diff(e, fat[j]) * fat[j + 1] for j in range(r))
        return sp.expand(out)

    eqs = {}  # name -> (expr, atom it eliminates)
    # If the formula's denominator vanishes at 0, multiply through by its conjugate so that f's
    # coefficient becomes a polynomial in X alone (Lean derives this equation from hf and hs).
    fsym = sp.Symbol("f")
    ef0_combo = None
    F0 = sp.expand(FL - FR)
    lcf = sp.expand(sp.diff(F0, fsym))
    if lcf.subs({x: 0, **r0}) == 0:
        assert len(hyps) == 1, f"{entry_id}: denominator vanishes at 0 with nested radicals"
        s_, L, R, _ = hyps[0]
        Rs = sp.expand(L - R)
        dB = sp.LC(sp.Poly(Rs, s_))
        q, rem = sp.pdiv(lcf, Rs, s_)
        e_ = sp.degree(lcf, s_) - 2 + 1 if sp.degree(lcf, s_) >= 2 else 0
        if e_ <= 0:
            q, rem = sp.Integer(0), lcf
        a_, b_ = rem.coeff(s_, 0), rem.coeff(s_, 1)
        U = sp.expand(dB ** (max(e_, 0) + 1) * (a_ - b_ * s_))
        W = sp.expand(sp.Poly(sp.expand(U * lcf), s_).rem(sp.Poly(Rs, s_)).as_expr()) if False else None
        # f * (U*lcf) - U*fn, then remove the s-dependence of U*lcf using Rs
        Ulc = sp.expand(U * lcf)
        Cq, Wr = sp.div(sp.Poly(Ulc, s_), sp.Poly(Rs, s_))
        Wr = sp.expand(Wr.as_expr())
        assert s_ not in Wr.free_symbols, f"{entry_id}: conjugate did not clear the radical: {Wr}"
        newF = sp.expand(fsym * Wr - (U * (fsym * lcf - F0)))  # = f*W - U*num
        C, rr = sp.div(sp.expand(newF - U * F0), Rs, s_)
        assert sp.expand(rr) == 0
        F0 = newF
        ef0_combo = (U, sp.expand(C), s_)
    e = sp.expand(F0.subs(to_atoms))
    for k in range(r + 1):
        eqs[f"ef{k}"] = (e, fat[k])
        e = theta(e)
    for s_, L, R, _ in hyps:
        e = sp.expand((L - R).subs(to_atoms))
        for k in range(r + 1):
            eqs[f"e{s_}{k}"] = (e, satoms[s_][k])
            e = theta(e)

    G = sum(x**k * sum(cf * fat[j] for (j,), cf in sp.Poly(sp.expand(p.subs(n, n + k)), n).terms())
            for k, p in rec.items())
    P = sp.expand(sp.sympify(res["G"], locals={"x": x}))
    H = sp.expand(G - P)

    # 3. pseudo-division: f-derivatives top down, then each radical from the outermost in
    order = [f"ef{k}" for k in range(r, -1, -1)]
    for s_ in reversed(SYMS):
        order += [f"e{s_}{k}" for k in range(r, -1, -1)]
    A = {k: sp.Integer(0) for k in eqs}
    M = sp.Integer(1)
    R = H
    for name in order:
        E, atom = eqs[name]
        dR, dE = sp.degree(R, atom), sp.degree(E, atom)
        if dR < dE or dE <= 0:
            continue
        q, rem = sp.pdiv(R, E, atom)
        mult = sp.expand(sp.LC(sp.Poly(E, atom)) ** (dR - dE + 1))
        A = {k: sp.expand(v * mult) for k, v in A.items()}
        A[name] = sp.expand(q)
        M = sp.expand(M * mult)
        R = sp.expand(rem)
    assert R == 0, f"{entry_id}: nonzero remainder {R}"
    assert sp.expand(M * H - sum(A[k] * eqs[k][0] for k in eqs)) == 0
    return dict(ef0_combo=ef0_combo, id=entry_id, row=row, res=res, rec=rec, K=K, r=r, hyps=hyps, r0=r0, FL=FL, FR=FR,
                G=G, P=P, eqs=eqs, A=A, M=M, all_atoms=all_atoms, satoms=satoms, fat=fat, ser=ser,
                to_atoms=to_atoms)


def lean_G(d):
    groups = []
    for k, p in sorted(d["rec"].items()):
        inner = lean_poly(sum(cf * d["fat"][j] for (j,), cf in sp.Poly(sp.expand(p.subs(n, n + k)), n).terms()),
                          [(d["fat"][j], nested(j, "f")) for j in range(d["r"] + 1)])
        groups.append(f"X ^ {k} * ({inner})")
    return " + ".join(groups)


def lean_file(d):
    at = d["all_atoms"]
    base_atoms = [(x, "X")] + [(s_, str(s_)) for s_ in d["r0"]] + [(sp.Symbol("f"), "f")]
    n0 = max(d["K"], d["res"]["holds_for_n_ge"])
    lhs = " + ".join(f"{nat_poly(p)} * coeff (n - {k}) f" if k else f"{nat_poly(p)} * coeff n f"
                     for k, p in sorted(d["rec"].items()))
    # hypotheses
    binders, doc_rads, h0names = [], [], []
    for s_, L, R, b0 in d["hyps"]:
        binders.append(f"({s_} : ℚ⟦X⟧) (h{s_} : {lean_poly(L, base_atoms)} = {lean_poly(R, base_atoms)})"
                       f" (h{s_}0 : constantCoeff {s_} = {lean_rat(d['r0'][s_])})")
        doc_rads.append(f"  {s_} = sqrt({sp.sstr(b0).replace('**', '^')}), the branch with {s_}(0) = {d['r0'][s_]}")
        h0names.append(f"h{s_}0")
    binders.append(f"(f : ℚ⟦X⟧) (hf : {lean_poly(d['FL'], base_atoms)} = {lean_poly(d['FR'], base_atoms)})")
    # equations
    lines = []
    for name, (E, atom) in d["eqs"].items():
        k = int(name[-1])
        src = "hf" if name.startswith("ef") else f"h{name[1:-1]}"
        if k == 0 and name == "ef0" and d["ef0_combo"]:
            U, C, s_ = d["ef0_combo"]
            lines.append(f"  have {name} : {lean_poly(E, at)} = 0 := by linear_combination "
                         f"({lean_poly(U, base_atoms)}) * hf + ({lean_poly(C, base_atoms)}) * h{s_}")
        elif k == 0:
            lines.append(f"  have {name} : {lean_poly(E, at)} = 0 := by linear_combination {src}")
        else:
            lines.append(f"  have {name} : {lean_poly(E, at)} = 0 := by\n    have h := congrArg θ {name[:-1]}{k - 1}\n"
                         f"    simp only [{THETA}] at h\n    linear_combination h")
    # M as a product of visibly nonzero factors
    xs = [x] + [d["satoms"][s_][0] for s_ in d["r0"]]
    const, facs = sp.factor_list(d["M"], *xs) if d["M"] != 1 else (1, [])
    Mparts, proofs = [], []
    if const != 1:
        Mparts.append(f"({lean_rat(const)})")
        proofs.append("(ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat]))")
    for F, m in facs:
        Ftxt = lean_poly(F, [(a, t) for a, t in at if a in F.free_symbols or a == x])
        Mparts.append(f"({Ftxt}) ^ {m}")
        if F == x:
            proofs.append(f"(pow_ne_zero _ X_ne_zero)")
        else:
            c0 = F.subs({x: 0, **{d["satoms"][s_][0]: d["r0"][s_] for s_ in d["r0"]}})
            assert c0 != 0, f"{d['id']}: factor {F} vanishes at 0"
            proofs.append(f"(pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [{', '.join(h0names)}, constantCoeff_ofNat])))")
    Mtxt = " * ".join(Mparts) or "1"
    pf = proofs[0] if proofs else "one_ne_zero"
    for q in proofs[1:]:
        pf = f"(mul_ne_zero {pf} {q})"
    Gtxt, Ptxt = lean_G(d), lean_poly(d["P"], [(x, "X")])
    combo = " + ".join(f"({lean_poly(v, at)}) * {k}" for k, v in d["A"].items() if v != 0)
    name = d["row"]["name"]
    return f"""import OeisRecurrences.Basic

/-!
# {d['id']}: {name}

OEIS conjecture: {d['row']['text']}

The generating function is written with
{chr(10).join(doc_rads)}
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ {n0};
it fails at n ∈ {d['res']['fails_at_n']}. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem {d["id"]}_recurrence {' '.join(binders)}
    (n : ℕ) (hn : {n0} ≤ n) :
    {lhs} = 0 := by
{chr(10).join(lines)}
  have hM : {Mtxt} ≠ 0 := {pf}
  have key : {Gtxt} = {Ptxt} := by
    have h : ({Mtxt}) * (({Gtxt}) - ({Ptxt})) = 0 := by
      linear_combination {combo}
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + {n0} := ⟨n - {n0}, by omega⟩
  have hc := congrArg (coeff (m + {n0})) key
  simp (disch := omega) only [{COEFF}] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
"""


if __name__ == "__main__":
    ids = sys.argv[1:]
    OUTDIR.mkdir(parents=True, exist_ok=True)
    for i in ids:
        try:
            d = build(i)
        except AssertionError as e:
            print(i, "FAILED:", e, flush=True)
            continue
        (OUTDIR / f"{i}.lean").write_text(lean_file(d))
        print(i, "radicals:", [str(h[3]) for h in d["hyps"]], "M:", sp.factor(d["M"]), flush=True)
