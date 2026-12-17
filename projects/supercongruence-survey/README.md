# Supercongruence survey

Numerical testing of OEIS conjectures of the form a(n p^r) ≡ a(n p^(r−1)) (mod p^(2r) or p^(3r)), mostly
posed by Peter Bala. The point is to find which ones are true, how sharp they are, and which share a
structure that one theorem could settle.

**Status:** all 15 claims tested hold, and every one is sharp: the stated exponent is attained, so none can be
strengthened as stated. Full output in [results/supercong.log](results/supercong.log).

| Entries | Modulus | Status |
|---|---|---|
| A132303, A132304, A132305, A228960 | p^(2r) | **proved**, see [cyclotomic-supercongruences](../cyclotomic-supercongruences/) |
| A240688, A246437 | p^(2r) | follow from the same theorem via descriptions given in OEIS (not formalized); A246437 also from Pan–Sun |
| A008485, A008705 | a(p) mod p² | proved on paper for a(p) (log lemma below); not formalized |
| A008705 | a(2p) mod p² | open |
| A255672 | p^(2r) | open: infinite product, outside the cyclotomic theorem |
| A177316, A098274, A172434, A091527 | p^(3r) | open: binomial-type, need Jacobsthal-strength arguments |

**Log lemma (on paper).** For F ∈ 1 + xℤ[[x]] and odd p, [x^p] F^p ≡ p·[x^p] log F (mod p²). It gives
A008485: a(p) ≡ σ(p) = p + 1 and A008705: a(p) ≡ −(p + 1) (mod p²).

## Running

```bash
python3 projects/supercongruence-survey/scripts/supercong.py            # all claims
python3 projects/supercongruence-survey/scripts/supercong.py A228960    # one entry
```

Sequences are computed from their OEIS definitions inside the script; no OEIS data is needed.
