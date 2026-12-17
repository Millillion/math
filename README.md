# math

Searching public math data for things nobody has proved or noticed yet, and proving them.

## Results so far

- **A new supercongruence theorem for powers of cyclotomic polynomials, proved in Lean.** For
  F = ∏ (1 − x^d)^(e_d) (any product or ratio of cyclotomic polynomials), any odd prime p dividing no d,
  and p^(r−1) | N: [x^(pK)] F^(pN) ≡ [x^K] F^N (mod p^(2r)). This settles open conjectures of Peter Bala
  in OEIS A228960 (Conjectures 1 and 2) and A132303, A132304, A132305 (sums of cubes, 4th and 5th powers
  of trinomial coefficients; in fact every power s ≥ 2). The special case of central trinomial
  coefficients is due to Pan and Sun; the general statement appears to be new.
  See [notes/03-cyclotomic-supercongruences.md](notes/03-cyclotomic-supercongruences.md).
- **15 conjectured OEIS recurrences proved in Lean** ([notes/01-dfinite.md](notes/01-dfinite.md),
  [results/dfinite-summary.md](results/dfinite-summary.md)).

This work was commissioned by Jordan Last and done essentially entirely by Claude (Anthropic), an AI system,
with little human oversight; correctness rests on the Lean proofs. Everything here is CC0 (public domain). The OEIS data it reads is **not** included; it is licensed
CC BY-SA 4.0 by the OEIS Foundation and is downloaded into `data/raw/` (ignored by git).

## The loop

1. **Mine.** Pull every claim marked "conjecture" out of the OEIS (402,872 sequences, 21,462 of them
   with at least one conjecture).
2. **Sort.** Group the claims by kind. Some kinds can be settled mechanically; others need a real idea.
3. **Prove.** Settle the mechanical kinds in bulk with exact computer algebra, and take the best
   remaining ones one at a time, eventually as Lean proofs.
4. **Report.** Send proofs (and any counterexamples) back to the OEIS as edits.

## Getting the data

```bash
mkdir -p data/raw && cd data/raw
curl -O https://oeis.org/stripped.gz -O https://oeis.org/names.gz
git clone --depth 1 https://github.com/oeis/oeisdata.git   # full entries, about 3 GB
cd ../.. && python3 tools/extract_conjectures.py            # -> data/conjectures.jsonl
```

## What's here

- `tools/extract_conjectures.py`: finds every conjecture line in the OEIS entries.
- `tools/dfinite.py`: proves conjectured recurrences for sequences whose generating function is known
  in closed form (see [notes/01-dfinite.md](notes/01-dfinite.md)).
- `tools/lean_dfinite.py`: turns each of those proofs into a Lean theorem with a checkable certificate.
- `lean/`: the Lean 4 + Mathlib project. A result counts as proved only when it builds here.
- `tools/supercong.py`, `tools/cyclo_jacobsthal.py`: numerical tests of supercongruence conjectures.
- `results/`: what each tool proved, refuted or could not handle.
- `paper/`: write-up of the cyclotomic supercongruence theorem.
- `oeis/`: drafted OEIS comments recording these proofs.
- `notes/`: how each method works.
