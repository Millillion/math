# math

Searching public math data for things nobody has proved or noticed yet, and proving them.

Everything here is CC0 (public domain). The OEIS data it reads is **not** included; it is licensed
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
- `notes/`: how each method works.
