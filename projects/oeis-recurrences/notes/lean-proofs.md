# 2. The same 15 results, checked by Lean

Lean is now the judge: a result counts as proved here only when Lean accepts it. Python is still used to
*find* proofs, because searching and heavy algebra are what it's good at, but nothing Python says is trusted.

## What each theorem says

Take A190788, "Expansion of ((x-1)·sqrt(1-4x²)) / ((x-1)·sqrt(1-4x²) + x)". The Lean theorem
(`lean/OeisRecurrences/A190788.lean`) reads, in words:

> Let s be a power series with s² = 1 − 4x² and s(0) = 1, and let f be a power series with
> f · ((x−1)·s + x) = (x−1)·s. Then for every n ≥ 8, the coefficients a(n) of f satisfy
> (−n+1)·a(n) + (3n−5)·a(n−1) + … + 16(n−6)·a(n−7) = 0.

The hypotheses are the OEIS formula written without the symbol sqrt: "s is the square root of 1 − 4x² that
starts with 1" and "f is that fraction". Each of them has exactly one power series solving it, so the theorem
is about exactly the sequence in the OEIS entry. The range "n ≥ 8" is the exact range where the recurrence is
true; it is false at n = 7, which the OEIS entry doesn't mention.

## How the proof works

1. **θ = x·d/dx.** Applying θ to a power series multiplies its n-th coefficient by n
   (`coeff_θ` in `lean/OeisRecurrences/Basic.lean`). So "n·a(n)" in a recurrence becomes "θ f" in the world of
   power series, and "a(n−1)" becomes "x·f".
2. **The recurrence as one equation.** The whole left side of the recurrence, for all n at once, is one power
   series G built from f, θf, θ²f and powers of x. The claim becomes: G equals a small polynomial P (whose
   terms are exactly the n where the recurrence fails).
3. **The certificate.** Apply θ to the hypotheses to get more equations that are also zero. Python finds
   polynomials A₀, A₁, … with
   M · (G − P) = A₀·(hypothesis₀) + A₁·(hypothesis₁) + …
   where M is a product of things that are clearly not zero. Lean's `linear_combination` tactic checks this
   identity by expanding both sides; it's pure algebra, no trust in Python needed.
4. **Cancel M.** Power series over ℚ have no zero divisors, so M · (G − P) = 0 and M ≠ 0 give G = P.
5. **Read off coefficient n.** Taking the n-th coefficient of G = P gives the recurrence.

## What is and isn't checked

- Checked by Lean: every step above. `lean/Audit.lean` prints the axioms each theorem uses. They are only
  Lean's three standard axioms (propext, Classical.choice, Quot.sound), and nothing uses `sorry`.
- Not checked by Lean: that a power series solving the hypotheses *exists* (it does; e.g. sqrt(1 − 4x²) has a
  well-known series), and that the hypotheses match the OEIS formula (compare by eye with the entry's
  name; the file's comment quotes it). If no such series existed the theorem would be true but empty.

## Reproduce

```bash
python3 projects/oeis-recurrences/scripts/lean_dfinite.py A190788   # writes lean/OeisRecurrences/A190788.lean
lake build OeisRecurrences.A190788
lake env lean Audit.lean                   # axioms used by every theorem
```
