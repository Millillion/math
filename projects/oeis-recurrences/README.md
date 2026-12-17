# OEIS recurrences: conjectured recurrences proved mechanically

## The kind of claim

Many OEIS entries say something like this (from A105696, "Expansion of (1-x)/sqrt((1-3x)/(1+x))"):

> Conjecture D-finite with recurrence: n\*a(n) + (-3n+2)\*a(n-1) + (-n+2)\*a(n-2) + 3(n-4)\*a(n-3) = 0.

A recurrence like this is usually found by a computer *guessing*: it takes the first few hundred terms and
searches for polynomial coefficients that fit them all. Fitting a few hundred terms is strong evidence but not
a proof, so the entry says "conjecture". There are 207 such entries.

## Why some of them are easy to prove

The terms a(0), a(1), a(2), … can be packed into one function, the **generating function**

  f(x) = a(0) + a(1)x + a(2)x² + …

and for many entries f(x) is known exactly; for A105696 it is the formula in the name. Then:

- Shifting the index (a(n-1) instead of a(n)) is the same as multiplying f by x.
- Multiplying a(n) by n is the same as applying θ = x·d/dx to f, because θ(xⁿ) = n·xⁿ.

So the left side of the recurrence, as a sequence in n, has generating function

  G(x) = Σₖ xᵏ · pₖ(θ + k) f(x).

The recurrence holds for every n ≥ n₀ exactly when G(x) is a polynomial of degree below n₀. With the exact
formula for f, a computer algebra system computes G(x) by ordinary differentiation and simplification. That is
a proof, not a check of finitely many terms.

For A105696 the result is G(x) = 0, so the recurrence holds for every n.

## Safety checks in `scripts/dfinite.py`

1. The series of the parsed formula must reproduce the terms in the entry, so a misread name can't "prove"
   anything.
2. The recurrence is also applied directly to the entry's terms, and the result must match G(x) coefficient
   by coefficient.
3. Entries whose formula refers to other functions (like c(x) for the Catalan generating function) are skipped
   for now rather than guessed at.
