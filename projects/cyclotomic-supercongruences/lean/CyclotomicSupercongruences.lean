import CyclotomicSupercongruences.Proof.Theorem

/-!
# Supercongruences for coefficients of powers of cyclotomic products

The theorem proved in this project, stated with standard Mathlib objects only. The proof is in
`CyclotomicSupercongruences/Proof/`; consequences for OEIS conjectures are in
`CyclotomicSupercongruences/OEIS.lean`.

`F` is a power series with integer coefficients equal to
`∏_{d ∈ D} (1 - x^d)^(a d) / ∏_{d ∈ D} (1 - x^d)^(b d)`, written without division as
`F * ∏ (1 - x^d)^(b d) = ∏ (1 - x^d)^(a d)`. Every product or quotient of cyclotomic polynomials
has this form up to sign.
-/

open PowerSeries Finset

/-- Let `p` be an odd prime, `r ≥ 1`, and `N` a natural number divisible by `p^(r-1)`. Let `F` be
a ratio of products of `1 - x^d` over a finite set `D`, with no `d` divisible by `p`. Then
* `[x^(pK)] F^(pN) ≡ [x^K] F^N (mod p^(2r))` for every `K`, and
* `p^r` divides `[x^n] F^(pN)` for every `n` not divisible by `p`. -/
theorem cyclotomic_supercongruence {p r N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (hN : p ^ (r - 1) ∣ N) (D : Finset ℕ) (hD : ∀ d ∈ D, ¬ p ∣ d)
    (a b : ℕ → ℕ) (F : PowerSeries ℤ)
    (hF : F * ∏ d ∈ D, (1 - X ^ d) ^ b d = ∏ d ∈ D, (1 - X ^ d) ^ a d) :
    (∀ K, coeff (p * K) (F ^ (p * N)) ≡ coeff K (F ^ N) [ZMOD (p : ℤ) ^ (2 * r)]) ∧
    (∀ n, ¬ p ∣ n → (p : ℤ) ^ r ∣ coeff n (F ^ (p * N))) :=
  CyclotomicSupercongruences.cyclotomic_supercongruence_proof hp hp2 hr hN D hD a b F hF
