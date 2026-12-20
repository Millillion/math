# Cyclotomic supercongruences

*Status: **proved in Lean** (`lean/CyclotomicSupercongruences/`, axioms propext, Classical.choice, Quot.sound only),
plus numerical verification (about 300,000 cases, no failures). The central trinomial special case is due to Pan & Sun; the general
statement appears to be new (see Prior work).*

**Paper:** [papers/cyclotomic-supercongruences.pdf](../../papers/cyclotomic-supercongruences.pdf)
(source: [paper/main.tex](paper/main.tex)).

## Where to find the proofs

Every result is machine-checked in Lean 4 with Mathlib (axioms: propext, Classical.choice, Quot.sound only).
Click a name to jump to its statement.

| Result | Lean theorem |
|---|---|
| Main theorem (a): [x^(pK)] F^(pN) ≡ [x^K] F^N mod p^(2r) | [`cyclo_jacobsthal`](lean/CyclotomicSupercongruences/Main.lean#L200) |
| Main theorem (b): p^r ∣ [x^n] F^(pN) when p ∤ n | [`cyclo_vanish`](lean/CyclotomicSupercongruences/Main.lean#L208) |
| Binomial lemma: C(pM, pJ) ≡ C(M, J) mod p^(2s+2) | [`choose_mul_sub`](lean/CyclotomicSupercongruences/BinomLemma.lean#L116) |
| A228960 Conjecture 2 (Bala, general cyclotomic f) | [`bala_conj2`](lean/CyclotomicSupercongruences/OEIS.lean#L59) |
| A228960 Conjecture 1 | [`A228960_supercong`](lean/CyclotomicSupercongruences/OEIS.lean#L101) |
| Σ_k T(n,k)^s for every s ≥ 2 | [`trinomPowSum_supercong`](lean/CyclotomicSupercongruences/OEIS.lean#L184) |
| A132303 (s = 3) | [`A132303_supercong`](lean/CyclotomicSupercongruences/OEIS.lean#L225) |
| A132304 (s = 4) | [`A132304_supercong`](lean/CyclotomicSupercongruences/OEIS.lean#L230) |
| A132305 (s = 5) | [`A132305_supercong`](lean/CyclotomicSupercongruences/OEIS.lean#L235) |

To check it yourself: `scripts/build.sh` at the repository root builds everything and prints the axioms used.

## Theorem

Let F(x) = ∏_d (1 − x^d)^(e_d), a finite product with integer exponents e_d (every product or ratio
of cyclotomic polynomials Φ_m with m > 1 has this form, since Φ_m(x) = ∏_{d|m} (1 − x^d)^μ(m/d)).
Write c(N, K) = [x^K] F(x)^N. Let p be an odd prime dividing none of the d with e_d ≠ 0, and let
r ≥ 1 with p^(r−1) | N. Then for every K ≥ 0

  (a) c(Np, Kp) ≡ c(N, K)   (mod p^(2r)),
  (b) c(Np, K) ≡ 0          (mod p^r)   if p ∤ K.

## Proof

Write C(a, b) = a(a−1)⋯(a−b+1)/b! for a ∈ ℤ, b ∈ ℕ (an integer). Expanding each factor binomially,

  c(M, K) = Σ_j ∏_d (−1)^(j_d) C(M e_d, j_d),

over tuples j = (j_d) of non-negative integers with Σ_d d·j_d = K.

**Fact 1.** For b ≥ 1, b·C(a, b) = a·C(a−1, b−1), so v_p(C(a, b)) ≥ v_p(a) − v_p(b).

**Lemma (elementary Jacobsthal).** For an odd prime p, M ∈ ℤ and J ∈ ℕ,

  C(pM, pJ) ≡ C(M, J)   (mod p^(2 v_p(M) + 2)).

*Proof.* Let S = {1 ≤ k < pJ : p ∤ k} and D = ∏_{k∈S} k, a p-adic unit. Splitting
(pJ)! and ∏_{k<pJ} (pM − k) into the factors with p | k and those without, and noting |S| is even,

  D · C(pM, pJ) = C(M, J) · ∏_{k∈S} (k − pM).

Modulo y² with y = pM the product is D − y·E, where E = D·Σ_{k∈S} 1/k (a p-adic integer). Pairing k
with pJ − k gives 2·Σ_{k∈S} 1/k = pJ·Σ_{k∈S} 1/(k(pJ − k)), so v_p(E) ≥ 1 + v_p(J). Hence
D·(C(pM, pJ) − C(M, J)) = C(M, J)·(−yE + y²R) with R a p-adic integer, and by Fact 1
v_p(C(M, J)·y·E) ≥ (v_p(M) − v_p(J)) + (v_p(M) + 1) + (1 + v_p(J)) = 2v_p(M) + 2, while
v_p(y²) = 2v_p(M) + 2. (J = 0 or M = 0 is trivial.) ∎

(Jacobsthal's classical theorem gives more for p ≥ 5, but this weaker form is all that is needed,
and it holds for p = 3 too.)

**(b).** If p ∤ K, every tuple j has some j_d with p ∤ j_d. By Fact 1 that factor has valuation
≥ v_p(Np e_d) ≥ r, so every term, and c(Np, K), is ≡ 0 mod p^r.

**(a).** Split the tuples for c(Np, Kp).

*Some p ∤ j_d.* Since Σ d·j_d = Kp ≡ 0 (mod p) and p ∤ d, at least two indices have p ∤ j_d (one alone
would make Σ d·j_d ≢ 0). Each such factor has valuation ≥ r by Fact 1, so the term is ≡ 0 mod p^(2r).

*All p | j_d.* These are j = p·j′ for the tuples j′ of c(N, K), with the same signs (p odd). By the
Lemma with M = N e_d, each factor satisfies C(Np e_d, p j′_d) ≡ C(N e_d, j′_d) mod p^(2(r−1)+2) = p^(2r).
A product of integers congruent factor by factor is congruent, so the terms agree mod p^(2r). ∎

## Consequences for open OEIS conjectures (all due to Peter Bala)

For odd p not dividing any d (for F involving 1+x+x² this means p ≥ 5; otherwise p = 3 may be allowed):

- **Sums of powers.** For s ≥ 2, a_s(n) = Σ_K c(n, K)^s satisfies a_s(n p^r) ≡ a_s(n p^(r−1)) (mod p^(2r)).
  Proof: in a_s(np^r), terms with p ∤ K are ≡ 0 mod p^(sr) by (b); the rest pair with the terms of
  a_s(np^(r−1)) and x^s − y^s is divisible by x − y, which is ≡ 0 mod p^(2r) by (a).
  This settles **A132303, A132304, A132305** (cubes, 4th and 5th powers of trinomial coefficients) and every
  higher power. (s = 2 is A082758, already known via Pan and Sun.)
- **Diagonal coefficients.** a(n) = c(mn, kn) satisfies a(n p^r) ≡ a(n p^(r−1)) (mod p^(2r)), by (a) with
  N = mn p^(r−1), K = kn p^(r−1). This settles **A228960** (F = 1+x+x³+x⁴ = (1+x)(1+x³), Conjecture 1) and its
  Conjecture 2 for every ratio of products of cyclotomic polynomials, with the excluded primes being 2 and
  those dividing a cyclotomic index. It also settles **A240688** (F = (1+x+x²+x³)/(1−x²)) and re-proves
  **A246437** (a(n) = ((−1)^n + central trinomial coefficient)/2), whose congruence already follows from Pan–Sun.

## Prior work (literature check, 2026-12-16)

- **Already known: the central trinomial case.** Pan & Sun, "Supercongruences for central trinomial
  coefficients", arXiv:2012.05121 (Front. Comb. Number Theory 2 (2026)). It proves
  (T_{pn} − T_n)/(pn)² ∈ ℤ_p for p > 3. That is the case F = 1+x+x², K = N, with a stronger modulus.
  It also covers A002426, A082758 (s = 2) and A168597, and so A246437, which is a combination of
  central trinomials.
- **Closest analogue.** Straub, Algebra & Number Theory 8 (2014), Lemma 5.3, arXiv:1401.0854. Same
  "c(p^r n, pk) ≡ c(p^{r−1} n, k) mod p^{2r}" shape, but for a multinomial family.
- **General theory.** Beukers–Vlasenko, Dwork crystals III (arXiv:2105.14841), covers mod p^s;
  p^{2s} is known only in special cases.
- **Not found anywhere: the general statement (a) for all K and all cyclotomic products, part (b),
  power sums with s ≥ 3 (A132303–A132305), and A228960 and A240688.** OEIS lists these only as Bala's
  open conjectures. Assessment: apparently new, moderate–high confidence.

## Evidence

`scripts/test_theorem.py` checks (a) and (b) for nine choices of F (Φ3, Φ5, Φ6, Φ7, Φ12, products and
quotients, negative exponents), primes 5–19, all N with Np ≤ 400 and all K: no failures.
`projects/supercongruence-survey/scripts/supercong.py` checks the OEIS sequences themselves. Control runs with p dividing some d fail, as the
theorem predicts.

## Lean formalization

| Statement | Lean name | File |
|---|---|---|
| C(pM, pJ) ≡ C(M, J) mod p^(2s+2) when p^s ∣ M | `choose_mul_sub` | `BinomLemma.lean` |
| Theorem (a) | `cyclo_jacobsthal` | `Main.lean` |
| Theorem (b) | `cyclo_vanish` | `Main.lean` |
| A228960 Conjecture 2 (general cyclotomic f, any k, m) | `bala_conj2` | `OEIS.lean` |
| A228960 Conjecture 1 | `A228960_supercong` | `OEIS.lean` |
| Σ_k T(n,k)^s, every s ≥ 2 | `trinomPowSum_supercong` | `OEIS.lean` |
| A132303 / A132304 / A132305 | `A132303_supercong`, … | `OEIS.lean` |

The Lean proof is organized around *good pairs*: (A, B) is good when [x^(pK)]A ≡ [x^K]B mod p^(2r) and
p^r ∣ [x^n]A for p ∤ n. Good pairs are closed under multiplication, and each factor
((1−x^d)^(pM), (1−x^d)^M) is good by the binomial lemma, so no sums over tuples are needed.
`(1 − x^d)^a` is `S d a`, shown equal to `expand d (rescale (−1) (binomialSeries ℤ a))`.

A240688 and A246437 are not formalized: their OEIS definitions are generating functions, and the
identification with [x^n] F^n is quoted from OEIS, not proved here.
