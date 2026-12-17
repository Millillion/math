# 3. A Jacobsthal congruence for powers of cyclotomic polynomials

*Status: proof on paper (below) and numerical verification (about 300,000 cases, no failures).
Lean formalization in progress. The central trinomial special case is due to Pan & Sun; the general
statement appears to be new (see Prior work).*

## Theorem

Let F(x) = ∏_d (1 − x^d)^(e_d), a finite product with integer exponents e_d (every product or ratio
of cyclotomic polynomials Φ_m with m > 1 has this form, since Φ_m(x) = ∏_{d|m} (1 − x^d)^μ(m/d)).
Write c(N, K) = [x^K] F(x)^N. Let p ≥ 5 be a prime dividing none of the d with e_d ≠ 0, and let
r ≥ 1 with p^(r−1) | N. Then for every K ≥ 0

  (a) c(Np, Kp) ≡ c(N, K)   (mod p^(2r)),
  (b) c(Np, K) ≡ 0          (mod p^r)   if p ∤ K.

## Proof

Expanding each factor binomially,

  c(M, K) = Σ_j ∏_d (−1)^(j_d) C(M e_d, j_d),

over tuples j = (j_d) of non-negative integers with Σ_d d·j_d = K, where C(a, b) is the generalized
binomial coefficient a(a−1)⋯(a−b+1)/b!. Two facts about C:

1. **Kummer-type bound.** For b ≥ 1, C(a, b) = (a/b)·C(a−1, b−1), so v_p(C(a, b)) ≥ v_p(a) − v_p(b).
2. **Jacobsthal.** For p ≥ 5 and integers a, b ≥ 0,
   C(pa, pb) = C(a, b)·(1 + O(p^(3 + v_p(a) + v_p(b))))
   (Jacobsthal 1952; for a ≥ 0 it is the classical statement; for a = −m < 0 it follows from the
   identity C(−mp, bp)/C(−m, b) = C((m+b)p, bp)/C(m+b, b), valid for odd p, whose right side is the
   classical case with v_p(m+b) + v_p(b) + v_p(m) ≥ v_p(a) + v_p(b)).

**(b).** If p ∤ K, every tuple j has some j_d with p ∤ j_d. By fact 1 that factor has valuation
≥ v_p(Np e_d) ≥ r, so every term, and c(Np, K), is ≡ 0 mod p^r.

**(a).** Split the tuples for c(Np, Kp) by u = min_d v_p(j_d) over the j_d ≠ 0.

*Tuples with u = 0.* Because Σ d·j_d = Kp ≡ 0 (mod p) and p ∤ d, the indices with p ∤ j_d cannot be
alone: there are at least two. Each of those factors has valuation ≥ r (fact 1), so the term is
≡ 0 mod p^(2r).

*Tuples with u ≥ 1.* These are exactly j = p·j′ for the tuples j′ of c(N, K), and the signs agree
((−1)^(p j′) = (−1)^(j′) for odd p). Write the two terms as products ∏_d P_d and ∏_d Q_d with
P_d = C(Np e_d, p j′_d) and Q_d = C(N e_d, j′_d). Telescoping,

  ∏P − ∏Q = Σ_d (P_1⋯P_{d−1})(P_d − Q_d)(Q_{d+1}⋯),

and v_p(P_i) = v_p(Q_i) up to the Jacobsthal factor, so each summand has valuation at least
V + 3 + v_p(N e_d) + v_p(j′_d), where V = Σ_i v_p(Q_i) ≥ Σ_i max(0, v_p(N) − v_p(j′_i)) (fact 1).
Let u′ = min v_p(j′_i) over nonzero entries and consider a summand with j′_d ≠ 0:

- if u′ ≥ r − 1: the bound is ≥ 0 + 3 + (r−1) + (r−1) = 2r + 1;
- if u′ < r − 1 and v_p(j′_d) = u′: V ≥ r − 1 − u′, so the bound is ≥ (r−1−u′) + 3 + (r−1) + u′ = 2r + 1;
- if u′ < r − 1 and v_p(j′_d) > u′: then u′ is attained at another index i, so V ≥ r − 1 − u′,
  and the bound is ≥ (r−1−u′) + 3 + (r−1) + (u′+1) = 2r + 2.

So every term difference is ≡ 0 mod p^(2r), which proves (a). ∎

## Consequences for open OEIS conjectures (all due to Peter Bala)

For p ≥ 5 not dividing any d (for trinomial-type F this means p ≥ 5):

- **Sums of powers.** For s ≥ 2, a_s(n) = Σ_K c(n, K)^s satisfies a_s(n p^r) ≡ a_s(n p^(r−1)) (mod p^(2r)).
  Proof: in a_s(np^r), terms with p ∤ K are ≡ 0 mod p^(sr) by (b); the rest pair with the terms of
  a_s(np^(r−1)) and x^s − y^s is divisible by x − y, which is ≡ 0 mod p^(2r) by (a).
  This settles **A132303, A132304, A132305** (cubes, 4th and 5th powers of trinomial coefficients) and every
  higher power. (s = 2 is A082758, already known via Pan and Sun.)
- **Diagonal coefficients.** a(n) = c(mn, kn) satisfies a(n p^r) ≡ a(n p^(r−1)) (mod p^(2r)), by (a) with
  N = mn p^(r−1), K = kn p^(r−1). This settles **A228960** (F = 1+x+x³+x⁴ = (1+x)(1+x³), Conjecture 1) and its
  Conjecture 2 for every ratio of products of cyclotomic polynomials, with the excluded primes being 2, 3 and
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

`tools/cyclo_jacobsthal.py` checks (a) and (b) for nine choices of F (Φ3, Φ5, Φ6, Φ7, Φ12, products and
quotients, negative exponents), primes 5–19, all N with Np ≤ 400 and all K: no failures.
`tools/supercong.py` checks the OEIS sequences themselves. Control runs with p dividing some d fail, as the
theorem predicts.
