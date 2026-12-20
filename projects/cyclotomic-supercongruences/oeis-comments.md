# OEIS comments: the supercongruence conjectures

Ready to paste when editing each entry on oeis.org (you submit them from your OEIS account; editors review them).
Replace `DOI-HERE` with the Zenodo DOI once the archive exists. Each comment goes directly after Bala's
conjecture, or as a new comment that names it.

Proved in `lean/CyclotomicSupercongruences/` (paper: `paper/main.tex`, PDF in the top-level `papers/`).

## A228960

```
%C A228960 Conjectures 1 and 2 above are true. More precisely, let f(x) = Product_{d in D} (1 - x^d)^e(d) with D a finite set of positive integers and e(d) integers (every quotient of products of cyclotomic polynomials has this form up to sign); then a_(k,m,f)(n*p^r) == a_(k,m,f)(n*p^(r-1)) (mod p^(2*r)) for every odd prime p that divides no d in D. So the exceptional primes in Conjecture 2 are at most 2 and the primes dividing some d. This follows from the congruence [x^(p*K)] f(x)^(p*N) == [x^K] f(x)^N (mod p^(2*r)) whenever p^(r-1) divides N. Both conjectures (Conjecture 2 for p not dividing 2k) were also proved by R. Blanco Gómez (Zenodo preprint, doi:10.5281/zenodo.23429107, Oct 2026); the version here also covers p dividing k. The proofs have been formally verified in the Lean 4 proof assistant (see link); they were found and formalized by an AI system (Claude, Anthropic). - _Jordan Last_, Dec 17 2026
%H A228960 Claude (Anthropic; commissioned by Jordan Last), <a href="https://github.com/Millillion/math">Supercongruences for coefficients of powers of cyclotomic products</a>, Lean 4 formalization and paper draft, 2026. DOI-HERE
```

## A132303

```
%C A132303 The supercongruence conjecture above is true: a(n*p^k) == a(n*p^(k-1)) (mod p^(2*k)) for all primes p >= 5 and positive integers n and k. The same holds for Sum_{k=0..2n} trinomial(n,k)^s for every s >= 2. The proof has been formally verified in the Lean 4 proof assistant (see link); it was found and formalized by an AI system (Claude, Anthropic). - _Jordan Last_, Dec 17 2026
%H A132303 Claude (Anthropic; commissioned by Jordan Last), <a href="https://github.com/Millillion/math">Supercongruences for coefficients of powers of cyclotomic products</a>, Lean 4 formalization and paper draft, 2026. DOI-HERE
```

## A132304

```
%C A132304 The supercongruence conjecture above is true: a(n*p^k) == a(n*p^(k-1)) (mod p^(2*k)) for all primes p >= 5 and positive integers n and k. The same holds for Sum_{k=0..2n} trinomial(n,k)^s for every s >= 2. The proof has been formally verified in the Lean 4 proof assistant (see link); it was found and formalized by an AI system (Claude, Anthropic). - _Jordan Last_, Dec 17 2026
%H A132304 Claude (Anthropic; commissioned by Jordan Last), <a href="https://github.com/Millillion/math">Supercongruences for coefficients of powers of cyclotomic products</a>, Lean 4 formalization and paper draft, 2026. DOI-HERE
```

## A132305

```
%C A132305 The supercongruence conjecture above is true: a(n*p^k) == a(n*p^(k-1)) (mod p^(2*k)) for all primes p >= 5 and positive integers n and k. The same holds for Sum_{k=0..2n} trinomial(n,k)^s for every s >= 2. The proof has been formally verified in the Lean 4 proof assistant (see link); it was found and formalized by an AI system (Claude, Anthropic). - _Jordan Last_, Dec 17 2026
%H A132305 Claude (Anthropic; commissioned by Jordan Last), <a href="https://github.com/Millillion/math">Supercongruences for coefficients of powers of cyclotomic products</a>, Lean 4 formalization and paper draft, 2026. DOI-HERE
```

## Not included

- **A240688** and **A246437**: the theorem applies, but the link between their OEIS definitions (generating
  functions) and the form [x^n] f(x)^n is not proved in Lean. A246437's congruence also already follows from
  Pan and Sun (arXiv:2012.05121).
