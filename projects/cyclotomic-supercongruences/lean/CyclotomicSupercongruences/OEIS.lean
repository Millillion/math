import CyclotomicSupercongruences.Main

/-!
# Consequences for OEIS conjectures of Peter Bala

* `bala_conj2`: Conjecture 2 of A228960 — for `f = ∏_d (1 - x^d)^(e d)` (every ratio of products of
  cyclotomic polynomials has this form), `a(n) = [x^(k n)] f^(m n)` satisfies
  `a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for every odd prime `p` dividing none of the `d`.
* `A228960_supercong`: Conjecture 1 of A228960, `a(n) = [x^n] (1 + x + x^3 + x^4)^n`, `p ≥ 5`.
* `trinomPowSum_supercong`: for every `s ≥ 2`, `a(n) = Σ_{k=0}^{2n} T(n,k)^s`
  (trinomial coefficients) satisfies the same supercongruence for `p ≥ 5`;
  `s = 3, 4, 5` are A132303, A132304, A132305.
-/

open PowerSeries Finset

namespace CycloJacobsthal

/-! ## `S d a = (1 - X^d)^a` -/

lemma S_eq_expand (d : ℕ) (hd : d ≠ 0) (a : ℤ) :
    S d a = expand d hd (rescale (-1 : ℤ) (binomialSeries ℤ a)) := by
  ext n
  rw [coeff_S, coeff_expand d hd]
  split_ifs <;> simp [coeff_rescale, binomialSeries_coeff]

lemma S_add (d : ℕ) (hd : d ≠ 0) (a b : ℤ) : S d (a + b) = S d a * S d b := by
  rw [S_eq_expand d hd, S_eq_expand d hd, S_eq_expand d hd, binomialSeries_add, map_mul, map_mul]

lemma S_zero (d : ℕ) (hd : d ≠ 0) : S d 0 = 1 := by
  rw [S_eq_expand d hd, binomialSeries_zero, map_one, map_one]

lemma S_one (d : ℕ) (hd : d ≠ 0) : S d 1 = 1 - X ^ d := by
  rw [S_eq_expand d hd]
  have h : binomialSeries ℤ (1 : ℤ) = 1 + X := by
    have := binomialSeries_nat (A := ℤ) (R := ℤ) 1
    simpa using this
  rw [h, map_add, map_one, rescale_X, map_add, map_one, map_mul, expand_C, expand_X]
  simp [sub_eq_add_neg]

lemma S_pow (d : ℕ) (hd : d ≠ 0) (a : ℤ) (n : ℕ) : S d a ^ n = S d (n * a) := by
  induction n with
  | zero => simp [S_zero d hd]
  | succ n ih => rw [pow_succ, ih, ← S_add d hd]; push_cast; ring_nf

/-- If `G (1 - X^d) = 1 - X^m` then `G = (1 - X^m) (1 - X^d)^(-1)`. -/
lemma eq_S_ratio {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) {G : PowerSeries ℤ}
    (h : G * (1 - X ^ d) = 1 - X ^ m) : G = S m 1 * S d (-1) := by
  have h1 : S d 1 * S d (-1) = 1 := by rw [← S_add d hd, add_neg_cancel, S_zero d hd]
  calc G = G * (S d 1 * S d (-1)) := by rw [h1, mul_one]
    _ = (G * (1 - X ^ d)) * S d (-1) := by rw [S_one d hd]; ring
    _ = S m 1 * S d (-1) := by rw [h, S_one m hm]

/-! ## Bala's Conjecture 2 (A228960) -/

/-- **Bala's Conjecture 2.** With `f = ∏_{d ∈ D} (1 - x^d)^(e d)`, the sequence
`a(n) = [x^(k n)] f^(m n)` satisfies `a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for every odd prime
`p` dividing no `d ∈ D`. (`f^(m n)` is written `∏ S d (m n e_d)`; see `S_pow`, `S_add`.) -/
theorem bala_conj2 {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (D : Finset ℕ) (hD : ∀ d ∈ D, ¬ p ∣ d) (e : ℕ → ℤ) (k : ℕ) (m : ℤ) (n : ℕ) :
    coeff (k * (n * p ^ r)) (∏ d ∈ D, S d (m * ((n * p ^ r : ℕ) : ℤ) * e d)) ≡
      coeff (k * (n * p ^ (r - 1))) (∏ d ∈ D, S d (m * ((n * p ^ (r - 1) : ℕ) : ℤ) * e d))
      [ZMOD (p : ℤ) ^ (2 * r)] := by
  have hpr : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  set N : ℤ := m * ((n * p ^ (r - 1) : ℕ) : ℤ)
  have hN : (p : ℤ) ^ (r - 1) ∣ N := by
    refine Dvd.dvd.mul_left ?_ _
    push_cast; exact dvd_mul_left _ _
  have h := cyclo_jacobsthal hp hp2 hr D hD e N hN (k * (n * p ^ (r - 1)))
  have e1 : k * (n * p ^ r) = p * (k * (n * p ^ (r - 1))) := by rw [hpr]; ring
  have e2 : ∀ d ∈ D, S d (m * ((n * p ^ r : ℕ) : ℤ) * e d) = S d (p * N * e d) := by
    intro d _
    congr 1
    simp only [N, hpr]; push_cast; ring
  rw [e1, prod_congr rfl e2]
  exact h

/-! ## A228960 (Conjecture 1) -/

/-- `1 + x + x^3 + x^4 = (1 - x^2)(1 - x)^(-1)(1 - x^6)(1 - x^3)^(-1)`. -/
lemma quad_eq : (1 + X + X ^ 3 + X ^ 4 : PowerSeries ℤ) =
    (S 2 1 * S 1 (-1)) * (S 6 1 * S 3 (-1)) := by
  have h1 : (1 + X : PowerSeries ℤ) = S 2 1 * S 1 (-1) :=
    eq_S_ratio one_ne_zero two_ne_zero (by ring)
  have h3 : (1 + X ^ 3 : PowerSeries ℤ) = S 6 1 * S 3 (-1) :=
    eq_S_ratio (by norm_num) (by norm_num) (by ring)
  rw [← h1, ← h3]; ring

/-- The A228960 exponent function on `D = {1, 2, 3, 6}`. -/
def eQuad (d : ℕ) : ℤ := if d = 2 ∨ d = 6 then 1 else -1

lemma quad_pow (N : ℕ) : (1 + X + X ^ 3 + X ^ 4 : PowerSeries ℤ) ^ N =
    ∏ d ∈ ({1, 2, 3, 6} : Finset ℕ), S d (1 * (N : ℤ) * eQuad d) := by
  rw [quad_eq, mul_pow, mul_pow, mul_pow, S_pow _ (by norm_num), S_pow _ (by norm_num),
    S_pow _ (by norm_num), S_pow _ (by norm_num)]
  simp [eQuad]
  ring

/-- **A228960, Conjecture 1.** `a(n) = [x^n] (1 + x + x^3 + x^4)^n` satisfies
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for all primes `p ≥ 5`. -/
theorem A228960_supercong {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (n : ℕ) :
    coeff (n * p ^ r) ((1 + X + X ^ 3 + X ^ 4 : PowerSeries ℤ) ^ (n * p ^ r)) ≡
      coeff (n * p ^ (r - 1)) ((1 + X + X ^ 3 + X ^ 4 : PowerSeries ℤ) ^ (n * p ^ (r - 1)))
      [ZMOD (p : ℤ) ^ (2 * r)] := by
  have hD : ∀ d ∈ ({1, 2, 3, 6} : Finset ℕ), ¬ p ∣ d := by
    intro d hd hpd
    have := Nat.le_of_dvd (by simp at hd; omega) hpd
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · interval_cases p <;> simp_all <;> norm_num at hp
  have h := bala_conj2 hp (by omega) hr _ hD eQuad 1 1 n
  rw [quad_pow, quad_pow]
  simpa using h

/-! ## Sums of powers of trinomial coefficients (A132303, A132304, A132305, …) -/

/-- Trinomial coefficient `T(n, k) = [x^k] (1 + x + x^2)^n`. -/
noncomputable def trinom (n k : ℕ) : ℤ := coeff k ((1 + X + X ^ 2 : PowerSeries ℤ) ^ n)

/-- `Σ_{k=0}^{2n} T(n, k)^s`: A132303 (`s = 3`), A132304 (`s = 4`), A132305 (`s = 5`). -/
noncomputable def trinomPowSum (s n : ℕ) : ℤ := ∑ k ∈ range (2 * n + 1), trinom n k ^ s

lemma tri_eq : (1 + X + X ^ 2 : PowerSeries ℤ) = S 3 1 * S 1 (-1) :=
  eq_S_ratio one_ne_zero (by norm_num) (by ring)

def eTri (d : ℕ) : ℤ := if d = 3 then 1 else -1

lemma tri_pow (N : ℕ) : (1 + X + X ^ 2 : PowerSeries ℤ) ^ N =
    ∏ d ∈ ({1, 3} : Finset ℕ), S d ((N : ℤ) * eTri d) := by
  rw [tri_eq, mul_pow, S_pow _ (by norm_num), S_pow _ (by norm_num)]
  simp [eTri]
  ring

lemma trinom_eq_zero {n k : ℕ} (hk : 2 * n < k) : trinom n k = 0 := by
  have : (1 + X + X ^ 2 : PowerSeries ℤ) ^ n =
      (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n : Polynomial ℤ) :
        PowerSeries ℤ) := by
    simp
  rw [trinom, this, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  calc (((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X ^ 2) ^ n).natDegree
      ≤ n * (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ n * 2 := by
        apply Nat.mul_le_mul_left
        compute_degree!
    _ < k := by omega

/-- Power sums of a good pair over blocks of length `p`. -/
lemma powsum_good {p r s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) {A B : PowerSeries ℤ}
    (h : Good p r A B) (L : ℕ) :
    (p : ℤ) ^ (2 * r) ∣ ∑ k ∈ range (p * L), coeff k A ^ s - ∑ k ∈ range L, coeff k B ^ s := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [mul_add, mul_one, sum_range_add, sum_range_succ, hq, sum_range_succ', ← hq]
    have hblock : (p : ℤ) ^ (2 * r) ∣ ∑ t ∈ range q, coeff (p * L + (t + 1)) A ^ s := by
      apply dvd_sum
      intro t ht
      rw [mem_range] at ht
      have hnd : ¬ p ∣ p * L + (t + 1) := by
        intro hd
        have := (Nat.dvd_add_right (dvd_mul_right p L)).mp hd
        have := Nat.le_of_dvd (by omega) this
        omega
      have hc := h.2 _ hnd
      have : (p : ℤ) ^ (2 * r) ∣ coeff (p * L + (t + 1)) A ^ 2 := by
        rw [two_mul, pow_add, sq]; exact mul_dvd_mul hc hc
      exact this.trans (pow_dvd_pow _ hs)
    have hdiag : (p : ℤ) ^ (2 * r) ∣ coeff (p * L + 0) A ^ s - coeff L B ^ s := by
      rw [add_zero]
      exact (h.1 L).trans (sub_dvd_pow_sub_pow _ _ _)
    rw [show ∀ a b c x y : ℤ, a + (b + c) - (x + y) = (a - x) + b + (c - y) from
      fun _ _ _ _ _ => by ring]
    exact dvd_add (dvd_add ih hblock) hdiag

/-- **Sums of `s`-th powers of trinomial coefficients** (`s ≥ 2`) satisfy
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for every prime `p ≥ 5`.
This proves Bala's conjectures in A132303 (`s = 3`), A132304 (`s = 4`), A132305 (`s = 5`). -/
theorem trinomPowSum_supercong {p r s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 2 ≤ s)
    (hr : 1 ≤ r) (n : ℕ) :
    trinomPowSum s (n * p ^ r) ≡ trinomPowSum s (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] := by
  have hpr : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  set N := n * p ^ (r - 1)
  have hD : ∀ d ∈ ({1, 3} : Finset ℕ), ¬ p ∣ d := by
    intro d hd hpd
    simp at hd
    rcases hd with rfl | rfl
    · exact hp.one_lt.ne' (Nat.dvd_one.mp hpd)
    · have := Nat.le_of_dvd (by norm_num) hpd; omega
  have hN : (p : ℤ) ^ (r - 1) ∣ ((N : ℕ) : ℤ) := by
    simp only [N]; push_cast; exact dvd_mul_left _ _
  have hg := good_prod hp (by omega) hr _ hD eTri (N : ℤ) hN
  have hgood : Good p r ((1 + X + X ^ 2 : PowerSeries ℤ) ^ (p * N))
      ((1 + X + X ^ 2 : PowerSeries ℤ) ^ N) := by
    rw [tri_pow, tri_pow]
    convert hg using 3
    push_cast; ring
  have key := powsum_good hp hs hgood (2 * N + 1)
  -- the extra terms `2pN < k < p(2N+1)` vanish
  have hext : ∑ k ∈ range (p * (2 * N + 1)), coeff k ((1 + X + X ^ 2 : PowerSeries ℤ) ^ (p * N)) ^ s
      = trinomPowSum s (n * p ^ r) := by
    have e : n * p ^ r = p * N := by simp only [N]; rw [hpr]; ring
    rw [trinomPowSum, e]
    have hle : 2 * (p * N) + 1 ≤ p * (2 * N + 1) := by nlinarith [hp.one_lt]
    rw [← sum_range_add_sum_Ico _ hle]
    have : ∑ k ∈ Ico (2 * (p * N) + 1) (p * (2 * N + 1)),
        coeff k ((1 + X + X ^ 2 : PowerSeries ℤ) ^ (p * N)) ^ s = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [mem_Ico] at hk
      have := trinom_eq_zero (n := p * N) (k := k) (by omega)
      rw [trinom] at this
      rw [this, zero_pow (by omega)]
    rw [this, add_zero]
    rfl
  rw [hext] at key
  exact (Int.modEq_iff_dvd.mpr key).symm

/-- A132303: `Σ_k T(n,k)^3`. -/
theorem A132303_supercong {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (n : ℕ) :
    trinomPowSum 3 (n * p ^ r) ≡ trinomPowSum 3 (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] :=
  trinomPowSum_supercong hp hp5 (by norm_num) hr n

/-- A132304: `Σ_k T(n,k)^4`. -/
theorem A132304_supercong {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (n : ℕ) :
    trinomPowSum 4 (n * p ^ r) ≡ trinomPowSum 4 (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] :=
  trinomPowSum_supercong hp hp5 (by norm_num) hr n

/-- A132305: `Σ_k T(n,k)^5`. -/
theorem A132305_supercong {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (n : ℕ) :
    trinomPowSum 5 (n * p ^ r) ≡ trinomPowSum 5 (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] :=
  trinomPowSum_supercong hp hp5 (by norm_num) hr n

end CycloJacobsthal
