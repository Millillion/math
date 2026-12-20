import CyclotomicSupercongruences.Proof.BinomialLemma

/-!
# Jacobsthal congruences for powers of cyclotomic products

`S d a` is the power series `(1 - X^d)^a` for `a : ℤ`, defined by its coefficients
`[x^(d j)] = (-1)^j C(a, j)`. For a finite set `D` of indices and exponents `e`,
`∏_{d ∈ D} S d (N * e d)` is `F^N` with `F = ∏ (1 - X^d)^(e d)` (any product or ratio of
cyclotomic polynomials has this form up to sign).

Main theorem: if `p` is an odd prime dividing no `d ∈ D` and `p^(r-1) ∣ N` (`r ≥ 1`), then
* `[x^(pK)] F^(pN) ≡ [x^K] F^N (mod p^(2r))` for all `K`, and
* `p^r ∣ [x^n] F^(pN)` whenever `p ∤ n`.
-/

open PowerSeries Finset

namespace CyclotomicSupercongruences

/-- `(1 - X^d)^a` for an integer exponent `a`. -/
noncomputable def S (d : ℕ) (a : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then (-1) ^ (n / d) * Ring.choose a (n / d) else 0

lemma coeff_S (d : ℕ) (a : ℤ) (n : ℕ) :
    coeff n (S d a) = if d ∣ n then (-1) ^ (n / d) * Ring.choose a (n / d) else 0 := by
  simp [S, coeff_mk]

/-- A pair `(A, B)` is `p`-good at level `r`: `A` restricted to multiples of `p` matches `B`
modulo `p^(2r)`, and the other coefficients of `A` are divisible by `p^r`. -/
def Good (p r : ℕ) (A B : PowerSeries ℤ) : Prop :=
  (∀ K, ((p : ℤ) ^ (2 * r)) ∣ coeff (p * K) A - coeff K B) ∧
  (∀ n, ¬ p ∣ n → ((p : ℤ) ^ r) ∣ coeff n A)

lemma good_one {p r : ℕ} (hp : p.Prime) : Good p r 1 1 := by
  refine ⟨fun K => ?_, fun n hn => ?_⟩
  · rcases K with _ | K
    · simp
    · have : p * (K + 1) ≠ 0 := Nat.mul_ne_zero hp.ne_zero (Nat.succ_ne_zero K)
      simp [coeff_one, this]
  · have : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
    simp [coeff_one, this]

lemma good_mul {p r : ℕ} (hp : p.Prime) {A B C D : PowerSeries ℤ}
    (h1 : Good p r A B) (h2 : Good p r C D) : Good p r (A * C) (B * D) := by
  have hp0 : 0 < p := hp.pos
  have sq : ∀ x y : ℤ, (p : ℤ) ^ r ∣ x → (p : ℤ) ^ r ∣ y → (p : ℤ) ^ (2 * r) ∣ x * y := by
    intro x y hx hy
    rw [two_mul, pow_add]; exact mul_dvd_mul hx hy
  refine ⟨fun K => ?_, fun n hn => ?_⟩
  · rw [coeff_mul, coeff_mul, ← sum_filter_add_sum_filter_not (antidiagonal (p * K))
      (fun x => p ∣ x.1) (fun x => coeff x.1 A * coeff x.2 C)]
    -- the terms with `p ∣ i` are the dilated terms
    have hbij : ∑ x ∈ (antidiagonal (p * K)).filter (fun x => p ∣ x.1),
        coeff x.1 A * coeff x.2 C =
        ∑ y ∈ antidiagonal K, coeff (p * y.1) A * coeff (p * y.2) C := by
      symm
      refine sum_nbij' (fun y => (p * y.1, p * y.2)) (fun x => (x.1 / p, x.2 / p))
        ?_ ?_ ?_ ?_ ?_
      · intro y hy
        simp only [HasAntidiagonal.mem_antidiagonal, mem_filter] at hy ⊢
        exact ⟨by rw [← mul_add, hy], dvd_mul_right _ _⟩
      · intro x hx
        simp only [HasAntidiagonal.mem_antidiagonal, mem_filter] at hx ⊢
        obtain ⟨hs, ⟨a, ha⟩⟩ := hx
        have hb : p ∣ x.2 := by
          have : p ∣ x.1 + x.2 := by rw [hs]; exact dvd_mul_right _ _
          exact (Nat.dvd_add_right ⟨a, ha⟩).mp this
        obtain ⟨b, hb⟩ := hb
        rw [ha, hb] at hs ⊢
        rw [Nat.mul_div_cancel_left _ hp0, Nat.mul_div_cancel_left _ hp0]
        rw [← mul_add] at hs
        exact Nat.eq_of_mul_eq_mul_left hp0 hs
      · intro y _
        simp [Nat.mul_div_cancel_left _ hp0]
      · intro x hx
        simp only [HasAntidiagonal.mem_antidiagonal, mem_filter] at hx
        obtain ⟨hs, ha⟩ := hx
        have hb : p ∣ x.2 := by
          have : p ∣ x.1 + x.2 := by rw [hs]; exact dvd_mul_right _ _
          exact (Nat.dvd_add_right ha).mp this
        ext
        · exact Nat.mul_div_cancel' ha
        · exact Nat.mul_div_cancel' hb
      · intro y _; rfl
    rw [hbij]
    have hrest : (p : ℤ) ^ (2 * r) ∣ ∑ x ∈ (antidiagonal (p * K)).filter (fun x => ¬ p ∣ x.1),
        coeff x.1 A * coeff x.2 C := by
      apply dvd_sum
      intro x hx
      simp only [HasAntidiagonal.mem_antidiagonal, mem_filter] at hx
      obtain ⟨hs, ha⟩ := hx
      have hb : ¬ p ∣ x.2 := by
        intro hb
        apply ha
        have : p ∣ x.1 + x.2 := by rw [hs]; exact dvd_mul_right _ _
        exact (Nat.dvd_add_left hb).mp this
      exact sq _ _ (h1.2 _ ha) (h2.2 _ hb)
    have hmain : (p : ℤ) ^ (2 * r) ∣
        ∑ y ∈ antidiagonal K, coeff (p * y.1) A * coeff (p * y.2) C -
        ∑ y ∈ antidiagonal K, coeff y.1 B * coeff y.2 D := by
      rw [← sum_sub_distrib]
      apply dvd_sum
      intro y _
      have e : coeff (p * y.1) A * coeff (p * y.2) C - coeff y.1 B * coeff y.2 D =
          (coeff (p * y.1) A - coeff y.1 B) * coeff (p * y.2) C +
          coeff y.1 B * (coeff (p * y.2) C - coeff y.2 D) := by ring
      rw [e]
      exact dvd_add (Dvd.dvd.mul_right (h1.1 _) _) (Dvd.dvd.mul_left (h2.1 _) _)
    rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b from fun a b c => by ring]
    exact dvd_add hmain hrest
  · rw [coeff_mul]
    apply dvd_sum
    intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases ha : p ∣ x.1
    · have hb : ¬ p ∣ x.2 := by
        intro hb; apply hn; rw [← hx]; exact dvd_add ha hb
      exact Dvd.dvd.mul_left (h2.2 _ hb) _
    · exact Dvd.dvd.mul_right (h1.2 _ ha) _

/-- The elementary Jacobsthal lemma, stated for an odd prime `p`. -/
lemma choose_mul_sub' {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (M : ℤ) (J s : ℕ)
    (hM : (p : ℤ) ^ s ∣ M) :
    (p : ℤ) ^ (2 * s + 2) ∣ Ring.choose ((p : ℤ) * M) (p * J) - Ring.choose M J := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hq : Even (2 * k) := even_two_mul k
  have hp' : (2 * k + 1).Prime := hk ▸ hp
  have h := choose_mul_sub (2 * k) hq hp' M J s (by rw [hk] at hM; push_cast at hM ⊢; exact hM)
  rw [hk]; push_cast at h ⊢; exact h

lemma good_S {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) {d : ℕ} (hd : ¬ p ∣ d)
    (a : ℤ) (ha : (p : ℤ) ^ (r - 1) ∣ a) : Good p r (S d (p * a)) (S d a) := by
  have hp0 : 0 < p := hp.pos
  have hcop : Nat.Coprime d p := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hd))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hd (dvd_zero p))
  refine ⟨fun K => ?_, fun n hn => ?_⟩
  · rw [coeff_S, coeff_S]
    by_cases hK : d ∣ K
    · obtain ⟨j, rfl⟩ := hK
      have h1 : d ∣ p * (d * j) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      rw [if_pos h1, if_pos (dvd_mul_right _ _)]
      have e1 : p * (d * j) / d = p * j := by
        rw [mul_left_comm, Nat.mul_div_cancel_left _ hd0]
      have e2 : d * j / d = j := Nat.mul_div_cancel_left _ hd0
      rw [e1, e2]
      have hodd : Odd p := hp.odd_of_ne_two hp2
      have hsign : ((-1 : ℤ)) ^ (p * j) = (-1) ^ j := by
        rw [pow_mul, hodd.neg_one_pow]
      rw [hsign, ← mul_sub]
      apply Dvd.dvd.mul_left
      have := choose_mul_sub' hp hp2 a j (r - 1) ha
      have hr' : 2 * (r - 1) + 2 = 2 * r := by omega
      rw [hr'] at this
      exact this
    · have h1 : ¬ d ∣ p * K := fun h => hK (hcop.dvd_of_dvd_mul_left h)
      rw [if_neg h1, if_neg hK]; simp
  · rw [coeff_S]
    split_ifs with hdn
    · obtain ⟨j, rfl⟩ := hdn
      rw [Nat.mul_div_cancel_left _ hd0]
      apply Dvd.dvd.mul_left
      have hj : ¬ p ∣ j := fun h => hn (dvd_mul_of_dvd_right h _)
      rcases j with _ | j
      · exact absurd (dvd_zero p) hj
      -- `(j+1) C(pa, j+1) = pa C(pa - 1, j)` and `p^r ∣ pa`, `p ∤ j + 1`
      have hab := absorb ((p : ℤ) * a) j
      have hpa : (p : ℤ) ^ r ∣ (p : ℤ) * a := by
        have : (p : ℤ) ^ r = p * p ^ (r - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this]; exact mul_dvd_mul_left _ ha
      have hdv : (p : ℤ) ^ r ∣ ((j : ℤ) + 1) * Ring.choose ((p : ℤ) * a) (j + 1) := by
        rw [hab]; exact Dvd.dvd.mul_right hpa _
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcop2 : IsCoprime ((p : ℤ) ^ r) ((j : ℤ) + 1) := by
        apply IsCoprime.pow_left
        rw [hpz.coprime_iff_not_dvd]
        intro h
        apply hj
        have : ((p : ℤ)) ∣ ((j + 1 : ℕ) : ℤ) := by push_cast; exact h
        exact Int.natCast_dvd_natCast.mp this
      exact hcop2.dvd_of_dvd_mul_left hdv
    · simp

/-- **Main theorem (good-pair form).** -/
theorem good_prod {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (D : Finset ℕ) (hD : ∀ d ∈ D, ¬ p ∣ d) (e : ℕ → ℤ) (N : ℤ)
    (hN : (p : ℤ) ^ (r - 1) ∣ N) :
    Good p r (∏ d ∈ D, S d (p * N * e d)) (∏ d ∈ D, S d (N * e d)) := by
  induction D using Finset.induction_on with
  | empty => simpa using good_one hp
  | insert d D hdD ih =>
    rw [prod_insert hdD, prod_insert hdD]
    refine good_mul hp ?_ (ih fun d' hd' => hD d' (mem_insert_of_mem hd'))
    have := good_S hp hp2 hr (hD d (mem_insert_self d D)) (N * e d)
      (Dvd.dvd.mul_right hN _)
    rwa [mul_assoc]

/-- **Cyclotomic Jacobsthal theorem.** With `F^N := ∏_{d ∈ D} S d (N * e d)`:
`[x^(pK)] F^(pN) ≡ [x^K] F^N (mod p^(2r))` and `p^r ∣ [x^n] F^(pN)` for `p ∤ n`. -/
theorem cyclo_jacobsthal {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (D : Finset ℕ) (hD : ∀ d ∈ D, ¬ p ∣ d) (e : ℕ → ℤ) (N : ℤ)
    (hN : (p : ℤ) ^ (r - 1) ∣ N) (K : ℕ) :
    coeff (p * K) (∏ d ∈ D, S d (p * N * e d)) ≡
      coeff K (∏ d ∈ D, S d (N * e d)) [ZMOD (p : ℤ) ^ (2 * r)] := by
  have := (good_prod hp hp2 hr D hD e N hN).1 K
  exact (Int.modEq_iff_dvd.mpr this).symm

theorem cyclo_vanish {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (D : Finset ℕ) (hD : ∀ d ∈ D, ¬ p ∣ d) (e : ℕ → ℤ) (N : ℤ)
    (hN : (p : ℤ) ^ (r - 1) ∣ N) (n : ℕ) (hn : ¬ p ∣ n) :
    (p : ℤ) ^ r ∣ coeff n (∏ d ∈ D, S d (p * N * e d)) :=
  (good_prod hp hp2 hr D hD e N hN).2 n hn

end CyclotomicSupercongruences
