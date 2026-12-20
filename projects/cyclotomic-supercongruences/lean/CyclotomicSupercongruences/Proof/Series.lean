import CyclotomicSupercongruences.Proof.GoodPairs

/-!
# `S d a` is `(1 - X^d)^a`

Exponent laws for `S d a`, from Mathlib's binomial series. They connect the coefficient formula
used in the proof to ordinary powers of `1 - X^d`.
-/

open PowerSeries Finset

namespace CyclotomicSupercongruences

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

end CyclotomicSupercongruences
