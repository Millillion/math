import CyclotomicSupercongruences.Proof.Series

/-!
# Proof of the main theorem

Reduces `cyclotomic_supercongruence` (stated in `CyclotomicSupercongruences.lean`) to
`cyclo_jacobsthal` and `cyclo_vanish` in `GoodPairs.lean`, by writing `F` as
`∏ (1 - X^d)^(a d - b d)` with integer exponents.
-/

open PowerSeries Finset

namespace CyclotomicSupercongruences

theorem cyclotomic_supercongruence_proof {p r N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (hN : p ^ (r - 1) ∣ N) (D : Finset ℕ) (hD : ∀ d ∈ D, ¬ p ∣ d)
    (a b : ℕ → ℕ) (F : PowerSeries ℤ)
    (hF : F * ∏ d ∈ D, (1 - X ^ d) ^ b d = ∏ d ∈ D, (1 - X ^ d) ^ a d) :
    (∀ K, coeff (p * K) (F ^ (p * N)) ≡ coeff K (F ^ N) [ZMOD (p : ℤ) ^ (2 * r)]) ∧
    (∀ n, ¬ p ∣ n → (p : ℤ) ^ r ∣ coeff n (F ^ (p * N))) := by
  have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd h => hD d hd (h ▸ dvd_zero p)
  have hpow : ∀ d ∈ D, ∀ n : ℕ, (1 - X ^ d : PowerSeries ℤ) ^ n = S d n := by
    intro d hd n
    rw [← S_one d (hD0 d hd), S_pow d (hD0 d hd), mul_one]
  -- `F = ∏ (1 - X^d)^(a d - b d)`, with integer exponents.
  have hFe : F = ∏ d ∈ D, S d ((a d : ℤ) - b d) := by
    have hinv : (∏ d ∈ D, (1 - X ^ d : PowerSeries ℤ) ^ b d) *
        ∏ d ∈ D, S d (-(b d : ℤ)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun d hd => ?_
      rw [hpow d hd, ← S_add d (hD0 d hd), add_neg_cancel, S_zero d (hD0 d hd)]
    calc F = F * ((∏ d ∈ D, (1 - X ^ d) ^ b d) * ∏ d ∈ D, S d (-(b d : ℤ))) := by
          rw [hinv, mul_one]
      _ = (∏ d ∈ D, (1 - X ^ d) ^ a d) * ∏ d ∈ D, S d (-(b d : ℤ)) := by
          rw [← mul_assoc, hF]
      _ = ∏ d ∈ D, S d ((a d : ℤ) - b d) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun d hd => ?_
          rw [hpow d hd, ← S_add d (hD0 d hd), sub_eq_add_neg]
  have hFpow : ∀ M : ℕ, F ^ M = ∏ d ∈ D, S d ((M : ℤ) * ((a d : ℤ) - b d)) := by
    intro M
    rw [hFe, ← prod_pow]
    exact prod_congr rfl fun d hd => S_pow d (hD0 d hd) _ M
  have hN' : (p : ℤ) ^ (r - 1) ∣ (N : ℤ) := by exact_mod_cast hN
  refine ⟨fun K => ?_, fun n hn => ?_⟩
  · have := cyclo_jacobsthal hp hp2 hr D hD (fun d => (a d : ℤ) - b d) N hN' K
    rw [hFpow, hFpow]
    push_cast
    exact this
  · have := cyclo_vanish hp hp2 hr D hD (fun d => (a d : ℤ) - b d) N hN' n hn
    rw [hFpow]
    push_cast
    exact this

end CyclotomicSupercongruences
