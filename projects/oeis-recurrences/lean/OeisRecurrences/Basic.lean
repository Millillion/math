import Mathlib

/-!
# Shared tools for proofs about generating functions

`θ = X · d/dX` is the Euler operator on formal power series: it multiplies the coefficient of `Xⁿ`
by `n`. A recurrence `∑ₖ pₖ(n) a(n-k) = 0` is the statement that `∑ₖ Xᵏ pₖ(θ + k) f` has no
coefficients past some point, which is what the files in `OEIS/` prove.
-/

namespace OeisRecurrences
open PowerSeries

/-- The Euler operator `θ = X · d/dX` on `ℚ⟦X⟧`. -/
noncomputable def θ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

theorem θ_apply (g : ℚ⟦X⟧) : θ g = X * derivative ℚ g := by
  simp [θ, Derivation.smul_apply, smul_eq_mul]

theorem θ_X : θ (X : ℚ⟦X⟧) = X := by simp [θ_apply]

theorem θ_one : θ (1 : ℚ⟦X⟧) = 0 := θ.map_one_eq_zero

theorem θ_ofNat (k : ℕ) [k.AtLeastTwo] : θ (no_index (OfNat.ofNat k : ℚ⟦X⟧)) = 0 := by
  have h := θ.map_natCast k
  exact h

theorem θ_mul (a b : ℚ⟦X⟧) : θ (a * b) = a * θ b + b * θ a := by
  simp [Derivation.leibniz, smul_eq_mul]

theorem θ_pow (a : ℚ⟦X⟧) (k : ℕ) : θ (a ^ k) = (k : ℚ⟦X⟧) * a ^ (k - 1) * θ a := by
  rw [Derivation.leibniz_pow]; simp [smul_eq_mul, nsmul_eq_mul]; ring

/-- `θ` multiplies the `n`-th coefficient by `n`. -/
theorem coeff_θ (g : ℚ⟦X⟧) (n : ℕ) : coeff n (θ g) = (n : ℚ) * coeff n g := by
  rw [θ_apply]
  cases n with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (g : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((no_index (OfNat.ofNat k : ℚ⟦X⟧)) * g) = (OfNat.ofNat k : ℚ) * coeff n g := by
  rw [← map_ofNat (C (R := ℚ)) k, coeff_C_mul]

theorem coeff_ofNat' (k : ℕ) [k.AtLeastTwo] (n : ℕ) (h : n ≠ 0) :
    coeff n (no_index (OfNat.ofNat k : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat (C (R := ℚ)) k, coeff_C, if_neg h]

theorem coeff_one' (n : ℕ) (h : n ≠ 0) : coeff n (1 : ℚ⟦X⟧) = 0 := by
  rw [coeff_one, if_neg h]

theorem coeff_X_pow_mul_of_le (g : ℚ⟦X⟧) (n k : ℕ) (h : k ≤ n) :
    coeff n (X ^ k * g) = coeff (n - k) g := by
  rw [coeff_X_pow_mul', if_pos h]

theorem coeff_X_pow_of_ne (n k : ℕ) (h : n ≠ k) : coeff n (X ^ k : ℚ⟦X⟧) = 0 := by
  rw [coeff_X_pow, if_neg h]

theorem coeff_X_of_ne (n : ℕ) (h : n ≠ 1) : coeff n (X : ℚ⟦X⟧) = 0 := by
  rw [coeff_X, if_neg h]

theorem constantCoeff_ofNat (k : ℕ) [k.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat k : ℚ⟦X⟧)) = (OfNat.ofNat k : ℚ) := map_ofNat _ k

theorem ne_zero_of_constantCoeff_ne_zero {g : ℚ⟦X⟧} (h : constantCoeff g ≠ 0) : g ≠ 0 := by
  rintro rfl; simp at h

end OeisRecurrences
