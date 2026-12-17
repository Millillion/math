import OeisRecurrences.Basic

/-!
# A244884: Expansion of (-2 +x^2 +x -x*sqrt(1-2*x-3*x^2))/(-1 +x -sqrt(1-2*x-3*x^2)).

OEIS conjecture: Conjecture D-finite with recurrence: (n+2)*a(n) +(-3*n-1)*a(n-1) -n*a(n-2) +3*(n-3)*a(n-3)=0. - _R. J. Mathar_, Jan 24 2020

The generating function is written with
  s = sqrt(-3*x^2 - 2*x + 1), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 5;
it fails at n ∈ [0, 1, 2, 3, 4]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A244884_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -3 * X ^ 2 - 2 * X + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : X * f - s * f - f = X ^ 2 - X * s + X - 2)
    (n : ℕ) (hn : 5 ≤ n) :
    ((n : ℚ) + 2) * coeff n f + (-3*(n : ℚ) - 1) * coeff (n - 1) f + (-(n : ℚ)) * coeff (n - 2) f + (3*(n : ℚ) - 9) * coeff (n - 3) f = 0 := by
  have ef0 : -X ^ 2 + X * s + X * f - X - s * f - f + 2 = 0 := by linear_combination hf
  have ef1 : -2 * X ^ 2 + X * s + X * θ s + X * f + X * θ f - X - s * θ f - θ s * f - θ f = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 3 * X ^ 2 + 2 * X + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 6 * X ^ 2 + 2 * X + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (2) * (s) ^ 1 * (X - s - 1) ^ 2 ≠ 0 := (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (2 * f + θ f) + X ^ 1 * (-4 * f - 3 * θ f) + X ^ 2 * (-2 * f - θ f) + X ^ 3 * (3 * θ f) = 3 * X ^ 4 - 3 * X ^ 3 - 5 * X ^ 2 - X + 2 := by
    have h : ((2) * (s) ^ 1 * (X - s - 1) ^ 2) * ((X ^ 0 * (2 * f + θ f) + X ^ 1 * (-4 * f - 3 * θ f) + X ^ 2 * (-2 * f - θ f) + X ^ 3 * (3 * θ f)) - (3 * X ^ 4 - 3 * X ^ 3 - 5 * X ^ 2 - X + 2)) = 0 := by
      linear_combination (-6 * X ^ 4 * s + 6 * X ^ 3 * s * θ s - 2 * X ^ 3 * s + 4 * X ^ 2 * s ^ 2 - 2 * X ^ 2 * s * θ s + 2 * X ^ 2 * s + 8 * X * s ^ 2 - 6 * X * s * θ s + 10 * X * s - 4 * s ^ 2 + 2 * s * θ s - 4 * s) * ef0 + (6 * X ^ 4 * s - 6 * X ^ 3 * s ^ 2 - 8 * X ^ 3 * s + 2 * X ^ 2 * s ^ 2 - 4 * X ^ 2 * s + 6 * X * s ^ 2 + 8 * X * s - 2 * s ^ 2 - 2 * s) * ef1 + (-12 * X ^ 4 + 20 * X ^ 3 - 4 * X ^ 2 * s - 4 * X ^ 2 + 8 * X * s - 4 * X - 4 * s) * es0 + (6 * X ^ 4 - 8 * X ^ 3 - 4 * X ^ 2 + 8 * X - 2) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have hc := congrArg (coeff (m + 5)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
