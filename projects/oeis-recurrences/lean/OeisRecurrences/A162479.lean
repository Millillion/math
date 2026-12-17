import OeisRecurrences.Basic

/-!
# A162479: Expansion of 1/((1-x)*sqrt(1-4x/(1-x)^4)).

OEIS conjecture: Conjecture D-finite with recurrence: n*a(n) +3*(2-3n)*a(n-1) +2*(7n-13)*a(n-2)+2*(12-5n)*a(n-3) +(5n-16)*a(n-4) +(4-n)*a(n-5)=0. - _R. J. Mathar_, Nov 17 2011

The generating function is written with
  s = sqrt(-4*x/(1 - x)^4 + 1), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 5;
it fails at n ∈ []. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A162479_recurrence (s : ℚ⟦X⟧) (hs : X ^ 4 * s ^ 2 - 4 * X ^ 3 * s ^ 2 + 6 * X ^ 2 * s ^ 2 - 4 * X * s ^ 2 + s ^ 2 = X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 8 * X + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : -X * s * f + s * f = 1)
    (n : ℕ) (hn : 5 ≤ n) :
    ((n : ℚ)) * coeff n f + (6 - 9*(n : ℚ)) * coeff (n - 1) f + (14*(n : ℚ) - 26) * coeff (n - 2) f + (24 - 10*(n : ℚ)) * coeff (n - 3) f + (5*(n : ℚ) - 16) * coeff (n - 4) f + (4 - (n : ℚ)) * coeff (n - 5) f = 0 := by
  have ef0 : -X * s * f + s * f - 1 = 0 := by linear_combination hf
  have ef1 : -X * s * f - X * s * θ f - X * θ s * f + s * θ f + θ s * f = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : X ^ 4 * s ^ 2 - X ^ 4 - 4 * X ^ 3 * s ^ 2 + 4 * X ^ 3 + 6 * X ^ 2 * s ^ 2 - 6 * X ^ 2 - 4 * X * s ^ 2 + 8 * X + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 4 * X ^ 4 * s ^ 2 + 2 * X ^ 4 * s * θ s - 4 * X ^ 4 - 12 * X ^ 3 * s ^ 2 - 8 * X ^ 3 * s * θ s + 12 * X ^ 3 + 12 * X ^ 2 * s ^ 2 + 12 * X ^ 2 * s * θ s - 12 * X ^ 2 - 4 * X * s ^ 2 - 8 * X * s * θ s + 8 * X + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (2) * (s) ^ 3 * (X - 1) ^ 10 ≠ 0 := (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (θ f) + X ^ 1 * (-3 * f - 9 * θ f) + X ^ 2 * (2 * f + 14 * θ f) + X ^ 3 * (-6 * f - 10 * θ f) + X ^ 4 * (4 * f + 5 * θ f) + X ^ 5 * (-f - θ f) = 0 := by
    have h : ((2) * (s) ^ 3 * (X - 1) ^ 10) * ((X ^ 0 * (θ f) + X ^ 1 * (-3 * f - 9 * θ f) + X ^ 2 * (2 * f + 14 * θ f) + X ^ 3 * (-6 * f - 10 * θ f) + X ^ 4 * (4 * f + 5 * θ f) + X ^ 5 * (-f - θ f)) - (0)) = 0 := by
      linear_combination (-2 * X ^ 14 * s * θ s + 28 * X ^ 13 * s * θ s - 182 * X ^ 12 * s * θ s + 12 * X ^ 11 * s ^ 2 + 736 * X ^ 11 * s * θ s - 104 * X ^ 10 * s ^ 2 - 2082 * X ^ 10 * s * θ s + 396 * X ^ 9 * s ^ 2 + 4364 * X ^ 9 * s * θ s - 864 * X ^ 8 * s ^ 2 - 6966 * X ^ 8 * s * θ s + 1176 * X ^ 7 * s ^ 2 + 8544 * X ^ 7 * s * θ s - 1008 * X ^ 6 * s ^ 2 - 8022 * X ^ 6 * s * θ s + 504 * X ^ 5 * s ^ 2 + 5684 * X ^ 5 * s * θ s - 96 * X ^ 4 * s ^ 2 - 2962 * X ^ 4 * s * θ s - 36 * X ^ 3 * s ^ 2 + 1088 * X ^ 3 * s * θ s + 24 * X ^ 2 * s ^ 2 - 262 * X ^ 2 * s * θ s - 4 * X * s ^ 2 + 36 * X * s * θ s - 2 * s * θ s) * ef0 + (2 * X ^ 14 * s ^ 2 - 28 * X ^ 13 * s ^ 2 + 182 * X ^ 12 * s ^ 2 - 736 * X ^ 11 * s ^ 2 + 2082 * X ^ 10 * s ^ 2 - 4364 * X ^ 9 * s ^ 2 + 6966 * X ^ 8 * s ^ 2 - 8544 * X ^ 7 * s ^ 2 + 8022 * X ^ 6 * s ^ 2 - 5684 * X ^ 5 * s ^ 2 + 2962 * X ^ 4 * s ^ 2 - 1088 * X ^ 3 * s ^ 2 + 262 * X ^ 2 * s ^ 2 - 36 * X * s ^ 2 + 2 * s ^ 2) * ef1 + (4 * X ^ 10 - 36 * X ^ 9 + 144 * X ^ 8 - 340 * X ^ 7 + 528 * X ^ 6 - 564 * X ^ 5 + 416 * X ^ 4 - 204 * X ^ 3 + 60 * X ^ 2 - 8 * X) * es0 + (-X ^ 10 + 10 * X ^ 9 - 45 * X ^ 8 + 124 * X ^ 7 - 234 * X ^ 6 + 312 * X ^ 5 - 290 * X ^ 4 + 180 * X ^ 3 - 69 * X ^ 2 + 14 * X - 1) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have hc := congrArg (coeff (m + 5)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
