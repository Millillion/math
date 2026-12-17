import OeisRecurrences.Basic

/-!
# A212205: G.f.: ((1+2*x)*sqrt(1-6*x^2+x^4)-1+5*x^2-2*x^3)/(2*x*(1-6*x^2)).

OEIS conjecture: Conjecture D-finite with recurrence: (n+1)*a(n) +2*(n-1)*a(n-1) +6*(-2*n+1)*a(n-2) +12*(-2*n+5)*a(n-3) +(37*n-77)*a(n-4) +2*(37*n-151)*a(n-5) +6*(-n+5)*a(n-6) +12*(-n+7)*a(n-7)=0. - _R. J. Mathar_, Aug 20 2018

The generating function is written with
  s = sqrt(x^4 - 6*x^2 + 1), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 7;
it fails at n ∈ [0, 1, 2, 3, 4, 5, 6]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A212205_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = X ^ 4 - 6 * X ^ 2 + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : -12 * X ^ 3 * f + 2 * X * f = -2 * X ^ 3 + 5 * X ^ 2 + 2 * X * s + s - 1)
    (n : ℕ) (hn : 7 ≤ n) :
    ((n : ℚ) + 1) * coeff n f + (2*(n : ℚ) - 2) * coeff (n - 1) f + (6 - 12*(n : ℚ)) * coeff (n - 2) f + (60 - 24*(n : ℚ)) * coeff (n - 3) f + (37*(n : ℚ) - 77) * coeff (n - 4) f + (74*(n : ℚ) - 302) * coeff (n - 5) f + (30 - 6*(n : ℚ)) * coeff (n - 6) f + (84 - 12*(n : ℚ)) * coeff (n - 7) f = 0 := by
  have ef0 : 144 * X ^ 6 * f - 24 * X ^ 6 + 60 * X ^ 5 + 24 * X ^ 4 * s - 48 * X ^ 4 * f + 4 * X ^ 4 + 12 * X ^ 3 * s - 22 * X ^ 3 - 4 * X ^ 2 * s + 4 * X ^ 2 * f - 2 * X * s + 2 * X = 0 := by linear_combination (-12 * X ^ 3 + 2 * X) * hf + (0) * hs
  have ef1 : 864 * X ^ 6 * f + 144 * X ^ 6 * θ f - 144 * X ^ 6 + 300 * X ^ 5 + 96 * X ^ 4 * s + 24 * X ^ 4 * θ s - 192 * X ^ 4 * f - 48 * X ^ 4 * θ f + 16 * X ^ 4 + 36 * X ^ 3 * s + 12 * X ^ 3 * θ s - 66 * X ^ 3 - 8 * X ^ 2 * s - 4 * X ^ 2 * θ s + 8 * X ^ 2 * f + 4 * X ^ 2 * θ f - 2 * X * s - 2 * X * θ s + 2 * X = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : -X ^ 4 + 6 * X ^ 2 + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : -4 * X ^ 4 + 12 * X ^ 2 + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (32) * (s) ^ 1 * (X) ^ 4 * (6 * X ^ 2 - 1) ^ 4 ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (f + θ f) + X ^ 1 * (2 * θ f) + X ^ 2 * (-18 * f - 12 * θ f) + X ^ 3 * (-12 * f - 24 * θ f) + X ^ 4 * (71 * f + 37 * θ f) + X ^ 5 * (68 * f + 74 * θ f) + X ^ 6 * (-6 * f - 6 * θ f) + X ^ 7 * (-12 * θ f) = -6 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 - 18 * X ^ 3 - 10 * X ^ 2 + 2 * X + 1 := by
    have h : ((32) * (s) ^ 1 * (X) ^ 4 * (6 * X ^ 2 - 1) ^ 4) * ((X ^ 0 * (f + θ f) + X ^ 1 * (2 * θ f) + X ^ 2 * (-18 * f - 12 * θ f) + X ^ 3 * (-12 * f - 24 * θ f) + X ^ 4 * (71 * f + 37 * θ f) + X ^ 5 * (68 * f + 74 * θ f) + X ^ 6 * (-6 * f - 6 * θ f) + X ^ 7 * (-12 * θ f)) - (-6 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 - 18 * X ^ 3 - 10 * X ^ 2 + 2 * X + 1)) = 0 := by
      linear_combination (20736 * X ^ 13 * s + 8640 * X ^ 12 * s - 112896 * X ^ 11 * s - 45216 * X ^ 10 * s + 60096 * X ^ 9 * s + 22992 * X ^ 8 * s - 12160 * X ^ 7 * s - 4344 * X ^ 6 * s + 1056 * X ^ 5 * s + 336 * X ^ 4 * s - 32 * X ^ 3 * s - 8 * X ^ 2 * s) * ef0 + (-3456 * X ^ 13 * s - 1728 * X ^ 12 * s + 22464 * X ^ 11 * s + 11232 * X ^ 10 * s - 14112 * X ^ 9 * s - 7056 * X ^ 8 * s + 3472 * X ^ 7 * s + 1736 * X ^ 6 * s - 384 * X ^ 5 * s - 192 * X ^ 4 * s + 16 * X ^ 3 * s + 8 * X ^ 2 * s) * ef1 + (-165888 * X ^ 17 - 165888 * X ^ 16 + 566784 * X ^ 15 + 608256 * X ^ 14 - 207360 * X ^ 13 - 359424 * X ^ 12 - 3840 * X ^ 11 + 86016 * X ^ 10 + 12160 * X ^ 9 - 9344 * X ^ 8 - 1952 * X ^ 7 + 384 * X ^ 6 + 96 * X ^ 5) * es0 + (41472 * X ^ 17 + 41472 * X ^ 16 - 266112 * X ^ 15 - 276480 * X ^ 14 + 145152 * X ^ 13 + 214272 * X ^ 12 - 16320 * X ^ 11 - 69888 * X ^ 10 - 5920 * X ^ 9 + 11552 * X ^ 8 + 1928 * X ^ 7 - 960 * X ^ 6 - 208 * X ^ 5 + 32 * X ^ 4 + 8 * X ^ 3) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have hc := congrArg (coeff (m + 7)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
