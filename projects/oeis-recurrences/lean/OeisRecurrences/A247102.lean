import OeisRecurrences.Basic

/-!
# A247102: Expansion of g.f. (6*x+2)/(sqrt(-3*x^2-6*x+1)*(4*x^2+4*x)) - (2*x+1)/(2*x^2+2*x).

OEIS conjecture: Conjecture D-finite with recurrence: (n+1)*a(n) +(-2*n-5)*a(n-1) +3*(-8*n+7)*a(n-2) +15*(-2*n+3)*a(n-3) +9*(-n+2)*a(n-4)=0. - _R. J. Mathar_, Jan 25 2020

The generating function is written with
  s = sqrt(-3*x^2 - 6*x + 1), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 4;
it fails at n ∈ [0, 1, 2, 3]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A247102_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -3 * X ^ 2 - 6 * X + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : 2 * X ^ 2 * s * f + 2 * X * s * f = -2 * X * s + 3 * X - s + 1)
    (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℚ) + 1) * coeff n f + (-2*(n : ℚ) - 5) * coeff (n - 1) f + (21 - 24*(n : ℚ)) * coeff (n - 2) f + (45 - 30*(n : ℚ)) * coeff (n - 3) f + (18 - 9*(n : ℚ)) * coeff (n - 4) f = 0 := by
  have ef0 : 12 * X ^ 6 * f + 48 * X ^ 5 * f + 56 * X ^ 4 * f - 4 * X ^ 3 * s ^ 2 + 6 * X ^ 3 * s + 16 * X ^ 3 * f - 6 * X ^ 2 * s ^ 2 + 8 * X ^ 2 * s - 4 * X ^ 2 * f - 2 * X * s ^ 2 + 2 * X * s = 0 := by linear_combination (-2 * X ^ 2 * s - 2 * X * s) * hf + (4 * X ^ 4 * f + 8 * X ^ 3 * f + 4 * X ^ 2 * f) * hs
  have ef1 : 72 * X ^ 6 * f + 12 * X ^ 6 * θ f + 240 * X ^ 5 * f + 48 * X ^ 5 * θ f + 224 * X ^ 4 * f + 56 * X ^ 4 * θ f - 12 * X ^ 3 * s ^ 2 - 8 * X ^ 3 * s * θ s + 18 * X ^ 3 * s + 6 * X ^ 3 * θ s + 48 * X ^ 3 * f + 16 * X ^ 3 * θ f - 12 * X ^ 2 * s ^ 2 - 12 * X ^ 2 * s * θ s + 16 * X ^ 2 * s + 8 * X ^ 2 * θ s - 8 * X ^ 2 * f - 4 * X ^ 2 * θ f - 2 * X * s ^ 2 - 4 * X * s * θ s + 2 * X * s + 2 * X * θ s = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 3 * X ^ 2 + 6 * X + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 6 * X ^ 2 + 6 * X + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (32) * (s) ^ 1 * (X) ^ 4 * (X + 1) ^ 4 * (3 * X ^ 2 + 6 * X - 1) ^ 2 ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (f + θ f) + X ^ 1 * (-7 * f - 2 * θ f) + X ^ 2 * (-27 * f - 24 * θ f) + X ^ 3 * (-45 * f - 30 * θ f) + X ^ 4 * (-18 * f - 9 * θ f) = 9 * X ^ 3 + 15 * X ^ 2 + 6 * X + 2 := by
    have h : ((32) * (s) ^ 1 * (X) ^ 4 * (X + 1) ^ 4 * (3 * X ^ 2 + 6 * X - 1) ^ 2) * ((X ^ 0 * (f + θ f) + X ^ 1 * (-7 * f - 2 * θ f) + X ^ 2 * (-27 * f - 24 * θ f) + X ^ 3 * (-45 * f - 30 * θ f) + X ^ 4 * (-18 * f - 9 * θ f)) - (9 * X ^ 3 + 15 * X ^ 2 + 6 * X + 2)) = 0 := by
      linear_combination (864 * X ^ 10 * s + 5832 * X ^ 9 * s + 14904 * X ^ 8 * s + 17736 * X ^ 7 * s + 9336 * X ^ 6 * s + 1048 * X ^ 5 * s - 536 * X ^ 4 * s - 40 * X ^ 3 * s + 8 * X ^ 2 * s) * ef0 + (-216 * X ^ 10 * s - 1584 * X ^ 9 * s - 4464 * X ^ 8 * s - 6000 * X ^ 7 * s - 3744 * X ^ 6 * s - 656 * X ^ 5 * s + 240 * X ^ 4 * s + 48 * X ^ 3 * s - 8 * X ^ 2 * s) * ef1 + (864 * X ^ 13 * s - 1296 * X ^ 13 + 6912 * X ^ 12 * s - 9936 * X ^ 12 + 23328 * X ^ 11 * s - 31680 * X ^ 11 + 43296 * X ^ 10 * s - 54720 * X ^ 10 + 47712 * X ^ 9 * s - 55392 * X ^ 9 + 30880 * X ^ 8 * s - 32736 * X ^ 8 + 10336 * X ^ 7 * s - 10176 * X ^ 7 + 864 * X ^ 6 * s - 960 * X ^ 6 - 320 * X ^ 5 * s + 240 * X ^ 5 - 32 * X ^ 4 * s + 48 * X ^ 4) * es0 + (-864 * X ^ 13 * s + 648 * X ^ 13 - 7632 * X ^ 12 * s + 5616 * X ^ 12 - 27792 * X ^ 11 * s + 19944 * X ^ 11 - 53952 * X ^ 10 * s + 37440 * X ^ 10 - 59904 * X ^ 9 * s + 39696 * X ^ 9 - 37088 * X ^ 8 * s + 22944 * X ^ 8 - 10464 * X ^ 7 * s + 5648 * X ^ 7 + 320 * X ^ 6 * s - 448 * X ^ 6 + 736 * X ^ 5 * s - 408 * X ^ 5 + 48 * X ^ 4 * s - 16 * X ^ 4 - 16 * X ^ 3 * s + 8 * X ^ 3) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hc := congrArg (coeff (m + 4)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
