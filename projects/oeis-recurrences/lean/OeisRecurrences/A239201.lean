import OeisRecurrences.Basic

/-!
# A239201: Expansion of -(x * sqrt(5*x^2 -6*x +1) -2*x^3 +3*x^2 -x) / ((3*x^2 -4*x +1) * sqrt(5*x^2 -6*x +1) +5*x^3 -11*x^2 +7*x -1).

OEIS conjecture: Conjecture D-finite with recurrence: (-n+1)*a(n) +(7*n-11)*a(n-1) +(-11*n+25)*a(n-2) +5*(n-3)*a(n-3)=0. - _R. J. Mathar_, Oct 07 2016

The generating function is written with
  s = sqrt(5*x^2 - 6*x + 1), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 3;
it fails at n ∈ [2]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A239201_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = 5 * X ^ 2 - 6 * X + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : 5 * X ^ 3 * f + 3 * X ^ 2 * s * f - 11 * X ^ 2 * f - 4 * X * s * f + 7 * X * f + s * f - f = 2 * X ^ 3 - 3 * X ^ 2 - X * s + X)
    (n : ℕ) (hn : 3 ≤ n) :
    (1 - (n : ℚ)) * coeff n f + (7*(n : ℚ) - 11) * coeff (n - 1) f + (25 - 11*(n : ℚ)) * coeff (n - 2) f + (5*(n : ℚ) - 15) * coeff (n - 3) f = 0 := by
  have ef0 : -20 * X ^ 6 * f - 10 * X ^ 6 + 6 * X ^ 5 * s + 64 * X ^ 5 * f + 37 * X ^ 5 - 12 * X ^ 4 * s - 72 * X ^ 4 * f - 52 * X ^ 4 - 3 * X ^ 3 * s ^ 2 + 6 * X ^ 3 * s + 32 * X ^ 3 * f + 34 * X ^ 3 + 4 * X ^ 2 * s ^ 2 - 4 * X ^ 2 * f - 10 * X ^ 2 - X * s ^ 2 + X = 0 := by linear_combination (5 * X ^ 3 - 3 * X ^ 2 * s - 11 * X ^ 2 + 4 * X * s + 7 * X - s - 1) * hf + (9 * X ^ 4 * f - 24 * X ^ 3 * f + 22 * X ^ 2 * f - 8 * X * f + f) * hs
  have ef1 : -120 * X ^ 6 * f - 20 * X ^ 6 * θ f - 60 * X ^ 6 + 30 * X ^ 5 * s + 6 * X ^ 5 * θ s + 320 * X ^ 5 * f + 64 * X ^ 5 * θ f + 185 * X ^ 5 - 48 * X ^ 4 * s - 12 * X ^ 4 * θ s - 288 * X ^ 4 * f - 72 * X ^ 4 * θ f - 208 * X ^ 4 - 9 * X ^ 3 * s ^ 2 - 6 * X ^ 3 * s * θ s + 18 * X ^ 3 * s + 6 * X ^ 3 * θ s + 96 * X ^ 3 * f + 32 * X ^ 3 * θ f + 102 * X ^ 3 + 8 * X ^ 2 * s ^ 2 + 8 * X ^ 2 * s * θ s - 8 * X ^ 2 * f - 4 * X ^ 2 * θ f - 20 * X ^ 2 - X * s ^ 2 - 2 * X * s * θ s + X = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : -5 * X ^ 2 + 6 * X + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : -10 * X ^ 2 + 6 * X + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (32) * (s) ^ 1 * (5 * X - 1) ^ 2 * (X) ^ 4 * (X - 1) ^ 6 ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (f - θ f) + X ^ 1 * (-4 * f + 7 * θ f) + X ^ 2 * (3 * f - 11 * θ f) + X ^ 3 * (5 * θ f) = X ^ 2 := by
    have h : ((32) * (s) ^ 1 * (5 * X - 1) ^ 2 * (X) ^ 4 * (X - 1) ^ 6) * ((X ^ 0 * (f - θ f) + X ^ 1 * (-4 * f + 7 * θ f) + X ^ 2 * (3 * f - 11 * θ f) + X ^ 3 * (5 * θ f)) - (X ^ 2)) = 0 := by
      linear_combination (1200 * X ^ 9 * s - 5960 * X ^ 8 * s + 12144 * X ^ 7 * s - 13000 * X ^ 6 * s + 7760 * X ^ 5 * s - 2520 * X ^ 4 * s + 400 * X ^ 3 * s - 24 * X ^ 2 * s) * ef0 + (-200 * X ^ 9 * s + 1080 * X ^ 8 * s - 2408 * X ^ 7 * s + 2840 * X ^ 6 * s - 1880 * X ^ 5 * s + 680 * X ^ 4 * s - 120 * X ^ 3 * s + 8 * X ^ 2 * s) * ef1 + (-1200 * X ^ 14 + 8160 * X ^ 13 + 1800 * X ^ 12 * s - 23904 * X ^ 12 - 11360 * X ^ 11 * s + 39264 * X ^ 11 + 30960 * X ^ 10 * s - 39360 * X ^ 10 - 47632 * X ^ 9 * s + 24480 * X ^ 9 + 45376 * X ^ 8 * s - 9120 * X ^ 8 - 27600 * X ^ 7 * s + 1824 * X ^ 7 + 10640 * X ^ 6 * s - 144 * X ^ 6 - 2480 * X ^ 5 * s + 312 * X ^ 4 * s - 16 * X ^ 3 * s) * es0 + (600 * X ^ 14 - 4440 * X ^ 13 - 600 * X ^ 12 * s + 14304 * X ^ 12 + 4040 * X ^ 11 * s - 26208 * X ^ 11 - 11744 * X ^ 10 * s + 29904 * X ^ 10 + 19232 * X ^ 9 * s - 21840 * X ^ 9 - 19408 * X ^ 8 * s + 10080 * X ^ 8 + 12400 * X ^ 7 * s - 2784 * X ^ 7 - 4960 * X ^ 6 * s + 408 * X ^ 6 + 1184 * X ^ 5 * s - 24 * X ^ 5 - 152 * X ^ 4 * s + 8 * X ^ 3 * s) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hc := congrArg (coeff (m + 3)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
