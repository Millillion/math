import OeisRecurrences.Basic

/-!
# A190788: Expansion of ((x-1)*sqrt(1-4*x^2))/((x-1)*sqrt(1-4*x^2)+x).

OEIS conjecture: Conjecture D-finite with recurrence: (-n+1)*a(n) +(3*n-5)*a(n-1) +2*(3*n-7)*a(n-2) +4*(-6*n+19)*a(n-3) +4*(n-3)*a(n-4) +4*(11*n-53)*a(n-5) +16*(-3*n+16)*a(n-6) +16*(n-6)*a(n-7)=0. - _R. J. Mathar_, Nov 28 2013

The generating function is written with
  s = sqrt(1 - 4*x^2), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 8;
it fails at n ∈ [0, 1, 2, 3, 4, 5, 6, 7]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A190788_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -4 * X ^ 2 + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : X * s * f + X * f - s * f = X * s - s)
    (n : ℕ) (hn : 8 ≤ n) :
    (1 - (n : ℚ)) * coeff n f + (3*(n : ℚ) - 5) * coeff (n - 1) f + (6*(n : ℚ) - 14) * coeff (n - 2) f + (76 - 24*(n : ℚ)) * coeff (n - 3) f + (4*(n : ℚ) - 12) * coeff (n - 4) f + (44*(n : ℚ) - 212) * coeff (n - 5) f + (256 - 48*(n : ℚ)) * coeff (n - 6) f + (16*(n : ℚ) - 96) * coeff (n - 7) f = 0 := by
  have ef0 : X * s * f - X * s + X * f - s * f + s = 0 := by linear_combination hf
  have ef1 : X * s * f + X * s * θ f - X * s + X * θ s * f - X * θ s + X * f + X * θ f - s * θ f - θ s * f + θ s = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 4 * X ^ 2 + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 8 * X ^ 2 + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (2) * (s) ^ 1 * (X * s + X - s) ^ 2 ≠ 0 := (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (f - θ f) + X ^ 1 * (-2 * f + 3 * θ f) + X ^ 2 * (-2 * f + 6 * θ f) + X ^ 3 * (4 * f - 24 * θ f) + X ^ 4 * (4 * f + 4 * θ f) + X ^ 5 * (8 * f + 44 * θ f) + X ^ 6 * (-32 * f - 48 * θ f) + X ^ 7 * (16 * f + 16 * θ f) = 16 * X ^ 7 - 32 * X ^ 6 + 12 * X ^ 5 + 4 * X ^ 4 + 4 * X ^ 3 - 3 * X ^ 2 - 2 * X + 1 := by
    have h : ((2) * (s) ^ 1 * (X * s + X - s) ^ 2) * ((X ^ 0 * (f - θ f) + X ^ 1 * (-2 * f + 3 * θ f) + X ^ 2 * (-2 * f + 6 * θ f) + X ^ 3 * (4 * f - 24 * θ f) + X ^ 4 * (4 * f + 4 * θ f) + X ^ 5 * (8 * f + 44 * θ f) + X ^ 6 * (-32 * f - 48 * θ f) + X ^ 7 * (16 * f + 16 * θ f)) - (16 * X ^ 7 - 32 * X ^ 6 + 12 * X ^ 5 + 4 * X ^ 4 + 4 * X ^ 3 - 3 * X ^ 2 - 2 * X + 1)) = 0 := by
      linear_combination (-32 * X ^ 8 * s * θ s + 128 * X ^ 7 * s * θ s + 32 * X ^ 7 * s - 8 * X ^ 6 * s ^ 2 - 184 * X ^ 6 * s * θ s - 72 * X ^ 6 * s - 16 * X ^ 5 * s ^ 2 + 80 * X ^ 5 * s * θ s + 48 * X ^ 4 * s ^ 2 + 56 * X ^ 4 * s * θ s + 56 * X ^ 4 * s - 24 * X ^ 3 * s ^ 2 - 60 * X ^ 3 * s * θ s - 16 * X ^ 3 * s - 6 * X ^ 2 * s ^ 2 + 6 * X ^ 2 * s * θ s - 10 * X ^ 2 * s + 8 * X * s ^ 2 + 8 * X * s * θ s + 4 * X * s - 2 * s ^ 2 - 2 * s * θ s) * ef0 + (32 * X ^ 8 * s ^ 2 + 32 * X ^ 8 * s - 128 * X ^ 7 * s ^ 2 - 96 * X ^ 7 * s + 184 * X ^ 6 * s ^ 2 + 88 * X ^ 6 * s - 80 * X ^ 5 * s ^ 2 + 8 * X ^ 5 * s - 56 * X ^ 4 * s ^ 2 - 48 * X ^ 4 * s + 60 * X ^ 3 * s ^ 2 + 12 * X ^ 3 * s - 6 * X ^ 2 * s ^ 2 + 6 * X ^ 2 * s - 8 * X * s ^ 2 - 2 * X * s + 2 * s ^ 2) * ef1 + (-32 * X ^ 9 + 128 * X ^ 8 - 8 * X ^ 7 * s - 192 * X ^ 7 + 16 * X ^ 6 * s + 112 * X ^ 6 - 8 * X ^ 5 * s + 8 * X ^ 5 + 2 * X ^ 4 * s - 32 * X ^ 4 - 4 * X ^ 3 * s + 8 * X ^ 3 + 2 * X ^ 2 * s) * es0 + (16 * X ^ 9 - 64 * X ^ 8 + 92 * X ^ 7 - 40 * X ^ 6 - 28 * X ^ 5 + 30 * X ^ 4 - 3 * X ^ 3 - 4 * X ^ 2 + X) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have hc := congrArg (coeff (m + 8)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
