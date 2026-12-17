import OeisRecurrences.Basic

/-!
# A242781: Expansion of (1 - 2*x - sqrt(1-4*x))/(4*x^2 + sqrt(1-4*x)*(3*x+1) - 5*x + 1).

OEIS conjecture: Conjecture D-finite with recurrence: 3*(n+1)*a(n) -18*n*a(n-1) +2*(11*n-13)*a(n-2) +6*(n-7)*a(n-3) +(7*n-9)*a(n-4) +2*(2*n-7)*a(n-5)=0. - _R. J. Mathar_, Jan 25 2020

The generating function is written with
  s = sqrt(1 - 4*x), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 5;
it fails at n ∈ [2, 3, 4]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A242781_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -4 * X + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : 4 * X ^ 2 * f + 3 * X * s * f - 5 * X * f + s * f + f = -2 * X - s + 1)
    (n : ℕ) (hn : 5 ≤ n) :
    (3*(n : ℚ) + 3) * coeff n f + (-18*(n : ℚ)) * coeff (n - 1) f + (22*(n : ℚ) - 26) * coeff (n - 2) f + (6*(n : ℚ) - 42) * coeff (n - 3) f + (7*(n : ℚ) - 9) * coeff (n - 4) f + (4*(n : ℚ) - 14) * coeff (n - 5) f = 0 := by
  have ef0 : 4 * X ^ 2 * f + 3 * X * s * f - 5 * X * f + 2 * X + s * f + s + f - 1 = 0 := by linear_combination hf
  have ef1 : 8 * X ^ 2 * f + 4 * X ^ 2 * θ f + 3 * X * s * f + 3 * X * s * θ f + 3 * X * θ s * f - 5 * X * f - 5 * X * θ f + 2 * X + s * θ f + θ s * f + θ s + θ f = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 4 * X + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 4 * X + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (2) * (s) ^ 1 * (4 * X ^ 2 + 3 * X * s - 5 * X + s + 1) ^ 2 ≠ 0 := (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (3 * f + 3 * θ f) + X ^ 1 * (-18 * f - 18 * θ f) + X ^ 2 * (18 * f + 22 * θ f) + X ^ 3 * (-24 * f + 6 * θ f) + X ^ 4 * (19 * f + 7 * θ f) + X ^ 5 * (6 * f + 4 * θ f) = -X ^ 4 - 6 * X ^ 3 + 9 * X ^ 2 := by
    have h : ((2) * (s) ^ 1 * (4 * X ^ 2 + 3 * X * s - 5 * X + s + 1) ^ 2) * ((X ^ 0 * (3 * f + 3 * θ f) + X ^ 1 * (-18 * f - 18 * θ f) + X ^ 2 * (18 * f + 22 * θ f) + X ^ 3 * (-24 * f + 6 * θ f) + X ^ 4 * (19 * f + 7 * θ f) + X ^ 5 * (6 * f + 4 * θ f)) - (-X ^ 4 - 6 * X ^ 3 + 9 * X ^ 2)) = 0 := by
      linear_combination (-16 * X ^ 7 * s + 12 * X ^ 6 * s ^ 2 - 24 * X ^ 6 * s * θ s + 20 * X ^ 6 * s + 84 * X ^ 5 * s ^ 2 - 50 * X ^ 5 * s * θ s - 396 * X ^ 5 * s - 142 * X ^ 4 * s ^ 2 - 50 * X ^ 4 * s * θ s + 130 * X ^ 4 * s - 72 * X ^ 3 * s ^ 2 - 144 * X ^ 3 * s * θ s + 136 * X ^ 3 * s + 36 * X ^ 2 * s ^ 2 + 64 * X ^ 2 * s * θ s + 12 * X ^ 2 * s - 36 * X * s ^ 2 + 18 * X * s * θ s - 36 * X * s + 6 * s ^ 2 - 6 * s * θ s + 6 * s) * ef0 + (32 * X ^ 7 * s + 24 * X ^ 6 * s ^ 2 + 16 * X ^ 6 * s + 50 * X ^ 5 * s ^ 2 - 14 * X ^ 5 * s + 50 * X ^ 4 * s ^ 2 + 130 * X ^ 4 * s + 144 * X ^ 3 * s ^ 2 - 352 * X ^ 3 * s - 64 * X ^ 2 * s ^ 2 + 248 * X ^ 2 * s - 18 * X * s ^ 2 - 66 * X * s + 6 * s ^ 2 + 6 * s) * ef1 + (-8 * X ^ 7 + 6 * X ^ 6 * s - 32 * X ^ 6 + 36 * X ^ 5 * s - 40 * X ^ 5 + 54 * X ^ 4 * s - 64 * X ^ 4 - 24 * X ^ 3 * s - 56 * X ^ 3 - 54 * X ^ 2 * s + 96 * X ^ 2 + 36 * X * s - 24 * X - 6 * s) * es0 + (8 * X ^ 7 + 30 * X ^ 6 + 32 * X ^ 5 + 54 * X ^ 4 + 40 * X ^ 3 - 110 * X ^ 2 + 48 * X - 6) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have hc := congrArg (coeff (m + 5)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
