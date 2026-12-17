import OeisRecurrences.Basic

/-!
# A244886: G.f.: (1-x+sqrt(1-2*x-3*x^2))/(1-3*x+x^2+x^3+(1-x^2)*sqrt(1-2*x-3*x^2)).

OEIS conjecture: Conjecture D-finite with recurrence: n*a(n) +(-5*n+3)*a(n-1) +2*(n)*a(n-2) +(13*n-30)*a(n-3) +3*(-1)*a(n-4) +(-8*n+21)*a(n-5) +3*(-n+3)*a(n-6)=0. - _R. J. Mathar_, Jan 24 2020

The generating function is written with
  s = sqrt(-3*x^2 - 2*x + 1), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 6;
it fails at n ∈ [1, 2, 3, 4]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A244886_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -3 * X ^ 2 - 2 * X + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : X ^ 3 * f - X ^ 2 * s * f + X ^ 2 * f - 3 * X * f + s * f + f = -X + s + 1)
    (n : ℕ) (hn : 6 ≤ n) :
    ((n : ℚ)) * coeff n f + (3 - 5*(n : ℚ)) * coeff (n - 1) f + (2*(n : ℚ)) * coeff (n - 2) f + (13*(n : ℚ) - 30) * coeff (n - 3) f + (-3) * coeff (n - 4) f + (21 - 8*(n : ℚ)) * coeff (n - 5) f + (9 - 3*(n : ℚ)) * coeff (n - 6) f = 0 := by
  have ef0 : X ^ 3 * f - X ^ 2 * s * f + X ^ 2 * f - 3 * X * f + X + s * f - s + f - 1 = 0 := by linear_combination hf
  have ef1 : 3 * X ^ 3 * f + X ^ 3 * θ f - 2 * X ^ 2 * s * f - X ^ 2 * s * θ f - X ^ 2 * θ s * f + 2 * X ^ 2 * f + X ^ 2 * θ f - 3 * X * f - 3 * X * θ f + X + s * θ f + θ s * f - θ s + θ f = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 3 * X ^ 2 + 2 * X + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 6 * X ^ 2 + 2 * X + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (2) * (s) ^ 1 * (X - 1) ^ 2 * (X ^ 2 - X * s + 2 * X - s - 1) ^ 2 ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (θ f) + X ^ 1 * (-2 * f - 5 * θ f) + X ^ 2 * (4 * f + 2 * θ f) + X ^ 3 * (9 * f + 13 * θ f) + X ^ 4 * (-3 * f) + X ^ 5 * (-19 * f - 8 * θ f) + X ^ 6 * (-9 * f - 3 * θ f) = 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 - X := by
    have h : ((2) * (s) ^ 1 * (X - 1) ^ 2 * (X ^ 2 - X * s + 2 * X - s - 1) ^ 2) * ((X ^ 0 * (θ f) + X ^ 1 * (-2 * f - 5 * θ f) + X ^ 2 * (4 * f + 2 * θ f) + X ^ 3 * (9 * f + 13 * θ f) + X ^ 4 * (-3 * f) + X ^ 5 * (-19 * f - 8 * θ f) + X ^ 6 * (-9 * f - 3 * θ f)) - (3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 - X)) = 0 := by
      linear_combination (6 * X ^ 8 * s ^ 2 - 6 * X ^ 8 * s * θ s + 4 * X ^ 8 * s + 6 * X ^ 7 * s ^ 2 - 16 * X ^ 7 * s * θ s + 24 * X ^ 7 * s - 12 * X ^ 6 * s ^ 2 + 6 * X ^ 6 * s * θ s - 18 * X ^ 6 * s - 4 * X ^ 5 * s ^ 2 + 42 * X ^ 5 * s * θ s - 58 * X ^ 5 * s - 6 * X ^ 4 * s ^ 2 + 4 * X ^ 4 * s * θ s + 44 * X ^ 4 * s + 2 * X ^ 3 * s ^ 2 - 36 * X ^ 3 * s * θ s + 16 * X ^ 3 * s + 12 * X ^ 2 * s ^ 2 - 2 * X ^ 2 * s * θ s - 14 * X ^ 2 * s - 4 * X * s ^ 2 + 10 * X * s * θ s + 2 * X * s - 2 * s * θ s) * ef0 + (-6 * X ^ 9 * s + 6 * X ^ 8 * s ^ 2 - 22 * X ^ 8 * s + 16 * X ^ 7 * s ^ 2 + 2 * X ^ 7 * s - 6 * X ^ 6 * s ^ 2 + 68 * X ^ 6 * s - 42 * X ^ 5 * s ^ 2 + 14 * X ^ 5 * s - 4 * X ^ 4 * s ^ 2 - 84 * X ^ 4 * s + 36 * X ^ 3 * s ^ 2 + 6 * X ^ 3 * s + 2 * X ^ 2 * s ^ 2 + 36 * X ^ 2 * s - 10 * X * s ^ 2 - 16 * X * s + 2 * s ^ 2 + 2 * s) * ef1 + (12 * X ^ 8 + 16 * X ^ 7 - 2 * X ^ 6 * s - 32 * X ^ 6 + 10 * X ^ 5 * s - 36 * X ^ 5 - 8 * X ^ 4 * s + 40 * X ^ 4 - 8 * X ^ 3 * s + 4 * X ^ 3 + 10 * X ^ 2 * s - 4 * X ^ 2 - 2 * X * s) * es0 + (-6 * X ^ 8 - 10 * X ^ 7 + 16 * X ^ 6 + 26 * X ^ 5 - 22 * X ^ 4 - 14 * X ^ 3 + 12 * X ^ 2 - 2 * X) * es1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hc := congrArg (coeff (m + 6)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
