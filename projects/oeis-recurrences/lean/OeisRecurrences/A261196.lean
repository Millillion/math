import OeisRecurrences.Basic

/-!
# A261196: Expansion of sqrt(8*x + sqrt(1 + 64*x^2)).

OEIS conjecture: Conjecture D-finite with recurrence: n*(n-1)*a(n) +(n-1)*(n-2)*a(n-1) +16*(2*n-3)*(2*n-5)*a(n-2) +16*(2*n-5)*(2*n-7)*a(n-3)=0. - _R. J. Mathar_, Jun 07 2016

The generating function is written with
  s = sqrt(64*x^2 + 1), the branch with s(0) = 1
  t = sqrt(8*x + sqrt(64*x^2 + 1)), the branch with t(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 3;
it fails at n ∈ []. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A261196_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = 64 * X ^ 2 + 1) (hs0 : constantCoeff s = 1) (t : ℚ⟦X⟧) (ht : t ^ 2 = 8 * X + s) (ht0 : constantCoeff t = 1) (f : ℚ⟦X⟧) (hf : f = t)
    (n : ℕ) (hn : 3 ≤ n) :
    ((n : ℚ)^2 - (n : ℚ)) * coeff n f + ((n : ℚ)^2 - 3*(n : ℚ) + 2) * coeff (n - 1) f + (64*(n : ℚ)^2 - 256*(n : ℚ) + 240) * coeff (n - 2) f + (64*(n : ℚ)^2 - 384*(n : ℚ) + 560) * coeff (n - 3) f = 0 := by
  have ef0 : -t + f = 0 := by linear_combination hf
  have ef1 : -θ t + θ f = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have ef2 : -θ (θ t) + θ (θ f) = 0 := by
    have h := congrArg θ ef1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : -64 * X ^ 2 + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : -128 * X ^ 2 + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es2 : -256 * X ^ 2 + 2 * s * θ (θ s) + 2 * θ s ^ 2 = 0 := by
    have h := congrArg θ es1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have et0 : -8 * X - s + t ^ 2 = 0 := by linear_combination ht
  have et1 : -8 * X - θ s + 2 * t * θ t = 0 := by
    have h := congrArg θ et0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have et2 : -8 * X - θ (θ s) + 2 * t * θ (θ t) + 2 * θ t ^ 2 = 0 := by
    have h := congrArg θ et1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (64) * (s) ^ 3 * (t) ^ 3 ≠ 0 := (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, ht0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, ht0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (-θ f + θ (θ f)) + X ^ 1 * (-θ f + θ (θ f)) + X ^ 2 * (-16 * f + 64 * θ (θ f)) + X ^ 3 * (-16 * f + 64 * θ (θ f)) = 0 := by
    have h : ((64) * (s) ^ 3 * (t) ^ 3) * ((X ^ 0 * (-θ f + θ (θ f)) + X ^ 1 * (-θ f + θ (θ f)) + X ^ 2 * (-16 * f + 64 * θ (θ f)) + X ^ 3 * (-16 * f + 64 * θ (θ f))) - (0)) = 0 := by
      linear_combination (-1024 * X ^ 3 * s ^ 3 * t ^ 3 - 1024 * X ^ 2 * s ^ 3 * t ^ 3) * ef0 + (-64 * X * s ^ 3 * t ^ 3 - 64 * s ^ 3 * t ^ 3) * ef1 + (4096 * X ^ 3 * s ^ 3 * t ^ 3 + 4096 * X ^ 2 * s ^ 3 * t ^ 3 + 64 * X * s ^ 3 * t ^ 3 + 64 * s ^ 3 * t ^ 3) * ef2 + (1048576 * X ^ 6 + 196608 * X ^ 5 * s + 1048576 * X ^ 5 + 196608 * X ^ 4 * s - 1024 * X ^ 3 * s ^ 3 - 1024 * X ^ 2 * s ^ 3) * es0 + (-524288 * X ^ 6 - 98304 * X ^ 5 * s - 524288 * X ^ 5 - 8192 * X ^ 4 * s ^ 2 - 8192 * X ^ 4 * s * θ s - 98304 * X ^ 4 * s - 8192 * X ^ 4 - 1536 * X ^ 3 * s ^ 2 * θ s - 8192 * X ^ 3 * s ^ 2 - 8192 * X ^ 3 * s * θ s - 1536 * X ^ 3 * s - 8192 * X ^ 3 - 1536 * X ^ 2 * s ^ 2 * θ s - 256 * X ^ 2 * s ^ 2 - 128 * X ^ 2 * s * θ s - 1536 * X ^ 2 * s - 16 * X * s ^ 3 - 24 * X * s ^ 2 * θ s - 256 * X * s ^ 2 - 128 * X * s * θ s - 16 * s ^ 3 - 24 * s ^ 2 * θ s) * es1 + (8192 * X ^ 4 * s ^ 2 + 1024 * X ^ 3 * s ^ 3 + 8192 * X ^ 3 * s ^ 2 + 1024 * X ^ 2 * s ^ 3 + 128 * X ^ 2 * s ^ 2 + 16 * X * s ^ 3 + 128 * X * s ^ 2 + 16 * s ^ 3) * es2 + (8192 * X ^ 4 * s ^ 3 - 1024 * X ^ 3 * s ^ 4 + 2048 * X ^ 3 * s ^ 3 * θ (θ s) - 1024 * X ^ 3 * s ^ 3 * t ^ 2 + 8192 * X ^ 3 * s ^ 3 - 1024 * X ^ 2 * s ^ 4 + 2048 * X ^ 2 * s ^ 3 * θ (θ s) - 1024 * X ^ 2 * s ^ 3 * t ^ 2 - 32 * X * s ^ 3 * θ s + 32 * X * s ^ 3 * θ (θ s) - 32 * s ^ 3 * θ s + 32 * s ^ 3 * θ (θ s)) * et0 + (-8192 * X ^ 4 * s ^ 3 - 1024 * X ^ 3 * s ^ 3 * θ s - 2048 * X ^ 3 * s ^ 3 * t * θ t - 8192 * X ^ 3 * s ^ 3 - 1024 * X ^ 2 * s ^ 3 * θ s - 2048 * X ^ 2 * s ^ 3 * t * θ t - 128 * X ^ 2 * s ^ 3 - 16 * X * s ^ 3 * θ s - 32 * X * s ^ 3 * t ^ 2 - 32 * X * s ^ 3 * t * θ t - 128 * X * s ^ 3 - 16 * s ^ 3 * θ s - 32 * s ^ 3 * t ^ 2 - 32 * s ^ 3 * t * θ t) * et1 + (2048 * X ^ 3 * s ^ 3 * t ^ 2 + 2048 * X ^ 2 * s ^ 3 * t ^ 2 + 32 * X * s ^ 3 * t ^ 2 + 32 * s ^ 3 * t ^ 2) * et2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hc := congrArg (coeff (m + 3)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
