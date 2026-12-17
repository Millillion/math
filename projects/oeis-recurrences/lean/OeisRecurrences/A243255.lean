import OeisRecurrences.Basic

/-!
# A243255: Expansion of 1/2 - (1/2)*(sqrt((2*sqrt(-3*x^2 - 2*x + 1) + 3*x - 2)/x)).

OEIS conjecture: Conjecture D-finite with recurrence: 2*n*(2*n+1)*a(n) + (-65*n^2+119*n-42)*a(n-1) + 3*(97*n^2-373*n+342)*a(n-2) - 9*(23*n-68)*(n-3)*a(n-3) - 567*(n-3)*(n-4)*a(n-4) = 0. - _R. J. Mathar_, Jul 15 2017

The generating function is written with
  s = sqrt(-3*x^2 - 2*x + 1), the branch with s(0) = 1
  t = sqrt((3*x + 2*sqrt(-3*x^2 - 2*x + 1) - 2)/x), the branch with t(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 4;
it fails at n ∈ [1, 2]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A243255_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -3 * X ^ 2 - 2 * X + 1) (hs0 : constantCoeff s = 1) (t : ℚ⟦X⟧) (ht : X * t ^ 2 = 3 * X + 2 * s - 2) (ht0 : constantCoeff t = 1) (f : ℚ⟦X⟧) (hf : 2 * f = -t + 1)
    (n : ℕ) (hn : 4 ≤ n) :
    (4*(n : ℚ)^2 + 2*(n : ℚ)) * coeff n f + (-65*(n : ℚ)^2 + 119*(n : ℚ) - 42) * coeff (n - 1) f + (291*(n : ℚ)^2 - 1119*(n : ℚ) + 1026) * coeff (n - 2) f + (-207*(n : ℚ)^2 + 1233*(n : ℚ) - 1836) * coeff (n - 3) f + (-567*(n : ℚ)^2 + 3969*(n : ℚ) - 6804) * coeff (n - 4) f = 0 := by
  have ef0 : t + 2 * f - 1 = 0 := by linear_combination hf
  have ef1 : θ t + 2 * θ f = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have ef2 : θ (θ t) + 2 * θ (θ f) = 0 := by
    have h := congrArg θ ef1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 3 * X ^ 2 + 2 * X + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 6 * X ^ 2 + 2 * X + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es2 : 12 * X ^ 2 + 2 * X + 2 * s * θ (θ s) + 2 * θ s ^ 2 = 0 := by
    have h := congrArg θ es1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have et0 : X * t ^ 2 - 3 * X - 2 * s + 2 = 0 := by linear_combination ht
  have et1 : X * t ^ 2 + 2 * X * t * θ t - 3 * X - 2 * θ s = 0 := by
    have h := congrArg θ et0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have et2 : X * t ^ 2 + 4 * X * t * θ t + 2 * X * t * θ (θ t) + 2 * X * θ t ^ 2 - 3 * X - 2 * θ (θ s) = 0 := by
    have h := congrArg θ et1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (512) * (s) ^ 3 * (t) ^ 3 * (X) ^ 6 ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, ht0, constantCoeff_ofNat])))) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, ht0, constantCoeff_ofNat])))) (pow_ne_zero _ X_ne_zero))
  have key : X ^ 0 * (2 * θ f + 4 * θ (θ f)) + X ^ 1 * (12 * f - 11 * θ f - 65 * θ (θ f)) + X ^ 2 * (-48 * f + 45 * θ f + 291 * θ (θ f)) + X ^ 3 * (-9 * θ f - 207 * θ (θ f)) + X ^ 4 * (-567 * θ f - 567 * θ (θ f)) = -24 * X ^ 2 + 6 * X := by
    have h : ((512) * (s) ^ 3 * (t) ^ 3 * (X) ^ 6) * ((X ^ 0 * (2 * θ f + 4 * θ (θ f)) + X ^ 1 * (12 * f - 11 * θ f - 65 * θ (θ f)) + X ^ 2 * (-48 * f + 45 * θ f + 291 * θ (θ f)) + X ^ 3 * (-9 * θ f - 207 * θ (θ f)) + X ^ 4 * (-567 * θ f - 567 * θ (θ f))) - (-24 * X ^ 2 + 6 * X)) = 0 := by
      linear_combination (-12288 * X ^ 8 * s ^ 3 * t ^ 3 + 3072 * X ^ 7 * s ^ 3 * t ^ 3) * ef0 + (-145152 * X ^ 10 * s ^ 3 * t ^ 3 - 2304 * X ^ 9 * s ^ 3 * t ^ 3 + 11520 * X ^ 8 * s ^ 3 * t ^ 3 - 2816 * X ^ 7 * s ^ 3 * t ^ 3 + 512 * X ^ 6 * s ^ 3 * t ^ 3) * ef1 + (-145152 * X ^ 10 * s ^ 3 * t ^ 3 - 52992 * X ^ 9 * s ^ 3 * t ^ 3 + 74496 * X ^ 8 * s ^ 3 * t ^ 3 - 16640 * X ^ 7 * s ^ 3 * t ^ 3 + 1024 * X ^ 6 * s ^ 3 * t ^ 3) * ef2 + (-1306368 * X ^ 11 - 1306368 * X ^ 10 * s + 393984 * X ^ 10 - 476928 * X ^ 9 * s + 407808 * X ^ 9 - 145152 * X ^ 8 * s ^ 3 + 442368 * X ^ 8 * s ^ 2 + 89856 * X ^ 8 * s - 34560 * X ^ 8 + 48384 * X ^ 7 * s ^ 3 - 138240 * X ^ 7 * s ^ 2 + 25344 * X ^ 7 * s - 19968 * X ^ 7 - 2304 * X ^ 6 * s ^ 3 + 9216 * X ^ 6 * s ^ 2 - 3072 * X ^ 6 * s + 2048 * X ^ 6 - 1280 * X ^ 5 * s ^ 3 + 1024 * X ^ 5 * s ^ 2) * es0 + (653184 * X ^ 11 + 653184 * X ^ 10 * s + 20736 * X ^ 10 - 217728 * X ^ 9 * s ^ 2 - 217728 * X ^ 9 * s * θ s + 456192 * X ^ 9 * s - 559872 * X ^ 9 - 217728 * X ^ 8 * s ^ 2 * θ s - 155520 * X ^ 8 * s ^ 2 + 65664 * X ^ 8 * s * θ s - 255744 * X ^ 8 * s + 133632 * X ^ 8 - 50688 * X ^ 7 * s ^ 3 - 79488 * X ^ 7 * s ^ 2 * θ s + 256896 * X ^ 7 * s ^ 2 + 164736 * X ^ 7 * s * θ s - 36864 * X ^ 7 * s + 44928 * X ^ 7 + 62976 * X ^ 6 * s ^ 3 + 111744 * X ^ 6 * s ^ 2 * θ s - 108672 * X ^ 6 * s ^ 2 - 99456 * X ^ 6 * s * θ s + 20352 * X ^ 6 * s - 15104 * X ^ 6 - 13824 * X ^ 5 * s ^ 3 - 24960 * X ^ 5 * s ^ 2 * θ s + 16128 * X ^ 5 * s ^ 2 + 18176 * X ^ 5 * s * θ s - 1536 * X ^ 5 * s + 1024 * X ^ 5 + 512 * X ^ 4 * s ^ 3 + 1536 * X ^ 4 * s ^ 2 * θ s - 512 * X ^ 4 * s ^ 2 - 1024 * X ^ 4 * s * θ s) * es1 + (217728 * X ^ 9 * s ^ 2 + 145152 * X ^ 8 * s ^ 3 - 65664 * X ^ 8 * s ^ 2 + 52992 * X ^ 7 * s ^ 3 - 164736 * X ^ 7 * s ^ 2 - 74496 * X ^ 6 * s ^ 3 + 99456 * X ^ 6 * s ^ 2 + 16640 * X ^ 5 * s ^ 3 - 18176 * X ^ 5 * s ^ 2 - 1024 * X ^ 4 * s ^ 3 + 1024 * X ^ 4 * s ^ 2) * es2 + (-36288 * X ^ 9 * s ^ 3 * t ^ 2 + 108864 * X ^ 9 * s ^ 3 - 72576 * X ^ 8 * s ^ 4 + 145152 * X ^ 8 * s ^ 3 * θ (θ s) + 12096 * X ^ 8 * s ^ 3 * t ^ 2 + 112320 * X ^ 8 * s ^ 3 + 24192 * X ^ 7 * s ^ 4 - 50688 * X ^ 7 * s ^ 3 * θ s + 52992 * X ^ 7 * s ^ 3 * θ (θ s) - 576 * X ^ 7 * s ^ 3 * t ^ 2 - 43200 * X ^ 7 * s ^ 3 - 1152 * X ^ 6 * s ^ 4 + 62976 * X ^ 6 * s ^ 3 * θ s - 74496 * X ^ 6 * s ^ 3 * θ (θ s) - 320 * X ^ 6 * s ^ 3 * t ^ 2 + 4416 * X ^ 6 * s ^ 3 - 640 * X ^ 5 * s ^ 4 - 13824 * X ^ 5 * s ^ 3 * θ s + 16640 * X ^ 5 * s ^ 3 * θ (θ s) - 128 * X ^ 5 * s ^ 3 + 512 * X ^ 4 * s ^ 3 * θ s - 1024 * X ^ 4 * s ^ 3 * θ (θ s)) * et0 + (-36288 * X ^ 9 * s ^ 3 * t ^ 2 - 72576 * X ^ 9 * s ^ 3 * t * θ t - 108864 * X ^ 9 * s ^ 3 - 72576 * X ^ 8 * s ^ 3 * θ s - 38592 * X ^ 8 * s ^ 3 * t ^ 2 - 26496 * X ^ 8 * s ^ 3 * t * θ t - 39744 * X ^ 8 * s ^ 3 - 26496 * X ^ 7 * s ^ 3 * θ s + 50112 * X ^ 7 * s ^ 3 * t ^ 2 + 37248 * X ^ 7 * s ^ 3 * t * θ t + 55872 * X ^ 7 * s ^ 3 + 37248 * X ^ 6 * s ^ 3 * θ s - 11072 * X ^ 6 * s ^ 3 * t ^ 2 - 8320 * X ^ 6 * s ^ 3 * t * θ t - 12480 * X ^ 6 * s ^ 3 - 8320 * X ^ 5 * s ^ 3 * θ s + 512 * X ^ 5 * s ^ 3 * t ^ 2 + 512 * X ^ 5 * s ^ 3 * t * θ t + 768 * X ^ 5 * s ^ 3 + 512 * X ^ 4 * s ^ 3 * θ s) * et1 + (72576 * X ^ 9 * s ^ 3 * t ^ 2 + 26496 * X ^ 8 * s ^ 3 * t ^ 2 - 37248 * X ^ 7 * s ^ 3 * t ^ 2 + 8320 * X ^ 6 * s ^ 3 * t ^ 2 - 512 * X ^ 5 * s ^ 3 * t ^ 2) * et2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hc := congrArg (coeff (m + 4)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
