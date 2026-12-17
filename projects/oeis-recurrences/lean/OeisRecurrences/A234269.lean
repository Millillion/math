import OeisRecurrences.Basic

/-!
# A234269: Expansion of (1-2*x^2-sqrt(1-4*x^2-4*x^3))/(2*x*sqrt(1-4*x^2-4*x^3)).

OEIS conjecture: Conjecture D-finite with recurrence: -(n+1)*(2*n-5)*a(n) -2*n*(n-4)*a(n-1) +4*(n-1)*(2*n-3)*a(n-2) +2*(8*n^2-32*n+29)*a(n-3) +4*(n-2)*(2*n-7)*a(n-4)=0. - _R. J. Mathar_, Jan 24 2020

The generating function is written with
  s = sqrt(-4*x^3 - 4*x^2 + 1), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 4;
it fails at n ∈ [2, 3]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A234269_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -4 * X ^ 3 - 4 * X ^ 2 + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : 2 * X * s * f = -2 * X ^ 2 - s + 1)
    (n : ℕ) (hn : 4 ≤ n) :
    (-2*(n : ℚ)^2 + 3*(n : ℚ) + 5) * coeff n f + (-2*(n : ℚ)^2 + 8*(n : ℚ)) * coeff (n - 1) f + (8*(n : ℚ)^2 - 20*(n : ℚ) + 12) * coeff (n - 2) f + (16*(n : ℚ)^2 - 64*(n : ℚ) + 58) * coeff (n - 3) f + (8*(n : ℚ)^2 - 44*(n : ℚ) + 56) * coeff (n - 4) f = 0 := by
  have ef0 : 16 * X ^ 5 * f + 16 * X ^ 4 * f - 4 * X ^ 3 * s - 4 * X ^ 2 * f - 2 * X * s ^ 2 + 2 * X * s = 0 := by linear_combination (-2 * X * s) * hf + (4 * X ^ 2 * f) * hs
  have ef1 : 80 * X ^ 5 * f + 16 * X ^ 5 * θ f + 64 * X ^ 4 * f + 16 * X ^ 4 * θ f - 12 * X ^ 3 * s - 4 * X ^ 3 * θ s - 8 * X ^ 2 * f - 4 * X ^ 2 * θ f - 2 * X * s ^ 2 - 4 * X * s * θ s + 2 * X * s + 2 * X * θ s = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have ef2 : 400 * X ^ 5 * f + 160 * X ^ 5 * θ f + 16 * X ^ 5 * θ (θ f) + 256 * X ^ 4 * f + 128 * X ^ 4 * θ f + 16 * X ^ 4 * θ (θ f) - 36 * X ^ 3 * s - 24 * X ^ 3 * θ s - 4 * X ^ 3 * θ (θ s) - 16 * X ^ 2 * f - 16 * X ^ 2 * θ f - 4 * X ^ 2 * θ (θ f) - 2 * X * s ^ 2 - 8 * X * s * θ s - 4 * X * s * θ (θ s) + 2 * X * s - 4 * X * θ s ^ 2 + 4 * X * θ s + 2 * X * θ (θ s) = 0 := by
    have h := congrArg θ ef1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 4 * X ^ 3 + 4 * X ^ 2 + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 12 * X ^ 3 + 8 * X ^ 2 + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es2 : 36 * X ^ 3 + 16 * X ^ 2 + 2 * s * θ (θ s) + 2 * θ s ^ 2 = 0 := by
    have h := congrArg θ es1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (512) * (s) ^ 3 * (X) ^ 6 * (4 * X ^ 3 + 4 * X ^ 2 - 1) ^ 3 ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (5 * f + 3 * θ f - 2 * θ (θ f)) + X ^ 1 * (6 * f + 4 * θ f - 2 * θ (θ f)) + X ^ 2 * (4 * f + 12 * θ f + 8 * θ (θ f)) + X ^ 3 * (10 * f + 32 * θ f + 16 * θ (θ f)) + X ^ 4 * (8 * f + 20 * θ f + 8 * θ (θ f)) = 2 * X ^ 3 + 3 * X ^ 2 := by
    have h : ((512) * (s) ^ 3 * (X) ^ 6 * (4 * X ^ 3 + 4 * X ^ 2 - 1) ^ 3) * ((X ^ 0 * (5 * f + 3 * θ f - 2 * θ (θ f)) + X ^ 1 * (6 * f + 4 * θ f - 2 * θ (θ f)) + X ^ 2 * (4 * f + 12 * θ f + 8 * θ (θ f)) + X ^ 3 * (10 * f + 32 * θ f + 16 * θ (θ f)) + X ^ 4 * (8 * f + 20 * θ f + 8 * θ (θ f))) - (2 * X ^ 3 + 3 * X ^ 2)) = 0 := by
      linear_combination (221184 * X ^ 14 * s ^ 3 + 815104 * X ^ 13 * s ^ 3 + 1138688 * X ^ 12 * s ^ 3 + 604160 * X ^ 11 * s ^ 3 - 141312 * X ^ 10 * s ^ 3 - 296960 * X ^ 9 * s ^ 3 - 76800 * X ^ 8 * s ^ 3 + 36608 * X ^ 7 * s ^ 3 + 17920 * X ^ 6 * s ^ 3 - 1280 * X ^ 5 * s ^ 3 - 1152 * X ^ 4 * s ^ 3) * ef0 + (-122880 * X ^ 14 * s ^ 3 - 475136 * X ^ 13 * s ^ 3 - 688128 * X ^ 12 * s ^ 3 - 356352 * X ^ 11 * s ^ 3 + 141312 * X ^ 10 * s ^ 3 + 237568 * X ^ 9 * s ^ 3 + 55808 * X ^ 8 * s ^ 3 - 37888 * X ^ 7 * s ^ 3 - 17920 * X ^ 6 * s ^ 3 + 1536 * X ^ 5 * s ^ 3 + 1408 * X ^ 4 * s ^ 3) * ef1 + (16384 * X ^ 14 * s ^ 3 + 65536 * X ^ 13 * s ^ 3 + 98304 * X ^ 12 * s ^ 3 + 53248 * X ^ 11 * s ^ 3 - 20480 * X ^ 10 * s ^ 3 - 36864 * X ^ 9 * s ^ 3 - 9216 * X ^ 8 * s ^ 3 + 6144 * X ^ 7 * s ^ 3 + 3072 * X ^ 6 * s ^ 3 - 256 * X ^ 5 * s ^ 3 - 256 * X ^ 4 * s ^ 3) * ef2 + (-589824 * X ^ 20 - 2555904 * X ^ 19 - 4096000 * X ^ 18 - 2162688 * X ^ 17 - 81920 * X ^ 16 * s ^ 2 + 1605632 * X ^ 16 + 229376 * X ^ 15 * s ^ 3 - 393216 * X ^ 15 * s ^ 2 + 2670592 * X ^ 15 + 811008 * X ^ 14 * s ^ 3 - 753664 * X ^ 14 * s ^ 2 + 913408 * X ^ 14 + 1097728 * X ^ 13 * s ^ 3 - 704512 * X ^ 13 * s ^ 2 - 430080 * X ^ 13 + 602112 * X ^ 12 * s ^ 3 - 266240 * X ^ 12 * s ^ 2 - 374784 * X ^ 12 - 40960 * X ^ 11 * s ^ 3 + 71680 * X ^ 11 * s ^ 2 - 38912 * X ^ 11 - 192512 * X ^ 10 * s ^ 3 + 105472 * X ^ 10 * s ^ 2 + 32768 * X ^ 10 - 60416 * X ^ 9 * s ^ 3 + 27648 * X ^ 9 * s ^ 2 + 8192 * X ^ 9 + 9728 * X ^ 8 * s ^ 3 - 5632 * X ^ 8 * s ^ 2 + 6144 * X ^ 7 * s ^ 3 - 3072 * X ^ 7 * s ^ 2) * es0 + (196608 * X ^ 20 + 917504 * X ^ 19 + 1605632 * X ^ 18 - 49152 * X ^ 17 * s ^ 2 - 32768 * X ^ 17 * s * θ s + 966656 * X ^ 17 - 163840 * X ^ 16 * s ^ 2 - 131072 * X ^ 16 * s * θ s - 671744 * X ^ 16 - 180224 * X ^ 15 * s ^ 3 - 106496 * X ^ 15 * s ^ 2 - 180224 * X ^ 15 * s * θ s - 1318912 * X ^ 15 - 688128 * X ^ 14 * s ^ 3 + 270336 * X ^ 14 * s ^ 2 - 40960 * X ^ 14 * s * θ s - 495616 * X ^ 14 - 983040 * X ^ 13 * s ^ 3 + 528384 * X ^ 13 * s ^ 2 + 139264 * X ^ 13 * s * θ s + 303104 * X ^ 13 - 499712 * X ^ 12 * s ^ 3 + 282624 * X ^ 12 * s ^ 2 + 126976 * X ^ 12 * s * θ s + 288768 * X ^ 12 + 200704 * X ^ 11 * s ^ 3 - 99328 * X ^ 11 * s ^ 2 - 2048 * X ^ 11 * s * θ s + 21504 * X ^ 11 + 327680 * X ^ 10 * s ^ 3 - 165888 * X ^ 10 * s ^ 2 - 49152 * X ^ 10 * s * θ s - 48128 * X ^ 10 + 74752 * X ^ 9 * s ^ 3 - 36352 * X ^ 9 * s ^ 2 - 15360 * X ^ 9 * s * θ s - 12800 * X ^ 9 - 51200 * X ^ 8 * s ^ 3 + 25600 * X ^ 8 * s ^ 2 + 6656 * X ^ 8 * s * θ s + 2560 * X ^ 8 - 23552 * X ^ 7 * s ^ 3 + 11520 * X ^ 7 * s ^ 2 + 3584 * X ^ 7 * s * θ s + 1024 * X ^ 7 + 2048 * X ^ 6 * s ^ 3 - 1024 * X ^ 6 * s ^ 2 - 256 * X ^ 6 * s * θ s + 1792 * X ^ 5 * s ^ 3 - 896 * X ^ 5 * s ^ 2 - 256 * X ^ 5 * s * θ s) * es1 + (32768 * X ^ 17 * s ^ 2 + 131072 * X ^ 16 * s ^ 2 + 32768 * X ^ 15 * s ^ 3 + 180224 * X ^ 15 * s ^ 2 + 131072 * X ^ 14 * s ^ 3 + 40960 * X ^ 14 * s ^ 2 + 196608 * X ^ 13 * s ^ 3 - 139264 * X ^ 13 * s ^ 2 + 106496 * X ^ 12 * s ^ 3 - 126976 * X ^ 12 * s ^ 2 - 40960 * X ^ 11 * s ^ 3 + 2048 * X ^ 11 * s ^ 2 - 73728 * X ^ 10 * s ^ 3 + 49152 * X ^ 10 * s ^ 2 - 18432 * X ^ 9 * s ^ 3 + 15360 * X ^ 9 * s ^ 2 + 12288 * X ^ 8 * s ^ 3 - 6656 * X ^ 8 * s ^ 2 + 6144 * X ^ 7 * s ^ 3 - 3584 * X ^ 7 * s ^ 2 - 512 * X ^ 6 * s ^ 3 + 256 * X ^ 6 * s ^ 2 - 512 * X ^ 5 * s ^ 3 + 256 * X ^ 5 * s ^ 2) * es2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hc := congrArg (coeff (m + 4)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
