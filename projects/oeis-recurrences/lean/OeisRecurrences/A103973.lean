import OeisRecurrences.Basic

/-!
# A103973: Expansion of (sqrt(1-8*x^2)+8*x^2+2*x-1)/(2*x*sqrt(1-8*x^2)).

OEIS conjecture: Conjecture D-finite with recurrence: 11*n*(n+1)*a(n)+4*n*(4*n+1)*a(n-1) +8*(27-11*n^2)*a(n-2) -32*(4*n+9)*(n-3)*a(n-3)=0. - _R. J. Mathar_, Nov 09 2012

The generating function is written with
  s = sqrt(1 - 8*x^2), the branch with s(0) = 1
so the hypotheses below say exactly that f is the expansion of the formula in the entry's name
(each one determines its power series uniquely). The recurrence holds for every n ≥ 3;
it fails at n ∈ [1, 2]. Here a(n) is the coefficient of xⁿ in f.
-/

namespace OeisRecurrences
open PowerSeries OeisRecurrences

set_option maxHeartbeats 4000000 in
theorem A103973_recurrence (s : ℚ⟦X⟧) (hs : s ^ 2 = -8 * X ^ 2 + 1) (hs0 : constantCoeff s = 1) (f : ℚ⟦X⟧) (hf : 2 * X * s * f = 8 * X ^ 2 + 2 * X + s - 1)
    (n : ℕ) (hn : 3 ≤ n) :
    (11*(n : ℚ)^2 + 11*(n : ℚ)) * coeff n f + (16*(n : ℚ)^2 + 4*(n : ℚ)) * coeff (n - 1) f + (216 - 88*(n : ℚ)^2) * coeff (n - 2) f + (-128*(n : ℚ)^2 + 96*(n : ℚ) + 864) * coeff (n - 3) f = 0 := by
  have ef0 : 32 * X ^ 4 * f + 16 * X ^ 3 * s + 4 * X ^ 2 * s - 4 * X ^ 2 * f + 2 * X * s ^ 2 - 2 * X * s = 0 := by linear_combination (-2 * X * s) * hf + (4 * X ^ 2 * f) * hs
  have ef1 : 128 * X ^ 4 * f + 32 * X ^ 4 * θ f + 48 * X ^ 3 * s + 16 * X ^ 3 * θ s + 8 * X ^ 2 * s + 4 * X ^ 2 * θ s - 8 * X ^ 2 * f - 4 * X ^ 2 * θ f + 2 * X * s ^ 2 + 4 * X * s * θ s - 2 * X * s - 2 * X * θ s = 0 := by
    have h := congrArg θ ef0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have ef2 : 512 * X ^ 4 * f + 256 * X ^ 4 * θ f + 32 * X ^ 4 * θ (θ f) + 144 * X ^ 3 * s + 96 * X ^ 3 * θ s + 16 * X ^ 3 * θ (θ s) + 16 * X ^ 2 * s + 16 * X ^ 2 * θ s + 4 * X ^ 2 * θ (θ s) - 16 * X ^ 2 * f - 16 * X ^ 2 * θ f - 4 * X ^ 2 * θ (θ f) + 2 * X * s ^ 2 + 8 * X * s * θ s + 4 * X * s * θ (θ s) - 2 * X * s + 4 * X * θ s ^ 2 - 4 * X * θ s - 2 * X * θ (θ s) = 0 := by
    have h := congrArg θ ef1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es0 : 8 * X ^ 2 + s ^ 2 - 1 = 0 := by linear_combination hs
  have es1 : 16 * X ^ 2 + 2 * s * θ s = 0 := by
    have h := congrArg θ es0
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have es2 : 32 * X ^ 2 + 2 * s * θ (θ s) + 2 * θ s ^ 2 = 0 := by
    have h := congrArg θ es1
    simp only [map_add, map_sub, map_neg, θ_mul, θ_pow, θ_X, θ_one, θ_ofNat, map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    linear_combination h
  have hM : (512) * (s) ^ 3 * (X) ^ 6 * (8 * X ^ 2 - 1) ^ 3 ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_constantCoeff_ne_zero (by norm_num [constantCoeff_ofNat])) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat])))) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ (ne_zero_of_constantCoeff_ne_zero (by norm_num [hs0, constantCoeff_ofNat]))))
  have key : X ^ 0 * (11 * θ f + 11 * θ (θ f)) + X ^ 1 * (20 * f + 36 * θ f + 16 * θ (θ f)) + X ^ 2 * (-136 * f - 352 * θ f - 88 * θ (θ f)) + X ^ 3 * (-672 * θ f - 128 * θ (θ f)) = 272 * X ^ 2 + 64 * X := by
    have h : ((512) * (s) ^ 3 * (X) ^ 6 * (8 * X ^ 2 - 1) ^ 3) * ((X ^ 0 * (11 * θ f + 11 * θ (θ f)) + X ^ 1 * (20 * f + 36 * θ f + 16 * θ (θ f)) + X ^ 2 * (-136 * f - 352 * θ f - 88 * θ (θ f)) + X ^ 3 * (-672 * θ f - 128 * θ (θ f))) - (272 * X ^ 2 + 64 * X)) = 0 := by
      linear_combination (5242880 * X ^ 11 * s ^ 3 - 1114112 * X ^ 10 * s ^ 3 - 1474560 * X ^ 9 * s ^ 3 + 278528 * X ^ 8 * s ^ 3 + 90112 * X ^ 7 * s ^ 3 - 39936 * X ^ 6 * s ^ 3 + 1536 * X ^ 5 * s ^ 3 + 2816 * X ^ 4 * s ^ 3) * ef0 + (2883584 * X ^ 11 * s ^ 3 + 2883584 * X ^ 10 * s ^ 3 - 950272 * X ^ 9 * s ^ 3 - 991232 * X ^ 8 * s ^ 3 + 102400 * X ^ 7 * s ^ 3 + 112640 * X ^ 6 * s ^ 3 - 3584 * X ^ 5 * s ^ 3 - 4224 * X ^ 4 * s ^ 3) * ef1 + (-1048576 * X ^ 11 * s ^ 3 - 720896 * X ^ 10 * s ^ 3 + 393216 * X ^ 9 * s ^ 3 + 270336 * X ^ 8 * s ^ 3 - 49152 * X ^ 7 * s ^ 3 - 33792 * X ^ 6 * s ^ 3 + 2048 * X ^ 5 * s ^ 3 + 1408 * X ^ 4 * s ^ 3) * ef2 + (-134217728 * X ^ 16 - 125829120 * X ^ 15 - 71303168 * X ^ 14 * s ^ 2 + 27262976 * X ^ 14 - 44040192 * X ^ 13 * s ^ 2 + 42991616 * X ^ 13 - 14155776 * X ^ 12 * s ^ 3 + 19660800 * X ^ 12 * s ^ 2 - 524288 * X ^ 12 - 2097152 * X ^ 11 * s ^ 3 + 13500416 * X ^ 11 * s ^ 2 - 4849664 * X ^ 11 + 4063232 * X ^ 10 * s ^ 3 - 851968 * X ^ 10 * s ^ 2 - 98304 * X ^ 10 + 884736 * X ^ 9 * s ^ 3 - 1179648 * X ^ 9 * s ^ 2 + 180224 * X ^ 9 - 286720 * X ^ 8 * s ^ 3 - 61440 * X ^ 8 * s ^ 2 - 77824 * X ^ 7 * s ^ 3 + 22528 * X ^ 7 * s ^ 2) * es0 + (67108864 * X ^ 16 + 62914560 * X ^ 15 + 27262976 * X ^ 14 * s ^ 2 - 8388608 * X ^ 14 * s * θ s - 22020096 * X ^ 14 + 14155776 * X ^ 13 * s ^ 2 - 7864320 * X ^ 13 * s * θ s - 29360128 * X ^ 13 - 1572864 * X ^ 12 * s ^ 3 - 10485760 * X ^ 12 * s ^ 2 + 2752512 * X ^ 12 * s * θ s + 1966080 * X ^ 12 - 2883584 * X ^ 11 * s ^ 3 - 4849664 * X ^ 11 * s ^ 2 + 3670016 * X ^ 11 * s * θ s + 5111808 * X ^ 11 + 327680 * X ^ 10 * s ^ 3 + 1196032 * X ^ 10 * s ^ 2 - 245760 * X ^ 10 * s * θ s + 16384 * X ^ 10 + 901120 * X ^ 9 * s ^ 3 + 458752 * X ^ 9 * s ^ 2 - 638976 * X ^ 9 * s * θ s - 393216 * X ^ 9 - 8192 * X ^ 8 * s ^ 3 - 20480 * X ^ 8 * s ^ 2 - 2048 * X ^ 8 * s * θ s - 6144 * X ^ 8 - 90112 * X ^ 7 * s ^ 3 + 2048 * X ^ 7 * s ^ 2 + 49152 * X ^ 7 * s * θ s + 11264 * X ^ 7 - 1024 * X ^ 6 * s ^ 3 - 2304 * X ^ 6 * s ^ 2 + 768 * X ^ 6 * s * θ s + 2816 * X ^ 5 * s ^ 3 - 1408 * X ^ 5 * s ^ 2 - 1408 * X ^ 5 * s * θ s) * es1 + (8388608 * X ^ 14 * s ^ 2 + 7864320 * X ^ 13 * s ^ 2 + 2097152 * X ^ 12 * s ^ 3 - 2752512 * X ^ 12 * s ^ 2 + 1441792 * X ^ 11 * s ^ 3 - 3670016 * X ^ 11 * s ^ 2 - 786432 * X ^ 10 * s ^ 3 + 245760 * X ^ 10 * s ^ 2 - 540672 * X ^ 9 * s ^ 3 + 638976 * X ^ 9 * s ^ 2 + 98304 * X ^ 8 * s ^ 3 + 2048 * X ^ 8 * s ^ 2 + 67584 * X ^ 7 * s ^ 3 - 49152 * X ^ 7 * s ^ 2 - 4096 * X ^ 6 * s ^ 3 - 768 * X ^ 6 * s ^ 2 - 2816 * X ^ 5 * s ^ 3 + 1408 * X ^ 5 * s ^ 2) * es2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hc := congrArg (coeff (m + 3)) key
  simp (disch := omega) only [map_add, map_sub, map_neg, neg_mul, coeff_X_pow_mul_of_le, coeff_ofNat_mul, coeff_θ, coeff_ofNat', coeff_one', coeff_X_pow_of_ne, coeff_X_of_ne, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.sub_zero] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

end OeisRecurrences
