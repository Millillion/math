import Mathlib

/-!
# An elementary Jacobsthal-type congruence

For an odd prime `p = q + 1`, integers `M`, and `J : ℕ`,
if `p ^ s ∣ M` then `p ^ (2 s + 2) ∣ C(pM, pJ) - C(M, J)` (generalized binomial coefficients).

Proof: `Q(y) = ∏_{l<J} ∏_{t<q} (p l + t + 1 - y)` satisfies
`Q(0) · C(pM, pJ) = C(M, J) · Q(pM)` and `Q(pJ) = Q(0)`; the latter forces the linear
coefficient of `Q` to be divisible by `pJ`, and `J C(M,J) = M C(M-1,J-1)` finishes.
-/

open Finset Polynomial

namespace CyclotomicSupercongruences

lemma fact_mul_choose (M : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose M n = ∏ j ∈ range n, (M - j) := by
  rw [← descPochhammer_eval_eq_prod_range, Polynomial.eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

lemma absorb (M : ℤ) (J : ℕ) :
    ((J : ℤ) + 1) * Ring.choose M (J + 1) = M * Ring.choose (M - 1) J := by
  have h1 := fact_mul_choose M (J + 1)
  have h2 := fact_mul_choose (M - 1) J
  rw [prod_range_succ'] at h1
  have e : ∏ j ∈ range J, (M - ((j + 1 : ℕ) : ℤ)) = ∏ j ∈ range J, (M - 1 - j) := by
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e, ← h2, Nat.factorial_succ] at h1
  have hf : (J.factorial : ℤ) ≠ 0 := by exact_mod_cast J.factorial_ne_zero
  apply mul_left_cancel₀ hf
  push_cast at h1
  linear_combination h1

/-- Splitting `∏_{k < (q+1) J} (y - k)` into blocks of length `q + 1`. -/
lemma block (q J : ℕ) (y : ℤ) :
    ∏ k ∈ range ((q + 1) * J), (y - k) =
      ∏ l ∈ range J, ((y - ((q : ℤ) + 1) * l) *
        ∏ t ∈ range q, (y - (((q : ℤ) + 1) * l + t + 1))) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [mul_add, mul_one, prod_range_add, ih, prod_range_succ (n := J), prod_range_succ']
    congr 1
    rw [mul_comm]
    congr 1

/-- The block polynomial `Q(y) = ∏_{l<J} ∏_{t<q} (p l + t + 1 - y)`. -/
noncomputable def Qp (q J : ℕ) : ℤ[X] :=
  ∏ l ∈ range J, ∏ t ∈ range q, (C (((q : ℤ) + 1) * l + t + 1) - X)

lemma Qp_eval (q J : ℕ) (y : ℤ) :
    (Qp q J).eval y = ∏ l ∈ range J, ∏ t ∈ range q, ((((q : ℤ) + 1) * l + t + 1) - y) := by
  simp [Qp, eval_prod]

lemma block' (q J : ℕ) (hq : Even q) (y : ℤ) :
    ∏ k ∈ range ((q + 1) * J), (y - k) =
      (∏ l ∈ range J, (y - ((q : ℤ) + 1) * l)) * (Qp q J).eval y := by
  rw [block, prod_mul_distrib, Qp_eval]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  have : ∀ t ∈ range q, (y - (((q : ℤ) + 1) * l + t + 1)) =
      -((((q : ℤ) + 1) * l + t + 1) - y) := fun _ _ => by ring
  rw [prod_congr rfl this, prod_neg, card_range, hq.neg_one_pow, one_mul]

/-- The reflection symmetry `Q(pJ) = Q(0)`. -/
lemma Qp_reflect (q J : ℕ) (hq : Even q) :
    (Qp q J).eval (((q : ℤ) + 1) * J) = (Qp q J).eval 0 := by
  rw [Qp_eval, Qp_eval, ← prod_range_reflect]
  refine prod_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [← prod_range_reflect]
  have : ∀ t ∈ range q,
      ((((q : ℤ) + 1) * ((J - 1 - l : ℕ) : ℤ) + ((q - 1 - t : ℕ) : ℤ) + 1) - ((q : ℤ) + 1) * J) =
      -((((q : ℤ) + 1) * l + t + 1) - 0) := by
    intro t ht
    rw [mem_range] at ht
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  rw [prod_congr rfl this, prod_neg, card_range, hq.neg_one_pow, one_mul]

/-- First-order expansion of an integer polynomial. -/
lemma taylor2 (Q : ℤ[X]) : ∃ R : ℤ[X], ∀ y : ℤ,
    Q.eval y = Q.eval 0 + Q.coeff 1 * y + y ^ 2 * R.eval y := by
  have h : (X : ℤ[X]) ^ 2 ∣ Q - C (Q.coeff 0) - C (Q.coeff 1) * X := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp only [coeff_sub, coeff_C, coeff_C_mul_X] <;> norm_num
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun y => ?_⟩
  have := congrArg (eval y) hR
  simp only [eval_sub, eval_C, eval_mul, eval_X, eval_pow] at this
  rw [← coeff_zero_eq_eval_zero]
  linear_combination this

lemma Qp_zero_not_dvd (q J : ℕ) (hp : (q + 1).Prime) :
    ¬ ((q : ℤ) + 1) ∣ (Qp q J).eval 0 := by
  have hpz : Prime ((q : ℤ) + 1) := by
    have := Nat.prime_iff_prime_int.mp hp; push_cast at this; exact this
  rw [Qp_eval]
  intro h
  obtain ⟨l, -, h⟩ := (Prime.dvd_finsetProd_iff hpz _).mp h
  obtain ⟨t, ht, h⟩ := (Prime.dvd_finsetProd_iff hpz _).mp h
  rw [mem_range] at ht
  have h2 : ((q : ℤ) + 1) ∣ (t : ℤ) + 1 := by
    have h3 : (t : ℤ) + 1 = ((((q : ℤ) + 1) * l + t + 1) - 0) - ((q : ℤ) + 1) * l := by ring
    rw [h3]
    exact dvd_sub h (dvd_mul_right _ _)
  have := Int.le_of_dvd (by positivity) h2
  omega

/-- **Elementary Jacobsthal lemma.** -/
theorem choose_mul_sub (q : ℕ) (hq : Even q) (hp : (q + 1).Prime) (M : ℤ) (J s : ℕ)
    (hM : ((q : ℤ) + 1) ^ s ∣ M) :
    ((q : ℤ) + 1) ^ (2 * s + 2) ∣
      Ring.choose (((q : ℤ) + 1) * M) ((q + 1) * J) - Ring.choose M J := by
  set p : ℤ := (q : ℤ) + 1 with hpdef
  have hp0 : p ≠ 0 := by positivity
  rcases J with _ | J
  · simp
  set Q := Qp q (J + 1)
  obtain ⟨R, hR⟩ := taylor2 Q
  -- the identity `Q(0) · C(pM, pJ) = C(M, J) · Q(pM)`
  have hfac : (((q + 1) * (J + 1)).factorial : ℤ) =
      p ^ (J + 1) * ((J + 1).factorial : ℤ) * Q.eval (p * (J + 1)) := by
    have h := fact_mul_choose (((q + 1) * (J + 1) : ℕ) : ℤ) ((q + 1) * (J + 1))
    rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at h
    rw [h, block' q (J + 1) hq]
    have h2 := fact_mul_choose ((J + 1 : ℕ) : ℤ) (J + 1)
    rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at h2
    rw [h2]
    have : ∏ l ∈ range (J + 1), ((((q + 1) * (J + 1) : ℕ) : ℤ) - ((q : ℤ) + 1) * l) =
        p ^ (J + 1) * ∏ l ∈ range (J + 1), (((J + 1 : ℕ) : ℤ) - l) := by
      have e : ∀ l ∈ range (J + 1), ((((q + 1) * (J + 1) : ℕ) : ℤ) - ((q : ℤ) + 1) * l) =
          p * (((J + 1 : ℕ) : ℤ) - l) := fun l _ => by push_cast; ring
      rw [prod_congr rfl e, prod_mul_distrib, prod_const, card_range]
    rw [this]; push_cast; ring
  have hmain : (((q + 1) * (J + 1)).factorial : ℤ) * Ring.choose (p * M) ((q + 1) * (J + 1)) =
      p ^ (J + 1) * (((J + 1).factorial : ℤ) * Ring.choose M (J + 1)) * Q.eval (p * M) := by
    rw [fact_mul_choose, block' q (J + 1) hq, fact_mul_choose]
    have : ∏ l ∈ range (J + 1), (p * M - ((q : ℤ) + 1) * l) =
        p ^ (J + 1) * ∏ l ∈ range (J + 1), (M - l) := by
      have e : ∀ l ∈ range (J + 1), (p * M - ((q : ℤ) + 1) * l) = p * (M - l) :=
        fun l _ => by ring
      rw [prod_congr rfl e, prod_mul_distrib, prod_const, card_range]
    rw [this]
  have hsym : Q.eval (p * (J + 1)) = Q.eval 0 := by
    have := Qp_reflect q (J + 1) hq; push_cast at this; exact this
  have hkey : Q.eval 0 * Ring.choose (p * M) ((q + 1) * (J + 1)) =
      Ring.choose M (J + 1) * Q.eval (p * M) := by
    have hne : p ^ (J + 1) * ((J + 1).factorial : ℤ) ≠ 0 := by
      have := (J + 1).factorial_ne_zero; positivity
    apply mul_left_cancel₀ hne
    rw [← hsym]
    linear_combination (Ring.choose (p * M) ((q + 1) * (J + 1))) * hfac.symm + hmain
  -- the linear coefficient is `-pJ R(pJ)`
  have hlin : Q.coeff 1 = -(p * (J + 1)) * R.eval (p * (J + 1)) := by
    have h := hR (p * (J + 1))
    rw [hsym] at h
    have hne : p * ((J : ℤ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linear_combination -h
  have hab := absorb M J
  -- assemble: `Q(0) (C(pM,pJ) - C(M,J)) = p² M² · (...)`
  have hfin : Q.eval 0 * (Ring.choose (p * M) ((q + 1) * (J + 1)) - Ring.choose M (J + 1)) =
      p ^ 2 * M ^ 2 * (Ring.choose M (J + 1) * R.eval (p * M) -
        R.eval (p * (J + 1)) * Ring.choose (M - 1) J) := by
    rw [mul_sub, hkey, hR (p * M), hlin]
    linear_combination (-(p ^ 2) * M * R.eval (p * (J + 1))) * hab
  have hdvd : p ^ (2 * s + 2) ∣ Q.eval 0 *
      (Ring.choose (p * M) ((q + 1) * (J + 1)) - Ring.choose M (J + 1)) := by
    rw [hfin]
    apply Dvd.dvd.mul_right
    have : p ^ (2 * s + 2) = p ^ 2 * (p ^ s) ^ 2 := by ring
    rw [this]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hM 2)
  have hcop : IsCoprime (p ^ (2 * s + 2)) (Q.eval 0) := by
    have hpz : Prime p := by
      have := Nat.prime_iff_prime_int.mp hp; push_cast at this; exact this
    exact ((hpz.coprime_iff_not_dvd).mpr (Qp_zero_not_dvd q (J + 1) hp)).pow_left
  exact hcop.dvd_of_dvd_mul_left hdvd

end CyclotomicSupercongruences
