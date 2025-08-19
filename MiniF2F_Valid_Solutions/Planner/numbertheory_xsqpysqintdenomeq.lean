import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem numbertheory_xsqpysqintdenomeq (x y : ℚ) (h₀ : (x ^ 2 + y ^ 2).den = 1) : x.den = y.den := by

  have h_xden_pos : 0 < x.den := by
    have hx := h₀
    by_contra h_contra
    simp_all [sq, Rat.den]

  have h_yden_pos : 0 < y.den := by
    have hx_sq := h₀
    contrapose h₀
    simp_all [h_xden_pos, add_pow]

  have h_xden_sq_pos : 0 < x.den ^ 2 := by
    repeat' apply_rules [pow_pos]

  have h_yden_sq_pos : 0 < y.den ^ 2 := by
    positivity

  have h_den_prod_pos : 0 < x.den ^ 2 * y.den ^ 2 := by
    nlinarith

  have h_sum_as_mk : x ^ 2 + y ^ 2 = Rat.divInt ((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2) (x.den ^ 2 * y.den ^ 2) := by
    field_simp [h_xden_sq_pos, h_yden_sq_pos, pow_two]
    rw [←Rat.num_divInt_den x, ←Rat.num_divInt_den y]
    simp [Rat.divInt_eq_div]
    field_simp
    simp only [Rat.den_intCast, Int.cast_one, eq_self_iff_true,
              Rat.num_div_den, Int.cast_pow]

  have h_den_of_sum : (x ^ 2 + y ^ 2).den = (x.den ^ 2 * y.den ^ 2) / Nat.gcd (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs) (x.den ^ 2 * y.den ^ 2) := by
    rw [h_sum_as_mk]
    rw [Rat.divInt_eq_div]
    norm_cast at h_sum_as_mk ⊢
    rw [Rat.divInt_eq_div]
    clear h_sum_as_mk
    have h_num_int_pos := add_pos (mul_pos (pow_pos h_xden_pos 2) (pow_pos h_yden_pos 2)) (mul_pos (pow_pos h_xden_pos 2) (pow_pos h_yden_pos 2))
    norm_cast
    unfold Rat.divInt
    split <;> simp_all
    unhygienic simp [mkRat, Rat.den, h₀] at *
    aesop (add simp Rat.normalize)
    norm_cast at heq
    rw [← heq]
    aesop (add simp Int.negSucc_eq)
    norm_cast at heq
    rw [Rat.normalize_eq_mkRat]
    symm at heq
    ring_nf at *
    absurd heq
    rw [← sub_eq_zero] at heq
    push_cast at * <;> nlinarith <;> positivity

  have h_gcd_div_eq_one : (x.den ^ 2 * y.den ^ 2) / Nat.gcd (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs) (x.den ^ 2 * y.den ^ 2) = 1 := by
    nth_rw 1 [← h₀]
    rw [h_den_of_sum]

  have h_gcd_eq_den_prod : Nat.gcd (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs) (x.den ^ 2 * y.den ^ 2) = x.den ^ 2 * y.den ^ 2 := by
    have h_gcd_div_gcd : ((x.num ^ 2 * y.den ^ 2 + y.num ^ 2 * x.den ^ 2).natAbs.gcd (x.den ^ 2 * y.den ^ 2)) = ((x.den ^ 2 * y.den ^ 2)/1)
    rw [id (Eq.symm h_gcd_div_eq_one)]
    rw [Nat.div_div_self]
    apply Nat.gcd_dvd_right
    positivity
    rw [h_gcd_div_gcd, Nat.div_one]

  have h_den_prod_dvd_num_natAbs : (x.den ^ 2 * y.den ^ 2) ∣ (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs) := by
    apply Nat.gcd_eq_right_iff_dvd.mpr
    exact h_gcd_eq_den_prod

  have h_den_prod_dvd_num_int : ((x.den ^ 2 * y.den ^ 2) : ℤ) ∣ ((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2) := by
    clear h_sum_as_mk h_den_of_sum h_gcd_div_eq_one
    rcases h_den_prod_dvd_num_natAbs with ⟨c, hc⟩
    rw [← Int.dvd_natAbs, hc]
    simp [sq, Rat.den]

  have h_den_prod_dvd_num_expanded : ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2) ∣ ((x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2) := by
    exact h_den_prod_dvd_num_int

  have h_xden_sq_dvd_sum : (x.den : ℤ) ^ 2 ∣ ((x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2) := by
    exact Int.dvd_trans (Int.dvd_mul_right ..) h_den_prod_dvd_num_int

  have h_xden_sq_dvd_term2 : (x.den : ℤ) ^ 2 ∣ (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2 := by
    apply dvd_mul_left

  have h_xden_sq_dvd_term1 : (x.den : ℤ) ^ 2 ∣ (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2 := by
    exact (Int.dvd_iff_dvd_of_dvd_add h_xden_sq_dvd_sum).mpr h_xden_sq_dvd_term2

  have h_coprime_x : IsCoprime x.num (x.den : ℤ):= by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    exact Rat.reduced _

  have h_coprime_x_sq : IsCoprime (x.num ^ 2) ((x.den : ℤ) ^ 2) := by
    exact IsCoprime.pow h_coprime_x

  have h_xden_sq_dvd_yden_sq_int : (x.den : ℤ) ^ 2 ∣ (y.den : ℤ) ^ 2 := by
    apply IsCoprime.dvd_of_dvd_mul_left _ h_xden_sq_dvd_term1
    exact h_coprime_x_sq.symm

  have h_sum_comm : y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := by
    ring_nf

  have h_den_prod_dvd_num_symm : ((y.den : ℤ) ^ 2 * (x.den : ℤ) ^ 2) ∣ ((y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2 + (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2) := by
    convert h_den_prod_dvd_num_int using 1
    ring_nf
    ring

  have h_yden_sq_dvd_sum : (y.den : ℤ) ^ 2 ∣ ((y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2 + (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2) := by
    exact Int.dvd_trans ⟨x.den ^ 2, by ring⟩ h_den_prod_dvd_num_symm

  have h_yden_sq_dvd_term2 : (y.den : ℤ) ^ 2 ∣ (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2 := by
    apply dvd_mul_left

  have h_yden_sq_dvd_term1 : (y.den : ℤ) ^ 2 ∣ (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2 := by
    convert h_yden_sq_dvd_sum.sub h_yden_sq_dvd_term2 using 1
    ring_nf

  have h_coprime_y : IsCoprime y.num (y.den : ℤ) := by
    apply Int.gcd_eq_one_iff_coprime.mp
    exact Rat.reduced _

  have h_coprime_y_sq : IsCoprime (y.num ^ 2) ((y.den : ℤ) ^ 2) := by
    exact IsCoprime.pow h_coprime_y

  have h_yden_sq_dvd_xden_sq_int : (y.den : ℤ) ^ 2 ∣ (x.den : ℤ) ^ 2 := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one
    apply h_yden_sq_dvd_term1
    apply Int.gcd_eq_one_iff_coprime.mpr h_coprime_y_sq.symm

  have h_xden_sq_dvd_yden_sq_nat : x.den ^ 2 ∣ y.den ^ 2 := by
    assumption_mod_cast

  have h_yden_sq_dvd_xden_sq_nat : y.den ^ 2 ∣ x.den ^ 2 := by
    exact Int.ofNat_dvd.mp h_yden_sq_dvd_xden_sq_int

  have h_den_sq_eq : x.den ^ 2 = y.den ^ 2 := by
    apply Nat.dvd_antisymm <;> assumption

  have h_den_eq : x.den = y.den := by
    refine Nat.pow_left_injective (by norm_num : 2 ≠ 0) h_den_sq_eq

  exact h_den_eq
