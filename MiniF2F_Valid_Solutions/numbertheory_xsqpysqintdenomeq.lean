import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem numbertheory_xsqpysqintdenomeq (x y : ℚ) (h₀ : (x ^ 2 + y ^ 2).den = 1) : x.den = y.den := by

  have h_xden_pos : 0 < x.den
  cases' x with x_den x_num
  simp at * <;> try first | positivity

  have h_yden_pos : 0 < y.den
  apply Rat.den_pos

  have h_xden_sq_pos : 0 < x.den ^ 2
  try positivity

  have h_yden_sq_pos : 0 < y.den ^ 2
  positivity

  have h_den_prod_pos : 0 < x.den ^ 2 * y.den ^ 2
  positivity

  have h_sum_as_mk : x ^ 2 + y ^ 2 = Rat.divInt ((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2) (x.den ^ 2 * y.den ^ 2)
  let h := ‹_›
  rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  rw [Rat.divInt_eq_div]
  field_simp
  congr<;> norm_cast<;> simp [Nat.pow_two]

  have h_den_of_sum : (x ^ 2 + y ^ 2).den = (x.den ^ 2 * y.den ^ 2) / Nat.gcd (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs) (x.den ^ 2 * y.den ^ 2)
  erw [h_sum_as_mk]
  unfold Rat.divInt
  split <;> rename_i hz <;> simp_all
  zify
  rw [hz]
  norm_cast at h₀ hz ⊢
  symm at h₀
  aesop (add simp Int.natAbs_pow)
  simp only [mkRat, Int.natAbs_pow]
  split_ifs <;> try simp_all
  simp [Rat.normalize, Int.natAbs_mul, Nat.gcd_mul_left]
  norm_cast at *

  have h_gcd_div_eq_one : (x.den ^ 2 * y.den ^ 2) / Nat.gcd (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs) (x.den ^ 2 * y.den ^ 2) = 1
  exact h_den_of_sum ▸ h₀

  have h_gcd_eq_den_prod : Nat.gcd (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs) (x.den ^ 2 * y.den ^ 2) = x.den ^ 2 * y.den ^ 2
  symm
  symm at h_gcd_div_eq_one
  nth_rewrite 1 [← (Nat.div_one (x.den ^ 2 * y.den ^ 2))]
  symm at *
  simp only [Nat.div_one,h_gcd_div_eq_one.symm]
  apply Eq.symm
  apply Nat.div_div_self
  apply Nat.gcd_dvd_right
  positivity

  have h_den_prod_dvd_num_natAbs : (x.den ^ 2 * y.den ^ 2) ∣ (((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2).natAbs)
  rewrite [← h_gcd_eq_den_prod]
  apply Nat.gcd_dvd_left

  have h_den_prod_dvd_num_int : ((x.den ^ 2 * y.den ^ 2) : ℤ) ∣ ((x.num : ℤ) ^ 2 * (y.den : ℕ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℕ) ^ 2)
  rw [← Int.dvd_natAbs]
  norm_cast

  have h_den_prod_dvd_num_expanded : ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2) ∣ ((x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2)
  exact h_den_prod_dvd_num_int

  have h_xden_sq_dvd_sum : (x.den : ℤ) ^ 2 ∣ ((x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2 + (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2)
  replace h_den_prod_dvd_num_expanded :=
    dvd_of_mul_right_dvd h_den_prod_dvd_num_expanded
  convert h_den_prod_dvd_num_expanded

  have h_xden_sq_dvd_term2 : (x.den : ℤ) ^ 2 ∣ (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2
  apply dvd_mul_left

  have h_xden_sq_dvd_term1 : (x.den : ℤ) ^ 2 ∣ (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2
  rw [mul_comm]
  have := h_xden_sq_dvd_sum
  rw [mul_comm]
  refine' (Int.dvd_add_left h_xden_sq_dvd_term2).1 this

  have h_coprime_x : IsCoprime x.num (x.den : ℤ)
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  apply Rat.reduced

  have h_coprime_x_sq : IsCoprime (x.num ^ 2) ((x.den : ℤ) ^ 2)
  convert h_coprime_x.pow

  have h_xden_sq_dvd_yden_sq_int : (x.den : ℤ) ^ 2 ∣ (y.den : ℤ) ^ 2
  apply IsCoprime.dvd_of_dvd_mul_left _ h_xden_sq_dvd_term1
  exact h_coprime_x_sq.symm

  have h_sum_comm : y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2
  rw [add_comm]

  have h_den_prod_dvd_num_symm : ((y.den : ℤ) ^ 2 * (x.den : ℤ) ^ 2) ∣ ((y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2 + (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2)
  convert h_den_prod_dvd_num_int using 1 <;> ring

  have h_yden_sq_dvd_sum : (y.den : ℤ) ^ 2 ∣ ((y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2 + (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2)
  refine' dvd_trans _ h_den_prod_dvd_num_symm
  apply Dvd.intro_left
  rw [mul_comm]

  have h_yden_sq_dvd_term2 : (y.den : ℤ) ^ 2 ∣ (x.num : ℤ) ^ 2 * (y.den : ℤ) ^ 2
  apply dvd_mul_left

  have h_yden_sq_dvd_term1 : (y.den : ℤ) ^ 2 ∣ (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 2
  convert h_yden_sq_dvd_sum.sub h_yden_sq_dvd_term2 using 1
  ring_nf

  have h_coprime_y : IsCoprime y.num (y.den : ℤ)
  have h_coprime_y := y.reduced.gcd_eq_one
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  norm_cast at h_coprime_y

  have h_coprime_y_sq : IsCoprime (y.num ^ 2) ((y.den : ℤ) ^ 2)
  simpa using h_coprime_y.pow

  have h_yden_sq_dvd_xden_sq_int : (y.den : ℤ) ^ 2 ∣ (x.den : ℤ) ^ 2
  apply IsCoprime.dvd_of_dvd_mul_left (h_coprime_y_sq.symm)
  assumption

  have h_xden_sq_dvd_yden_sq_nat : x.den ^ 2 ∣ y.den ^ 2
  exact_mod_cast h_xden_sq_dvd_yden_sq_int

  have h_yden_sq_dvd_xden_sq_nat : y.den ^ 2 ∣ x.den ^ 2
  assumption_mod_cast

  have h_den_sq_eq : x.den ^ 2 = y.den ^ 2
  apply Nat.dvd_antisymm <;> assumption

  have h_den_eq : x.den = y.den
  exact (pow_left_inj (by linarith) (by linarith) two_ne_zero).mp h_den_sq_eq

  exact h_den_eq
