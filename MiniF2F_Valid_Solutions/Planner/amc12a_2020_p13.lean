import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2020_p13 (a b c : ℕ) (n : NNReal) (h_n_pos : 0 < n) (h₀ : n ≠ 1) (h₁ : 1 < a ∧ 1 < b ∧ 1 < c)
  (h₂ : (n * (n * n ^ ((1 : ℝ) / c)) ^ ((1 : ℝ) / b)) ^ ((1 : ℝ) / a) = (n ^ 25) ^ ((1 : ℝ) / 36)) : b = 3 := by

  have h_n_real_pos : (0 : ℝ) < n := by
    cases' n with n <;> aesop

  have h_rhs : (n ^ 25) ^ ((1 : ℝ) / 36) = n ^ ((25 : ℝ) / 36) := by
    rewrite [← NNReal.rpow_natCast]
    rw[← NNReal.rpow_mul ]  <;> norm_num

  have h_lhs_p1 : n * n ^ ((1 : ℝ) / c) = n ^ (1 + (1 : ℝ) / c) := by
    rw [NNReal.rpow_add (by positivity)] <;> simp <;>
    field_simp

  have h_lhs_p2 : (n ^ (1 + (1 : ℝ) / c)) ^ ((1 : ℝ) / b) = n ^ ((1 + (1 : ℝ) / c) * ((1 : ℝ) / b)) := by
    rw [ NNReal.rpow_mul]

  have h_lhs_p2_exp : (1 + (1 : ℝ) / c) * ((1 : ℝ) / b) = (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c) := by
    ring_nf

  have h_lhs_p3 : n * n ^ ((1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) = n ^ (1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) := by
    apply NNReal.coe_injective
    simp [← NNReal.coe_mul , h_n_real_pos, add_assoc ]
    field_simp [Real.rpow_add] <;> norm_cast

  have h_lhs_p4 : (n ^ (1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c))) ^ ((1 : ℝ) / a) = n ^ ((1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) * ((1 : ℝ) / a)) := by
    simp [← NNReal.rpow_mul]
      <;> norm_cast

  have h_lhs_p4_exp : (1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) * ((1 : ℝ) / a) = (1 : ℝ) / a + (1 : ℝ) / (a * b) + (1 : ℝ) / (a * b * c) := by
    ring_nf

  have h_lhs_final : (n * (n * n ^ ((1 : ℝ) / c)) ^ ((1 : ℝ) / b)) ^ ((1 : ℝ) / a) = n ^ ((1 : ℝ) / a + (1 : ℝ) / ((a : ℝ) * (b : ℝ)) + (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ))) := by
    aesop

  have h_exponents_equal : (1 : ℝ) / a + (1 : ℝ) / ((a : ℝ) * (b : ℝ)) + (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) = (25 : ℝ) / 36 := by
    erw [h_lhs_final] at h₂
    erw [← NNReal.coe_inj] at *
    field_simp  at *
    replace h₂ := congr_arg Real.log h₂
    field_simp [Real.log_rpow, mul_add] at h₂
    apply mul_left_cancel₀ (show Real.log n ≠ 0 by
        norm_cast
        exact Real.log_ne_zero_of_pos_of_ne_one (by norm_cast) (NNReal.coe_injective.ne h₀)) <;> linarith

  have h_sum_as_fraction : (1 : ℝ) / a + (1 : ℝ) / ((a : ℝ) * (b : ℝ)) + (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) = (((b : ℝ) * (c : ℝ)) + (c : ℝ) + 1) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by
    have gca := h₁.2.2
    aesop <;> norm_cast
    field_simp [← h_exponents_equal, mul_add, add_mul, mul_comm, mul_left_comm]
    ring <;> convert rfl

  have h_fraction_eq : (((b : ℝ) * (c : ℝ)) + (c : ℝ) + 1) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) = (25 : ℝ) / 36 := by
    rw [h_sum_as_fraction] at h_exponents_equal
    exact h_exponents_equal

  have h_a_real_ge_2 : (a : ℝ) ≥ 2 := by
    simp [h₁.1]
    first | linarith | revert a

  have h_b_real_ge_2 : (b : ℝ) ≥ 2 := by
    norm_cast at * <;> omega

  have h_c_real_ge_2 : (c : ℝ) ≥ 2 := by
    norm_cast <;>omega

  have h_a_lower_bound : (1 : ℝ) / a < (25 : ℝ) / 36 := by
    rw [div_lt_div_iff] <;>norm_cast <;>linarith

  have h_a_lower_bound_val : (a : ℝ) > (36 : ℝ) / 25 := by
    rw [gt_iff_lt, div_lt_iff] at * <;> norm_cast at * <;> linarith

  have h_term_in_a_paren_le : 1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c) ≤ (7 : ℝ) / 4 := by
    norm_num [h_b_real_ge_2,h_c_real_ge_2]
    field_simp
    rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h_b_real_ge_2 (by nlinarith : ((0 : ℝ) ≤ b))]

  have h_a_upper_bound : (25 : ℝ) / 36 ≤ (1 / (a : ℝ)) * ((7 : ℝ) / 4) := by
    rw [← h_exponents_equal]
    rw [add_assoc]
    nth_rewrite 2 [← mul_one (1 / (a : ℝ))]
    nth_rewrite 2 [← mul_one (1 / (a : ℝ))]
    refine' le_of_not_lt _
    field_simp
    rw [div_le_div_iff]
    nlinarith [mul_nonneg (sub_nonneg.2 h_a_lower_bound_val.le) (sub_nonneg.2 h_b_real_ge_2),
                    mul_nonneg (sub_nonneg.2 h_b_real_ge_2) (sub_nonneg.2 h_c_real_ge_2),
                    mul_nonneg (sub_nonneg.2 h_a_lower_bound_val.le) (sub_nonneg.2 h_c_real_ge_2)]
    positivity
    positivity

  have h_a_upper_bound_val : (a : ℝ) ≤ (63 : ℝ) / 25 := by
    rw [div_mul_eq_mul_div,div_le_iff] at h_a_upper_bound
    field_simp at h_a_upper_bound
    rw [le_div_iff (by positivity)] at h_a_upper_bound
    linarith
    norm_num

  have h_a_is_2 : a = 2 := by
    have _ : (a : ℝ) > 36 / 25 := h_a_lower_bound_val
    have  : (a : ℝ) ≤ 63 / 25 := by linarith
    simp [le_div_iff, div_lt_iff] at * <;> norm_cast at * <;> omega

  have h_eq_with_a_2 : (((b : ℝ) * (c : ℝ)) + (c : ℝ) + 1) / (2 * (b : ℝ) * (c : ℝ)) = (25 : ℝ) / 36 := by
    aesop <;> norm_cast

  have h_eq_bc_rearranged : 1 + ((c : ℝ) + 1) / ((b : ℝ) * (c : ℝ)) = (25 : ℝ) / 18 := by
    field_simp at * <;>
      nlinarith

  have h_bc_fraction_eq : ((c : ℝ) + 1) / ((b : ℝ) * (c : ℝ)) = (7 : ℝ) / 18 := by
    linarith

  have h_cross_mult_real : (18 : ℝ) * ((c : ℝ) + 1) = (7 : ℝ) * (b : ℝ) * (c : ℝ) := by
    rw [← inv_inj] at h_bc_fraction_eq
    rw [← inv_inj] at h_bc_fraction_eq <;> field_simp at h_bc_fraction_eq <;>linarith

  have h_cross_mult_int : (18 : ℤ) * ((c : ℤ) + 1) = (7 : ℤ) * (b : ℤ) * (c : ℤ) := by
    exact_mod_cast h_cross_mult_real

  have h_dio_rearranged : (18 : ℤ) = (c : ℤ) * (7 * (b : ℤ) - 18) := by
    repeat' linarith

  have h_7b_minus_18_pos : (7 : ℤ) * (b : ℤ) - 18 > 0 := by
    nlinarith

  have h_b_ge_3 : b ≥ 3 := by
    norm_num at h_b_real_ge_2 h_7b_minus_18_pos <;> omega

  have h_7b_minus_18_dvd_18 : (7 * (b : ℤ) - 18) ∣ 18 := by
    exact ⟨↑c, by linarith⟩

  have h_b_lt_6 : b < 6 := by
    contrapose! h_7b_minus_18_dvd_18
    rw [dvd_def]
    simp
    intro x h_abs
    first | nlinarith | norm_cast at *

  have h_b_ne_4 : b ≠ 4 := by
    contrapose! h_7b_minus_18_dvd_18
    norm_num [h_7b_minus_18_dvd_18] at *

  have h_b_ne_5 : b ≠ 5 := by
    case _ =>
      have h_test : 18 = 3 * 6 := by norm_num
      interval_cases b <;> norm_num at *

  interval_cases b <;>norm_cast at*
