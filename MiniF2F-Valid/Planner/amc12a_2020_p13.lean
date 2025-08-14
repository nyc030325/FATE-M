import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2020_p13 (a b c : ℕ) (n : NNReal) (h_n_pos : 0 < n) (h₀ : n ≠ 1) (h₁ : 1 < a ∧ 1 < b ∧ 1 < c)
  (h₂ : (n * (n * n ^ ((1 : ℝ) / c)) ^ ((1 : ℝ) / b)) ^ ((1 : ℝ) / a) = (n ^ 25) ^ ((1 : ℝ) / 36)) : b = 3 := by

  have h_n_real_pos : (0 : ℝ) < n := by
    simp [h_n_pos]

  have h_rhs : (n ^ 25) ^ ((1 : ℝ) / 36) = n ^ ((25 : ℝ) / 36) := by
    simp [← NNReal.rpow_mul, mul_assoc, mul_right_comm]
    all_goals norm_cast  at *
    try field_simp
    let h_n := h_n_pos
    repeat rw [← NNReal.rpow_natCast]
    rw[← NNReal.rpow_mul ] <;> norm_cast
    norm_num [mul_one ]

  have h_lhs_p1 : n * n ^ ((1 : ℝ) / c) = n ^ (1 + (1 : ℝ) / c) := by
    simp [← NNReal.rpow_add, h_n_pos, h₀]
    on_goal 1 =>nth_rewrite 1 [← NNReal.rpow_one n]
    rw [←NNReal.rpow_add] <;>field_simp
    repeat'

  have h_lhs_p2 : (n ^ (1 + (1 : ℝ) / c)) ^ ((1 : ℝ) / b) = n ^ ((1 + (1 : ℝ) / c) * ((1 : ℝ) / b)) := by
    rw [NNReal.rpow_mul]

  have h_lhs_p2_exp : (1 + (1 : ℝ) / c) * ((1 : ℝ) / b) = (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c) := by
    ring_nf

  have h_lhs_p3 : n * n ^ ((1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) = n ^ (1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) := by
    nth_rewrite 1 [← NNReal.rpow_one n]
    rw[←NNReal.rpow_add ]
    ring_nf
    aesop (add simp [nonpos_iff_eq_zero, NNReal.coe_eq_zero])

  have h_lhs_p4 : (n ^ (1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c))) ^ ((1 : ℝ) / a) = n ^ ((1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) * ((1 : ℝ) / a)) := by
    rw[NNReal.rpow_mul]

  have h_lhs_p4_exp : (1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c)) * ((1 : ℝ) / a) = (1 : ℝ) / a + (1 : ℝ) / (a * b) + (1 : ℝ) / (a * b * c) := by
    field_simp [mul_add, add_mul] <;>
      ring_nf

  have h_lhs_final : (n * (n * n ^ ((1 : ℝ) / c)) ^ ((1 : ℝ) / b)) ^ ((1 : ℝ) / a) = n ^ ((1 : ℝ) / a + (1 : ℝ) / ((a : ℝ) * (b : ℝ)) + (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ))) := by
    rw[h_lhs_p1, h_lhs_p2, h_lhs_p2_exp, h_lhs_p3, h_lhs_p4, h_lhs_p4_exp]

  have h_exponents_equal : (1 : ℝ) / a + (1 : ℝ) / ((a : ℝ) * (b : ℝ)) + (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) = (25 : ℝ) / 36 := by
    erw [← NNReal.coe_inj] at *
    erw [h_lhs_final] at h₂
    revert h_n_real_pos h_rhs h_lhs_p1 h_lhs_p2 h_lhs_p2_exp h_lhs_p3 h_lhs_p4 h_lhs_p4_exp h_lhs_final
    simp_all [← Real.rpow_natCast, ← Real.rpow_mul]
    aesop (add simp [Real.rpow_def_of_pos])

  have h_sum_as_fraction : (1 : ℝ) / a + (1 : ℝ) / ((a : ℝ) * (b : ℝ)) + (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) = (((b : ℝ) * (c : ℝ)) + (c : ℝ) + 1) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by
    rw [add_comm, add_assoc]
    obtain ⟨lb, _, _⟩ := h₁
    field_simp <;>ring_nf

  have h_fraction_eq : (((b : ℝ) * (c : ℝ)) + (c : ℝ) + 1) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) = (25 : ℝ) / 36 := by
    simp_all only [ne_eq]

  have h_a_real_ge_2 : (a : ℝ) ≥ 2 := by
    aesop?

  have h_b_real_ge_2 : (b : ℝ) ≥ 2 := by
    norm_cast at * <;> omega

  have h_c_real_ge_2 : (c : ℝ) ≥ 2 := by
    exact_mod_cast h₁.2.2

  have h_a_lower_bound : (1 : ℝ) / a < (25 : ℝ) / 36 := by
    rw [div_lt_div_iff] <;> norm_cast <;> linarith

  have h_a_lower_bound_val : (a : ℝ) > (36 : ℝ) / 25 := by
    rw [gt_iff_lt, one_div] at *
    rw [inv_lt] at h_a_lower_bound
    norm_num [NNReal] at *
    apply h_a_lower_bound
    positivity
    norm_num

  have h_term_in_a_paren_le : 1 + (1 : ℝ) / b + (1 : ℝ) / ((b : ℝ) * c) ≤ (7 : ℝ) / 4 := by
    calc
      1 + 1 / (b : ℝ) + 1 / ((b : ℝ) * c) ≤ 1 + 1 / 2 + 1 / (2 * 2) := by gcongr
      _ = 7 / 4 := by norm_num1

  have h_a_upper_bound : (25 : ℝ) / 36 ≤ (1 / (a : ℝ)) * ((7 : ℝ) / 4) := by
    contrapose h_a_lower_bound_val
    first | norm_cast at * |rw [gt_iff_lt]
    simp_all
    field_simp at h_a_lower_bound_val
    field_simp [mul_comm, mul_assoc,mul_left_comm] at *
    rw [div_eq_mul_inv] at *
    rw [←sub_nonneg]
    field_simp [h₀] at *
    on_goal 1 => rw [div_nonneg_iff]
    norm_cast at * <;> aesop
    simp [Int.subNatNat_eq_coe]
    contrapose h_term_in_a_paren_le
    field_simp at * <;> norm_cast at *
    rw [div_lt_div_iff] <;>norm_cast <;>repeat' (nlinarith)
    contrapose! h_a_lower_bound_val
    rw [_root_.div_le_div_iff] <;> norm_cast <;> nlinarith

  have h_a_upper_bound_val : (a : ℝ) ≤ (63 : ℝ) / 25 := by
    rw[← inv_div] at h_a_upper_bound
    norm_num at h_a_upper_bound
    field_simp [mul_comm, *] at h_a_upper_bound
    rw [le_div_iff (by positivity)] at h_a_upper_bound  <;> norm_num1 at * <;> nlinarith

  have h_a_is_2 : a = 2 := by
    rcases a with (_ | _ | _ | _ | _ | _ | _ | a ) <;> norm_num at h_a_lower_bound_val h_a_upper_bound_val <;> simp_all
    repeat field_simp [← add_assoc] at * <;> linarith [h₁.1, h₁.2, h_a_lower_bound_val, h_a_upper_bound_val]

  have h_eq_with_a_2 : (((b : ℝ) * (c : ℝ)) + (c : ℝ) + 1) / (2 * (b : ℝ) * (c : ℝ)) = (25 : ℝ) / 36 := by
    simp_all

  have h_eq_bc_rearranged : 1 + ((c : ℝ) + 1) / ((b : ℝ) * (c : ℝ)) = (25 : ℝ) / 18 := by
    rw [← inv_inj] at h_eq_with_a_2
    field_simp at * <;> try linarith

  have h_bc_fraction_eq : ((c : ℝ) + 1) / ((b : ℝ) * (c : ℝ)) = (7 : ℝ) / 18 := by
    linarith

  have h_cross_mult_real : (18 : ℝ) * ((c : ℝ) + 1) = (7 : ℝ) * (b : ℝ) * (c : ℝ) := by
    rw [← inv_inj] at h_bc_fraction_eq
    field_simp at h_bc_fraction_eq <;> nlinarith

  have h_cross_mult_int : (18 : ℤ) * ((c : ℤ) + 1) = (7 : ℤ) * (b : ℤ) * (c : ℤ) := by
    exact_mod_cast h_cross_mult_real

  have h_dio_rearranged : (18 : ℤ) = (c : ℤ) * (7 * (b : ℤ) - 18) := by
    linarith

  have h_7b_minus_18_pos : (7 : ℤ) * (b : ℤ) - 18 > 0 := by
    nlinarith

  have h_b_ge_3 : b ≥ 3 := by
    by_contra h_b_lt_3
    interval_cases b <;> norm_num at * <;> all_goals try omega

  have h_7b_minus_18_dvd_18 : (7 * (b : ℤ) - 18) ∣ 18 := by
    use c
    linarith

  have h_b_lt_6 : b < 6 := by
    contrapose! h_7b_minus_18_dvd_18
    first |nlinarith |simp [h_b_ge_3]

  have h_b_ne_4 : b ≠ 4 := by
    first
      | nlinarith
      | contrapose h_7b_minus_18_dvd_18

  have h_b_ne_5 : b ≠ 5 := by
    first
      |nlinarith
      |rw [h_eq_with_a_2] at h_cross_mult_int; omega

  interval_cases b <;> norm_cast
