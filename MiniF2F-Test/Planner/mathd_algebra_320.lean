import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_320
  (x : ℝ)
  (a b c : ℕ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 ≤ x)
  (h₁ : 2 * x^2 = 4 * x + 9)
  (h₂ : x = (a + Real.sqrt b) / c)
  (h₃ : c = 2) :
  a + b + c = 26 := by

  have h_standard_form : 2 * x ^ 2 - 4 * x - 9 = 0 := by
    linarith [ sq_nonneg ((x - 2 : ℝ) ^ 2) ]

  have h_discriminant : (-4 : ℝ) ^ 2 - 4 * (2 : ℝ) * (-9 : ℝ) = 88 := by
    norm_num [mul_pow, ← h₂]

  have h_x_solutions : x = (4 + Real.sqrt 88) / 4 ∨ x = (4 - Real.sqrt 88) / 4 := by
    simp [← sub_eq_zero, ← mul_eq_mul_right_iff] at *
    on_goal 1 => ring_nf
    rw [Real.sq_sqrt, ← sub_eq_zero] <;>norm_num
    nlinarith
      <;> rw [h₃] at *
      <;> field_simp at *
      <;> nlinarith

  have h_sqrt_88_gt_4_sq : (88 : ℝ) > 16 := by
    norm_num <;> decide

  have h_sqrt_88_gt_4 : Real.sqrt 88 > 4 := by
    iterate 1 refine Real.lt_sqrt_of_sq_lt ?_ <;> norm_num1 at *

  have h_numerator_of_neg_sol_is_neg : (4 : ℝ) - Real.sqrt 88 < 0 := by
    linarith![h_sqrt_88_gt_4]

  have h_neg_sol_is_neg : ((4 : ℝ) - Real.sqrt 88) / 4 < 0 := by
    exact div_neg_of_neg_of_pos h_numerator_of_neg_sol_is_neg (by linarith)

  have h_x_is_pos_root : x = (4 + Real.sqrt 88) / 4 := by
    cases h_x_solutions <;> (first | linarith | nlinarith)

  have h_sqrt_88_decomp : (88 : ℝ) = 4 * 22 := by
    ring
    <;> norm_cast

  have h_sqrt_88_simp : Real.sqrt 88 = Real.sqrt (4 * 22) := by
    rw [h_sqrt_88_decomp]

  have h_sqrt_88_pull_out_4 : Real.sqrt (4 * 22) = Real.sqrt 4 * Real.sqrt 22 := by
    apply Real.sqrt_mul (by norm_num)

  have h_sqrt_88_final : Real.sqrt 88 = 2 * Real.sqrt 22 := by
    rw [h_sqrt_88_simp, h_sqrt_88_pull_out_4]  <;> simp [show √4 = √(2 * 2) by ring] <;> norm_num

  have h_x_subst_sqrt : x = (4 + 2 * Real.sqrt 22) / 4 := by
    rw [h_x_is_pos_root, h_sqrt_88_final]

  have h_x_factor_numerator : x = (2 * (2 + Real.sqrt 22)) / 4 := by
    on_goal 1 => convert h_x_subst_sqrt using 1 <;> ring

  have h_x_simplified : x = (2 + Real.sqrt 22) / 2 := by
    convert h_x_factor_numerator using 1 <;> ring

  have h_x_from_hypotheses : x = ((a : ℝ) + Real.sqrt (b : ℝ)) / (c : ℝ) := by
    exact h₂

  have h_x_from_hypotheses_c_subst : x = ((a : ℝ) + Real.sqrt (b : ℝ)) / 2 := by
    simp_all [add_assoc, mul_assoc] <;>
    ring

  have h_equated_forms : ((a : ℝ) + Real.sqrt (b : ℝ)) / 2 = (2 + Real.sqrt 22) / 2 := by
    aesop (add simp [div_eq_mul_inv])

  have h_numerators_equal : (a : ℝ) + Real.sqrt (b : ℝ) = 2 + Real.sqrt 22 := by
    field_simp at h_equated_forms <;> try simp_all

  have h_isolate_sqrt_b : Real.sqrt (b : ℝ) = ((2 : ℝ) - (a : ℝ)) + Real.sqrt 22 := by
    nlinarith

  have h_squared_both_sides : (Real.sqrt (b : ℝ)) ^ 2 = (((2 : ℝ) - (a : ℝ)) + Real.sqrt 22) ^ 2 := by
    rw [h_isolate_sqrt_b]

  have h_lhs_squared_simp : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := by
    simp

  have h_rhs_squared_expanded : (((2 : ℝ) - (a : ℝ)) + Real.sqrt 22) ^ 2 = ((2 : ℝ) - (a : ℝ)) ^ 2 + 22 + 2 * ((2 : ℝ) - (a : ℝ)) * Real.sqrt 22 := by
    ring_nf
    simp [sq, pow_two]
    <;> norm_num
    <;>ring

  have h_eq_after_squaring : (b : ℝ) = ((2 : ℝ) - (a : ℝ)) ^ 2 + 22 + 2 * ((2 : ℝ) - (a : ℝ)) * Real.sqrt 22 := by
    rw [h_lhs_squared_simp, h_rhs_squared_expanded] at h_squared_both_sides
    assumption

  have h_isolate_irrational_term : (b : ℝ) - ((2 : ℝ) - (a : ℝ)) ^ 2 - 22 = 2 * ((2 : ℝ) - (a : ℝ)) * Real.sqrt 22 := by
    linarith

  have h_lhs_is_rational : ∃ q : ℚ, (b : ℝ) - ((2 : ℝ) - (a : ℝ)) ^ 2 - 22 = ↑q := by
    exact ⟨ (b - (2 - a) ^ 2 - 22 : ℤ), by simp ⟩

  have h_sqrt_22_is_irrational : Irrational (Real.sqrt 22) := by
    refine irrational_sqrt_ofNat_iff.mpr ?_
    on_goal 1 => by_contra h_sq
    obtain ⟨n, hn22⟩ := h_sq
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := ( Nat.even_or_odd n ) <;> ring_nf at hn22 ⊢ <;> omega

  have h_rational_factor_must_be_zero : 2 * ((2 : ℝ) - (a : ℝ)) = 0 := by
    obtain ⟨q, h_q⟩ :=  h_lhs_is_rational
    rw [h_q] at h_isolate_irrational_term
    by_contra h_nonzero
    apply h_sqrt_22_is_irrational
    exact ⟨q / (2 * (2 - a) : ℚ), by field_simp [h_isolate_irrational_term, mul_comm]⟩

  have h_a_minus_2_is_zero : (2 : ℝ) - (a : ℝ) = 0 := by
    linarith

  have a_val : a = 2 := by
    exact_mod_cast( by linarith : (a : ℝ) = 2 )

  have h_subst_a_into_isolated_eq : (b : ℝ) - ((2 : ℝ) - (2 : ℝ)) ^ 2 - 22 = 2 * ((2 : ℝ) - (2 : ℝ)) * Real.sqrt 22 := by
    aesop

  have h_subst_a_simplifies_to : (b : ℝ) - 0 - 22 = 0 := by
    simp at h_subst_a_into_isolated_eq
    norm_num [h_subst_a_into_isolated_eq]

  have b_val : b = 22 := by
    simp_all [sub_eq_zero] <;> norm_cast at * <;> linarith

  have c_val : c = 2 := by
    assumption
              <;> norm_cast

  have final_sum : (a : ℕ) + b + c = 2 + 22 + 2 := by
    rw [a_val,b_val,c_val]

  exact final_sum.trans (by norm_cast)
