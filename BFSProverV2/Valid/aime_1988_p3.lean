import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aime_1988_p3 (x : ℝ) (h₀ : 1 < x)
  (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.logb 2 x ^ 2 = 27 := by

  have h_logb_2_x_pos : 0 < Real.logb 2 x
  rw [logb_pos_iff] <;> linarith![h₀]

  have h_logb_2_8_eq_3 : Real.logb 2 (8 : ℝ) = 3
  erw [logb_eq_iff_rpow_eq] <;> norm_num [_root_.pow_succ]

  have h_change_base_log_val : Real.logb 8 (Real.logb 2 x) = Real.logb 2 (Real.logb 2 x) / 3
  field_simp [logb,← h_logb_2_8_eq_3]

  have h_log_div_rule : Real.logb 2 (Real.logb 2 x / 3) = Real.logb 2 (Real.logb 2 x) - Real.logb 2 3
  rw [logb_div] <;> try linarith

  have h_equation_v2 : Real.logb 2 (Real.logb 2 x) - Real.logb 2 (Real.logb 2 x) / 3 = Real.logb 2 3
  field_simp  at *
  simp_all [logb, mul_comm, mul_assoc, mul_left_comm]
  erw [show Real.log 8 = Real.log (2 ^ 3) by norm_cast, Real.log_pow] at *
  replace h_log_div_rule := congrArg (fun x => x / (Real.log 2 : ℝ)) h_log_div_rule
  ring_nf at * <;>aesop
  field_simp [← mul_assoc] at *
  on_goal -1 =>
    rw [← sub_eq_zero] at h₁
  nlinarith [h_log_div_rule, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

  have h_equation_v4 : Real.logb 2 (Real.logb 2 x) = ((3 : ℝ) / 2) * Real.logb 2 3
  apply Eq.symm <;> (nlinarith)

  have h_equation_v5 : Real.logb 2 (Real.logb 2 x) = Real.logb 2 (3 ^ ((3 : ℝ) / 2))
  simp [ h_equation_v4 ]
  field_simp [logb, Real.log_div, Real.log_rpow, Nat.cast_ofNat]

  have h_squared_both_sides : (Real.logb 2 x) ^ 2 = (3 ^ ((3 : ℝ) / 2)) ^ 2
  convert rfl using 2
  rewrite [logb_eq_iff_rpow_eq] at h_equation_v5
  aesop (add simp Real.rpow_def_of_pos)
  field_simp [exp_half, Real.exp_mul, Real.exp_log] at h_equation_v5 ⊢
  simp_all [pow_three, Real.sqrt_eq_iff_sq_eq]
  norm_num
  norm_num
  exact h_logb_2_x_pos

  have h_rhs_exponent_eval : ((3 : ℝ) / 2) * 2 = 3
  simp [ division_def, mul_comm]

  have h_final_power_eval : (3 : ℝ) ^ 3 = 27
  focus on_goal -1 => norm_num

  try convert h_squared_both_sides
  norm_num [Real.rpow_def_of_pos <| zero_lt_three' ℝ]
  field_simp [exp_mul, exp_log] <;> all_goals norm_num [h_logb_2_8_eq_3, h_final_power_eval]
  simp [exp_half, exp_mul, exp_log] <;> norm_num1
  repeat rw [Real.sq_sqrt]; norm_cast
