import Mathlib
import Aesop

open BigOperators Real Nat Topology Int

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Parser Elab Tactic

elab "focus' " tacs:tacticSeq1Indented : tactic => do
  match tacs.raw[0] with
  | .node _ _ args =>
    for tac in args do
      if tac[0].isMissing then continue
      focus (evalTactic tac)
  | _ => unreachable!

macro "by' " tacs:tacticSeq1Indented : term =>
  `(term| by focus' $tacs)


theorem aime_1988_p3 (x : ℝ) (h₀ : 1 < x)
  (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.logb 2 x ^ 2 = 27 := by'

  suffices h_logb_2_x_pos : 0 < Real.logb 2 x
  suffices h_logb_2_8_eq_3 : Real.logb 2 (8 : ℝ) = 3
  suffices h_change_base_log_val : Real.logb 8 (Real.logb 2 x) = Real.logb 2 (Real.logb 2 x) / 3
  suffices h_log_div_rule : Real.logb 2 (Real.logb 2 x / 3) = Real.logb 2 (Real.logb 2 x) - Real.logb 2 3
  suffices h_equation_v2 : Real.logb 2 (Real.logb 2 x) - Real.logb 2 (Real.logb 2 x) / 3 = Real.logb 2 3
  suffices h_equation_v4 : Real.logb 2 (Real.logb 2 x) = ((3 : ℝ) / 2) * Real.logb 2 3
  suffices h_equation_v5 : Real.logb 2 (Real.logb 2 x) = Real.logb 2 (3 ^ ((3 : ℝ) / 2))
  suffices h_squared_both_sides : (Real.logb 2 x) ^ 2 = (3 ^ ((3 : ℝ) / 2)) ^ 2
  suffices h_rhs_exponent_eval : ((3 : ℝ) / 2) * 2 = 3
  suffices h_final_power_eval : (3 : ℝ) ^ 3 = 27

  aesop <;> norm_cast
  convert h_final_power_eval using 1 <;> norm_num [Real.rpow_def_of_pos]
  field_simp [exp_half, exp_mul, exp_log] <;> norm_num [h_final_power_eval]
  norm_num [eq_comm] at*
  ring
    <;> norm_num
  field_simp [logb, _root_.pow_two] at h₀ h_logb_2_x_pos h_logb_2_8_eq_3 h_change_base_log_val h_log_div_rule h_equation_v2 h_equation_v4 h_equation_v5 ⊢
  rw [← Real.exp_eq_exp] at h_equation_v5
  field_simp [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 3), Real.exp_log] at h_equation_v5
  simp [h_equation_v5, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 3)]
  norm_num [show Real.log 3 * (3 / 2 : ℝ) = Real.log 3 * 3 / 2 by ring, exp_add] <;>
  ring
  try rw [h_equation_v4]
  simp (config := { unfoldPartialApp := true }) [logb, Real.log_rpow]
  field_simp [mul_assoc,mul_comm,mul_left_comm]
  nlinarith <;> rw [div_eq_mul_inv, ← sub_eq_zero]
  all_goals field_simp [logb] at *
  simp_all [mul_left_comm, mul_comm, mul_assoc]
  repeat' nlinarith [ Real.log_pos (by norm_num : (1 : ℝ) < 2 )]
  refine logb_div (by positivity) (by positivity)
  unfold logb at *
  field_simp [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] <;>
    rewrite [← mul_comm] <;> field_simp
  rw [logb_eq_iff_rpow_eq] <;> norm_num1
  refine' logb_pos (by norm_num) (by linarith)
