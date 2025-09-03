import Mathlib
open BigOperators Real Nat Topology

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

theorem imo_1965_p1 (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 2 * Real.pi)
  (h₂ : 2 * Real.cos x ≤ abs (Real.sqrt (1 + Real.sin (2 * x)) - Real.sqrt (1 - Real.sin (2 * x))))
  (h₃ : abs (Real.sqrt (1 + Real.sin (2 * x)) - Real.sqrt (1 - Real.sin (2 * x))) ≤ Real.sqrt 2) :
  Real.pi / 4 ≤ x ∧ x ≤ 7 * Real.pi / 4 := by

  replace h₀ : 0 ≤ x := h₀
  constructor <;>contrapose h₂
  all_goals simp_all [sin_two_mul, cos_two_mul]
  all_goals apply lt_of_le_of_lt h₃
  all_goals repeat' rw [Real.sqrt_lt'] <;> norm_num
  repeat' rw [abs_le] at *
  all_goals aesop (add simp [sq])
  any_goals nlinarith[Real.sin_sq_add_cos_sq x, Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith), Real.cos_sq_add_sin_sq x, Real.cos_pos_of_mem_Ioo ⟨by linarith, h₂.trans (by linarith)⟩]
  any_goals
    rw [← sub_pos]
  any_goals field_simp [mul_comm, mul_assoc, mul_left_comm]
  any_goals contrapose h₀
  any_goals contrapose h₀; norm_num at h₀
  all_goals simp [← sub_pos]
  all_goals ring_nf; norm_num
  any_goals rw [ Real.sqrt_le_left] at * <;> norm_num
  any_goals first
  | nlinarith [Real.sqrt_nonneg <| 1 + 2 * sin x * cos x, Real.sqrt_nonneg <| 1 - 2 * sin x * cos x, Real.sin_sq_add_cos_sq x]
  | linarith [Real.sq_sqrt two_pos.le, Real.sq_sqrt (by nlinarith : 0 ≤ 1 + 2 * sin x * cos x), Real.sq_sqrt (by nlinarith : 0 ≤ 1 - 2 * sin x * cos x), sin_sq_add_cos_sq x]
  all_goals ring_nf at *
  any_goals nth_rw 1 [← sub_pos]
  all_goals norm_num at *
  all_goals nth_rewrite 1 [← cos_sub_two_pi]
  any_goals rw [ Real.cos_sq]
  any_goals simp [sub_eq_add_neg, cos_add]
  any_goals ring_nf at * <;> norm_num
  repeat' rw [Real.cos_sub]; ring
  any_goals
    rw [show Real.pi * 4 = Real.pi + Real.pi + Real.pi + Real.pi by ring]
    simp [Real.cos_add, Real.sin_add]
  any_goals
    rw [← cos_sub_two_pi]; ring
  any_goals try rw [← cos_sub_two_pi]; apply cos_pos_of_mem_Ioo <;> constructor <;> linarith [h₂]
  any_goals nth_rewrite 1 [sub_eq_add_neg, cos_add]; ring
  all_goals simp [_root_.sq] at *
  any_goals simp [show Real.pi * 2 = 2 * Real.pi by ring] at *
  on_goal 2 => rw [← cos_sub_two_pi]
  any_goals apply_rules [cos_pos_of_mem_Ioo]
  any_goals constructor <;> try linarith [pi_pos]
  all_goals ring_nf at *
  try linarith [Real.pi_pos, h₂]
