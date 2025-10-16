import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2003_p24 :
  IsGreatest { y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a) }
    0 := by

  simp [IsGreatest, IsLeast, upperBounds, lowerBounds]
  aesop (add simp logb)
  exists 2, 2
  field_simp [Real.log_div] <;> norm_num
  have : 0 < x := by linarith
  have hx1  : 0 < x_1 := by linarith
  rw [Real.log_div, Real.log_div]
  rw [div_add_div, div_le_iff]
  any_goals nlinarith [Real.log_le_log (by positivity) a_2, Real.log_pos a_1]