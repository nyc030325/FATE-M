import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_509 :
  Real.sqrt ((5 / Real.sqrt 80 + Real.sqrt 845 / 9 + Real.sqrt 45) / Real.sqrt 5) = 13 / 6 := by

  rw [Real.sqrt_eq_iff_sq_eq] <;> ring_nf <;> norm_num[Real.sq_sqrt]
  any_goals field_simp [show (√80 : ℝ) = √(4 * 4 * 5) by norm_num,
  show (√845 : ℝ) = √(13 * 13 * 5) by norm_cast, show (√45 : ℝ) = √(3 * 3 * 5) by norm_cast]
  all_goals norm_num [mul_assoc, mul_comm, mul_left_comm, mul_add]