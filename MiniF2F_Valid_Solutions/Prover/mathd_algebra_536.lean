import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_536 : ↑3! * ((2 : ℝ) ^ 3 + Real.sqrt 9) / 2 = (33 : ℝ) := by

  field_simp [show √9 = √(3 * (3 : ℝ)) by norm_num, pow_three] <;> norm_cast <;> ring