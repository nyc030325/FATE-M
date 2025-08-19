import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_10 : abs ((120 : ℝ) / 100 * 30 - 130 / 100 * 20) = 10 := by

  norm_num [div_eq_mul_inv ,abs_mul]