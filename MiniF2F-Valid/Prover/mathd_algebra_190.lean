import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_190 : ((3 : ℝ) / 8 + 7 / 8) / (4 / 5) = 25 / 16 := by

  beta_reduce <;> norm_num