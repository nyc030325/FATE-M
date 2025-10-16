import Mathlib
open BigOperators Real Nat Topology

theorem algebra_sqineq_36azm9asqle36zsq (z a : ℝ) : 36 * (a * z) - 9 * a ^ 2 ≤ 36 * z ^ 2 := by

  nlinarith [sq_nonneg (6 * z - 3 * a), sq_nonneg (6 * z + 3 * a)]