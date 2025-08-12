import Mathlib
open BigOperators Real Nat Topology

theorem algebra_sqineq_2unitcircatblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by

  nlinarith [sq_nonneg (a - b), pow_nonneg (sq_nonneg a) 4]