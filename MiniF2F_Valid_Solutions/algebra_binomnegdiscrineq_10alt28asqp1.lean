import Mathlib
open BigOperators Real Nat Topology

theorem algebra_binomnegdiscrineq_10alt28asqp1 (a : ℝ) : 10 * a ≤ 28 * a ^ 2 + 1 := by

  nlinarith [sq_nonneg (a - 5/14), sq_nonneg (a - 2/7)]