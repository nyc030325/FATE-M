import Mathlib
open BigOperators Real Nat Topology

theorem algebra_sqineq_2at2pclta2c2p41pc (a c : ℝ) :
  2 * a * (2 + c) ≤ a ^ 2 + c ^ 2 + 4 * (1 + c) := by

  rcases le_or_lt a (2 + c) with x | x <;> nlinarith [sq_nonneg (a + c - 2), sq_nonneg
    (a - c)]
