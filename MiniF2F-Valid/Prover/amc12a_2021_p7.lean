import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2021_p7 (x y : ℝ) : 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by

  nlinarith [sq_abs (x * y + x + y - 1), sq (x - y)]