import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_455 (x : ℝ) (h₀ : 2 * (2 * (2 * (2 * x))) = 48) : x = 3 := by

  refine eq_of_sub_eq_zero (by linarith)