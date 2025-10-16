import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_101 (x : ℝ) (h₀ : x ^ 2 - 5 * x - 4 ≤ 10) : x ≥ -2 ∧ x ≤ 7 := by

  constructor <;> nlinarith [sq_abs (x - 1 / 2 * 5) ]