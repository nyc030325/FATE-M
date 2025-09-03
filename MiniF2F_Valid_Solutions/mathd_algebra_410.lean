import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_410 (x y : ℝ) (h₀ : y = x ^ 2 - 6 * x + 13) : 4 ≤ y := by

  try rw [h₀]; nlinarith [sq_nonneg (x - 3 : ℝ)]