import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_109 (a b : ℝ) (h₀ : 3 * a + 2 * b = 12) (h₁ : a = 4) : b = 0 := by

  linarith [h₀, (show a = 4 from h₁)]