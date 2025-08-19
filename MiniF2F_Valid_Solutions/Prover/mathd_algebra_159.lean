import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_159 (b : ℝ) (f : ℝ → ℝ)
  (h₀ : ∀ x, f x = 3 * x ^ 4 - 7 * x ^ 3 + 2 * x ^ 2 - b * x + 1) (h₁ : f 1 = 1) : b = -2 := by

  linarith [linarith, h₀ 1, h₀ 2, h₀ 0, h₀ (-1)]