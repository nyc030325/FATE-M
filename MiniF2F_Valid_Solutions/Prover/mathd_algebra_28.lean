import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_28 (c : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 + 5 * x + c)
  (h₁ : ∃ x, f x ≤ 0) : c ≤ 25 / 8 := by

  cases h₁ with | intro z hz => have := h₀ z; nlinarith [sq (z + 5 / 4)]