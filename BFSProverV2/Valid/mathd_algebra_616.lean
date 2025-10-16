import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_616 (f g : ℝ → ℝ) (h₀ : ∀ x, f x = x ^ 3 + 2 * x + 1)
    (h₁ : ∀ x, g x = x - 1) : f (g 1) = 1 := by

  norm_num [@h₀, @h₁, add_sub_cancel_left, add_sub_cancel_right]