import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_131 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2)
  (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 1 / (a - 1) + 1 / (b - 1) = -1 := by

  cases' Ne.lt_or_lt h₃ with h₃ h₃
  any_goals rw [div_add_div, div_eq_iff] <;>nlinarith [h₀ a, h₀ b]