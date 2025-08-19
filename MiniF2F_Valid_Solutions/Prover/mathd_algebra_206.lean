import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_206 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = x ^ 2 + a * x + b) (h₁ : 2 * a ≠ b)
  (h₂ : f (2 * a) = 0) (h₃ : f b = 0) : a + b = -1 := by

  simp only [h₀] at h₂ h₃ <;>
   apply mul_left_cancel₀ (sub_ne_zero_of_ne <| sub_ne_zero_of_ne h₁) <;>
   nlinarith