import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_77 (a b : ℝ) (f : ℝ → ℝ) (h₀ : a ≠ 0 ∧ b ≠ 0) (h₁ : a ≠ b)
  (h₂ : ∀ x, f x = x ^ 2 + a * x + b) (h₃ : f a = 0) (h₄ : f b = 0) : a = 1 ∧ b = -2 := by

  unhygienic aesop
  all_goals apply mul_left_cancel₀ left (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)])