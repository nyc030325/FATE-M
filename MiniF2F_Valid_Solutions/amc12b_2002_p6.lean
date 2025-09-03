import Mathlib
open BigOperators Real Nat Topology

theorem amc12b_2002_p6 (a b : ℝ) (h₀ : a ≠ 0 ∧ b ≠ 0)
  (h₁ : ∀ x, x ^ 2 + a * x + b = (x - a) * (x - b)) : a = 1 ∧ b = -2 := by

  exact ⟨by apply mul_left_cancel₀ h₀.1; nlinarith [h₁ 1, h₁ (-1), h₁ (-2)], by apply mul_left_cancel₀ h₀.1; nlinarith [h₁ 1, h₁ (-1), h₁ (2)]⟩