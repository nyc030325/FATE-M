import Mathlib
open BigOperators Real Nat Topology

theorem amc12_2000_p11 (a b : ℝ) (h₀ : a ≠ 0 ∧ b ≠ 0) (h₁ : a * b = a - b) :
    a / b + b / a - a * b = 2 := by

  rcases h₀ with ⟨ha, hb⟩ <;> field_simp <;> nlinarith [sq (a - b - 1)]