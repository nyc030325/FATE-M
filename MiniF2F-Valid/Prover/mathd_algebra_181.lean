import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_181 (n : ℝ) (h₀ : n ≠ 3) (h₁ : (n + 5) / (n - 3) = 2) : n = 11 := by

  rcases eq_or_ne (n - 3) 0 with hx | hx <;> field_simp [sub_ne_zero, h₀] at h₁ <;> linarith