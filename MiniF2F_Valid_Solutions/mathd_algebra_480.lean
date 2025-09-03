import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_480 (f : ℝ → ℝ) (h₀ : ∀ x < 0, f x = -x ^ 2 - 1)
  (h₁ : ∀ x, 0 ≤ x ∧ x < 4 → f x = 2) (h₂ : ∀ x ≥ 4, f x = Real.sqrt x) : f π = 2 := by

  rw [h₁ _] <;>
  norm_num [pi_pos.le, pi_le_four]
  pi_upper_bound [1]
  nlinarith [ Real.sqrt_pos.2 two_pos, Real.sq_sqrt two_pos.le]