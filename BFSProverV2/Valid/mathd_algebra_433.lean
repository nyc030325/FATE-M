import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_433 (f : ℝ → ℝ) (h₀ : ∀ x, f x = 3 * Real.sqrt (2 * x - 7) - 8) : f 8 = 1 := by

  norm_num [Real.sqrt_eq_zero_of_nonpos, h₀]
    <;> norm_num
  simp [show √9 = √(3 * 3) by ring, Real.sqrt_mul] <;> norm_num1
