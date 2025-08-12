import Mathlib
open BigOperators Real Nat Topology

theorem algebra_amgm_sqrtxymulxmyeqxpy_xpygeq4 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x)
  (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : x + y ≥ 4 := by

  have mul_pos:= mul_pos h₀.1 h₀.2
  nlinarith [Real.sq_sqrt mul_pos.le, sq_nonneg (Real.sqrt (x * y) - 2),
    mul_pos, sq_nonneg (x - 2 * Real.sqrt (x * y) - y)]