import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_547 (x y : ℝ) (h₀ : x = 5) (h₁ : y = 2) : Real.sqrt (x ^ 3 - 2 ^ y) = 11 := by

  subst h₀ <;> subst h₁ <;>
  rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_cast