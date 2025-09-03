import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_493 (f : ℝ → ℝ) (h₀ : ∀ x, f x = x ^ 2 - 4 * Real.sqrt x + 1) :
    f (f 4) = 70 := by

  norm_num [h₀ , show (√4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num, pow_three]
  rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_cast, Real.sqrt_sq] <;> norm_num