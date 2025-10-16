import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_437 (x y : ℝ) (n : ℤ) (h₀ : x ^ 3 = -45) (h₁ : y ^ 3 = -101) (h₂ : x < n)
  (h₃ : ↑n < y) : n = -4 := by

  rcases n with _ | _ | _ | _
  any_goals aesop (add simp [pow_three])
  any_goals nlinarith [ sq_nonneg (x), sq_nonneg (y), sq_nonneg (x + y)]