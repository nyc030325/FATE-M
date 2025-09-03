import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2011_p18 (x y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2) :
  x ^ 2 - 6 * x + y ^ 2 ≤ 8 := by

  cases' abs_cases (x + y) with m m <;> cases' abs_cases (x - y) with n n <;> simp [m, n] at h₀ ⊢ <;>
    nlinarith [sq (x - 2 * y), sq x, sq (x + 2 * y)]