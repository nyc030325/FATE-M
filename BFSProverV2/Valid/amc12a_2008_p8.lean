import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2008_p8 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ^ 3 = 1)
  (h₂ : 6 * x ^ 2 = 2 * (6 * y ^ 2)) : x ^ 3 = 2 * Real.sqrt 2 := by

  have helper : y = 1 := by
    nlinarith [sq_nonneg (y^2 - 1)]
  cases helper <;> simp_all <;> norm_num
  nlinarith [Real.sqrt_pos.2 two_pos,
    Real.sq_sqrt (by norm_num : 0 ≤ (2 :ℝ)), mul_nonneg h₀.le (Real.sqrt_nonneg 2)]