import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_510 (x y : ℝ) (h₀ : x + y = 13) (h₁ : x * y = 24) :
  Real.sqrt (x ^ 2 + y ^ 2) = 11 := by

  rewrite [Real.sqrt_eq_iff_sq_eq] <;> nlinarith <;> norm_num <;> linarith