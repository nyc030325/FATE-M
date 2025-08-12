import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_119 (d e : ℝ) (h₀ : 2 * d = 17 * e - 8) (h₁ : 2 * e = d - 9) : e = 2 := by

  linarith [( show (1:ℝ) ≠ 2 by norm_num )]