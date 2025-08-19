import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_568 (a : ℝ) :
    (a - 1) * (a + 1) * (a + 2) - (a - 2) * (a + 1) = a ^ 3 + a ^ 2 := by

  by_cases a_1 : a = 1 <;> ring