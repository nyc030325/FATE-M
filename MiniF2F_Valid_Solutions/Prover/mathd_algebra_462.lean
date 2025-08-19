import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_462 : ((1 : ℚ) / 2 + 1 / 3) * (1 / 2 - 1 / 3) = 5 / 36 := by

  norm_num
       <;> norm_num [Num.mul] <;> ring