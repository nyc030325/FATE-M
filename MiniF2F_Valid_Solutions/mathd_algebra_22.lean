import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_22 : Real.logb (5 ^ 2) (5 ^ 4) = 2 := by

  rw [@logb_eq_iff_rpow_eq] <;> norm_num <;> trivial