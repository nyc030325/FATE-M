import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_151 : Int.ceil (Real.sqrt 27) - Int.floor (Real.sqrt 26) = 1 := by

  rw [Int.ceil_eq_iff.mpr, Int.floor_eq_iff.mpr] <;> norm_num [Real.sqrt_lt, Real.lt_sqrt] <;> norm_cast
  rw [sub_eq_iff_eq_add] <;> norm_cast
  exact 5
  all_goals norm_num[Real.sqrt_lt, Real.lt_sqrt, Real.le_sqrt, Real.sqrt_le_iff]