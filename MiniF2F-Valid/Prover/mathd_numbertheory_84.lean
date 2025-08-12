import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_84 : Int.floor ((9 : ℝ) / 160 * 100) = 5 := by

  erw [Int.floor_eq_iff.2] <;> norm_num