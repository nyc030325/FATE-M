import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_200 : 139 % 11 = 7 := by

  rw [← Nat.mod_add_div 139 11] <;> norm_num