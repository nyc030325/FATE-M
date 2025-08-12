import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_198 : 5 ^ 2005 % 100 = 25 := by

  apply Eq.trans <;> norm_num <;> rfl