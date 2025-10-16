import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_252 : 7! % 23 = 3 := by

  congr 1 <;> ring <;> norm_cast