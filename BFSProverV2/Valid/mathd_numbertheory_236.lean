import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_236 : 1999 ^ 2000 % 5 = 1 := by

  apply Eq.symm  <;> norm_cast