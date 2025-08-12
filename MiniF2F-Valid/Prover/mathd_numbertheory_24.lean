import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_24 : (∑ k in Finset.Icc 1 9, 11 ^ k) % 100 = 59 := by

  solve| rfl | apply symm