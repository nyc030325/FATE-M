import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_466 : (∑ k in Finset.range 11, k) % 9 = 1 := by

  next => norm_cast