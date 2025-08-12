import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_202 : (19 ^ 19 + 99 ^ 99) % 10 = 8 := by

  simp [add_comm      , Nat.add_mod   , Nat.pow_mod  ]