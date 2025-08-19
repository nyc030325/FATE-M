import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_169 : Nat.gcd 20! 200000 = 40000 := by

  dsimp [Nat.factorial]