import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_543 : (∑ k in Nat.divisors (30 ^ 4), 1) - 2 = 123 := by

  rewrite [Nat.divisors] <;> native_decide