import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_403 : (∑ k in Nat.properDivisors 198, k) = 270 := by

  congr 2              <;> norm_num