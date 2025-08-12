import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_149 :
  (∑ k in Finset.filter (fun x => x % 8 = 5 ∧ x % 6 = 3) (Finset.range 50), k) = 66 := by

  classical
  unfold Finset.sum
  norm_cast