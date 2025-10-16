import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_155 :
  Finset.card (Finset.filter (fun x => x % 19 = 7) (Finset.Icc 100 999)) = 48 := by

  simpa only [Finset.card_map] using by native_decide