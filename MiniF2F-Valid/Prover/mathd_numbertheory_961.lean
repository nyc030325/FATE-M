import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_961 : 2003 % 11 = 1 := by

  norm_num[succ_eq_add_one, Nat.add_mod]