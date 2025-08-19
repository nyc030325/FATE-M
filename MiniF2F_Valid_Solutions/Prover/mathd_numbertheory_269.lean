import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_269 : (2005 ^ 2 + 2005 ^ 0 + 2005 ^ 0 + 2005 ^ 5) % 100 = 52 := by

  norm_num [pow_zero, pow_succ, Nat.add_mod, Nat.mul_mod]