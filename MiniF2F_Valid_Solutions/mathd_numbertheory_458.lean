import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_458 (n : ℕ) (h₀ : n % 8 = 7) : n % 4 = 3 := by

  repeat' have := Nat.mod_add_div n 8; omega