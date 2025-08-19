import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_335 (n : ℕ) (h₀ : n % 7 = 5) : 5 * n % 7 = 4 := by

  rewrite [Nat.mul_mod] <;> norm_num [h₀]