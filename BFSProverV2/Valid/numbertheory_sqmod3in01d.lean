import Mathlib
open BigOperators Real Nat Topology

theorem numbertheory_sqmod3in01d (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by

  have help : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 ∨ a % 3 = -1 ∨ a % 3 = -2 := by omega
  rcases help with h | h | h | h | h <;> simp [sq, Int.mul_emod, h]