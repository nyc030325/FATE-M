import Mathlib
open BigOperators Real Nat Topology

theorem numbertheory_sqmod4in01d (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by

  obtain ⟨k, rfl⟩|⟨k,rfl⟩  := Int.even_or_odd a <;> ring_nf <;> simp [mul_add, Int.mul_emod, Int.add_emod] <;> omega