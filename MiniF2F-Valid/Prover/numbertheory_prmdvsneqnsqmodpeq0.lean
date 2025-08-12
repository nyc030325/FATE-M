import Mathlib
open BigOperators Real Nat Topology

theorem numbertheory_prmdvsneqnsqmodpeq0 (n : ℤ) (p : ℕ) (h₀ : Nat.Prime p) :
  ↑p ∣ n ↔ n ^ 2 % p = 0 := by

  have := Fact.mk h₀
  simp [sq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]