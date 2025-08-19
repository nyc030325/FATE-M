import Mathlib
open BigOperators Real Nat Topology

theorem numbertheory_2dvd4expn (n : ℕ) (h₀ : n ≠ 0) : 2 ∣ 4 ^ n := by

  induction' n with np ih <;> simp [pow_succ] at * <;> omega