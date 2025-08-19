import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_64 : IsLeast { x : ℕ | 30 * x ≡ 42 [MOD 47] } 39 := by

  refine' ⟨_, fun b hb => _⟩
  all_goals simp [Nat.ModEq, Nat.mul_mod, Nat.mod_add_mod] at * <;> try omega