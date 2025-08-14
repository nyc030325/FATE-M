import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_629 : IsLeast { t : ℕ | 0 < t ∧ Nat.lcm 12 t ^ 3 = (12 * t) ^ 2 } 18 := by

  refine' ⟨⟨by norm_cast, _⟩, fun b ⟨hb, h⟩ ↦ _⟩ <;> norm_cast at *
  contrapose! h <;> norm_cast at *
  interval_cases b <;> simp_all (config := {decide := true})
    [Nat.pow_succ, Nat.pow_zero, hb]
