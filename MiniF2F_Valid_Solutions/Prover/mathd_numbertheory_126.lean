import Mathlib
import Aesop

open BigOperators Real Nat Topology Int

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mathd_numbertheory_126 : IsLeast {a : ℕ | ∃ x : ℕ, Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} 8 := by

  simp only [IsLeast, ge_iff_le, Set.mem_setOf_eq, not_forall, exists_prop]
  aesop (add simp lowerBounds)
  by_contra h
  interval_cases a <;> simp_all (config := {decide := true })
