import Mathlib
open BigOperators Real Nat Topology

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

theorem mathd_numbertheory_43 : IsGreatest { n : ℕ | 15 ^ n ∣ 942! } 233 := by

  refine ⟨?_, fun b hb => ?_⟩
  all_goals simp [factorial_succ, Nat.dvd_iff_mod_eq_zero] at *
  contrapose! hb
  induction' hb with b h generalising b <;> simp [*, pow_succ, Nat.mod_mul, Iff.intro] <;> ring
