import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_156 (n : ℕ) (h₀ : 0 < n) : Nat.gcd (n + 7) (2 * n + 1) ≤ 13 := by

  rcases n with (_ | _ | _ | _ | _ | _ | _)
  any_goals simp [Nat.gcd_add_self_right, show 2 * (0 + 1) + 1 = 3 by rfl]
  simp [two_mul]
  simp [add_comm, add_left_comm, add_assoc]
  apply Nat.gcd_le_left <;>omega