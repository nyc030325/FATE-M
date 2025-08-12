import Mathlib
open BigOperators Real Nat Topology

theorem induction_divisibility_3divnto3m2n (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by

  induction n <;> simp [pow_succ, Nat.succ_eq_add_one, *] at * <;>
    ring_nf at* <;>
    omega