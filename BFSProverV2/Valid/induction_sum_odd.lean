import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem induction_sum_odd (n : ℕ) : (∑ k in Finset.range n, (2 * k + 1)) = n ^ 2 := by

  induction' n with n hypNat
  case zero     => rfl
  simp [Finset.sum_range_succ, hypNat, add_sq]
  ring
