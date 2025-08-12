import Mathlib
open BigOperators Real Nat Topology

theorem induction_sum2kp1npqsqm1 (n : ℕ) :
  ∑ k in Finset.range n, (2 * k + 3) = (n + 1) ^ 2 - 1 := by

  induction' n with d IH <;> simp [Finset.sum_range_succ, *] <;> { ring_nf; omega }