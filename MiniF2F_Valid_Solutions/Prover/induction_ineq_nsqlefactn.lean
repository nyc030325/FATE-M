import Mathlib
open BigOperators Real Nat Topology

theorem induction_ineq_nsqlefactn (n : ℕ) (h₀ : 4 ≤ n) : n ^ 2 ≤ n ! := by

  induction h₀
  <;> simp_all [factorial]
  <;> nlinarith