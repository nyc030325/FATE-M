import Mathlib
open BigOperators Real Nat Topology

theorem induction_sum_1oktkp1 (n : ℕ) :
  (∑ k in Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2))) = n / (n + 1) := by

  induction n <;> simp_all [Finset.range_succ] <;> try (field_simp; ring)