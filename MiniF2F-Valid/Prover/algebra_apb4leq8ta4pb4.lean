import Mathlib
open BigOperators Real Nat Topology

theorem algebra_apb4leq8ta4pb4 (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by

  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 2 * b),
  sq_nonneg (2 * a - b), sq_nonneg (a + b)]