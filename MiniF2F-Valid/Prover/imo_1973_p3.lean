import Mathlib
open BigOperators Real Nat Topology

theorem imo_1973_p3 (a b : ℝ) (h₀ : ∃ x, x ^ 4 + a * x ^ 3 + b * x ^ 2 + a * x + 1 = 0) :
  4 / 5 ≤ a ^ 2 + b ^ 2 := by

  obtain ⟨x, hinj⟩ := h₀
  nlinarith [sq_nonneg (a + 4/5 * x), sq_nonneg (b + 2/5 * x),
    sq_nonneg (a - 4/5 * x), sq_nonneg (b - 2/5 * x), sq_nonneg (x - 1), sq_nonneg (x + 1)]