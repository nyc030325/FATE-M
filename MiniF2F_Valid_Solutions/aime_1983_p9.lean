import Mathlib
open BigOperators Real Nat Topology

theorem aime_1983_p9 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) :
  12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by

  have length := mul_pos (sin_pos_of_pos_of_lt_pi h₀.1 h₀.2) h₀.1
  rw [le_div_iff] <;> nlinarith [sq_nonneg (x * sin x - 2 / 3), sin_sq_add_cos_sq x, h₀.1, h₀.2]