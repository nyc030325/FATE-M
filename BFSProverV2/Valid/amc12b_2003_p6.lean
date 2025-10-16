import Mathlib
open BigOperators Real Nat Topology

theorem amc12b_2003_p6 (a r : ℝ) (u : ℕ → ℝ) (h₀ : ∀ k, u k = a * r ^ k) (h₁ : u 1 = 2)
  (h₂ : u 3 = 6) : u 0 = 2 / Real.sqrt 3 ∨ u 0 = -(2 / Real.sqrt 3) := by

  field_simp [h₀, ← mul_self_eq_mul_self_iff] at *
  simp_all [mul_assoc, mul_comm, mul_left_comm]
  nlinarith[sq_nonneg (a * r),
  sq_nonneg (a * r ^ 2)]