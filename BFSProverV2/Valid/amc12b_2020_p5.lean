import Mathlib
open BigOperators Real Nat Topology

theorem amc12b_2020_p5 (a b : ℕ) (h₀ : (5 : ℚ) / 8 * b = 2 / 3 * a + 7)
  (h₁ : (b : ℚ) - 5 / 8 * b = a - 2 / 3 * a + 7) : a = 42 := by

  field_simp [mul_comm] at * <;> norm_num at h₀ h₁<;> ring_nf at h₀ h₁ <;> norm_cast at *
  <;> omega