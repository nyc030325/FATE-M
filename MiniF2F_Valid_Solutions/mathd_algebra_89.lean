import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_89 (b : ℝ) (h₀ : b ≠ 0) :
  (7 * b ^ 3) ^ 2 * (4 * b ^ 2) ^ (-(3 : ℤ)) = 49 / 64 := by

  norm_cast <;> field_simp <;> ring_nf <;> simp [*, mul_assoc]