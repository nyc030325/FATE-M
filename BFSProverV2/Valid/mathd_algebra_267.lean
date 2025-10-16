import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_267 (x : ℝ) (h₀ : x ≠ 1) (h₁ : x ≠ -2)
  (h₂ : (x + 1) / (x - 1) = (x - 2) / (x + 2)) : x = 0 := by

  by_cases hp : x - 1 = 0 <;> by_cases hq : x + 2 = 0 <;> field_simp [hp, hq]  at h₂ <;> linarith