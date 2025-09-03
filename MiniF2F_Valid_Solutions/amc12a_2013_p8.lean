import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2013_p8 (x y : ℝ) (h₀ : x ≠ 0) (h₁ : y ≠ 0) (h₂ : x ≠ y)
  (h₃ : x + 2 / x = y + 2 / y) : x * y = 2 := by

  apply mul_right_cancel₀ (sub_ne_zero_of_ne (h₂)) <;> field_simp at h₁ h₂ h₃ <;> nlinarith [h₁, h₂, h₃]
    <;> ring