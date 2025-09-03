import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_73 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) :
  x = p + q - r := by

  apply mul_right_cancel₀ (sub_ne_zero_of_ne ‹_›) <;>
    linear_combination h₀