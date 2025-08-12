import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2015_p10 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : x = 26 := by

  classical
  have hc : y ≤ 26 := by nlinarith
  have hn : y > 0 := h₀
  interval_cases y <;> omega