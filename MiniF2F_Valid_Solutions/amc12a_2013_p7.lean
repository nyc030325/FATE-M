import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2013_p7 (s : ℕ → ℝ) (h₀ : ∀ n, s (n + 2) = s (n + 1) + s n) (h₁ : s 9 = 110)
    (h₂ : s 7 = 42) : s 4 = 10 := by

  linarith [h₀ 6, h₀ 2,h₀ 0,h₀ 1, h₀ 3, h₀ 4, h₀ 5,
    h₀ 7, h₀ 8, h₀ 5]