import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_51 (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : a + b = 35) (h₂ : a = 2 / 5 * b) :
    b - a = 15 := by

  exact Eq.symm (by linarith [show (2 : ℝ) / 5 = 2 * (1 / 5) by norm_num, h₂, h₁])