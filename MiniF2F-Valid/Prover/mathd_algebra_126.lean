import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_126 (x y : ℝ) (h₀ : 2 * 3 = x - 9) (h₁ : 2 * -5 = y + 1) : x = 15 ∧ y = -11 := by

  exact ⟨ by linarith [Eq.symm h₀],  by linarith [Eq.symm h₁] ⟩