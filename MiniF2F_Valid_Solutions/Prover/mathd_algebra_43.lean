import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_43 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = a * x + b) (h₁ : f 7 = 4)
  (h₂ : f 6 = 3) : f 3 = 0 := by

  try rw [h₀] at * <;> ring_nf <;> linarith