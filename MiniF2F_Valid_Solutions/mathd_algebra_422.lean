import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_422 (x : ℝ) (σ : Equiv ℝ ℝ) (h₀ : ∀ x, σ.1 x = 5 * x - 12)
  (h₁ : σ.1 (x + 1) = σ.2 x) : x = 47 / 24 := by

  erw [h₀] at h₁
  have id := h₀ (σ.invFun x)
  erw [σ.right_inv] at id <;> nlinarith