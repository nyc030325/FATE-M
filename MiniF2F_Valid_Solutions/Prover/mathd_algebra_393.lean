import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_393 (σ : Equiv ℝ ℝ) (h₀ : ∀ x, σ.1 x = 4 * x ^ 3 + 1) : σ.2 33 = 2 := by

  suffices h₁ : σ (2 : ℝ) = 33 by
     rw [← h₁]
     apply σ.left_inv
  convert h₀ 2 using 3 <;> rw [← sub_eq_zero] <;> norm_cast at *