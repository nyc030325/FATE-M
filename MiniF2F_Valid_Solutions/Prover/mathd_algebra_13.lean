import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_13 (a b : ℝ)
  (h₀ : ∀ x, x - 3 ≠ 0 ∧ x - 5 ≠ 0 → 4 * x / (x ^ 2 - 8 * x + 15) = a / (x - 3) + b / (x - 5)) :
  a = -6 ∧ b = 10 := by

  refine' ⟨_, _⟩ <;> have h₁ := h₀ 4 <;> have h₂ := h₀ 6 <;> ring_nf at * <;>
      norm_num at * <;>
   linarith [h₁, h₂]