import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2016_p3 (f : ℝ → ℝ → ℝ)
  (h₀ : ∀ x, ∀ (y) (_ : y ≠ 0), f x y = x - y * Int.floor (x / y)) :
  f (3 / 8) (-(2 / 5)) = -(1 / 40) := by

  rw [h₀, sub_eq_add_neg] <;> field_simp
    <;> norm_cast <;> ring_nf