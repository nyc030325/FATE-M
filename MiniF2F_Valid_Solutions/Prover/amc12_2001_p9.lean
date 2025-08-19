import Mathlib
open BigOperators Real Nat Topology

theorem amc12_2001_p9 (f : ℝ → ℝ) (h₀ : ∀ x > 0, ∀ y > 0, f (x * y) = f x / y) (h₁ : f 500 = 3) :
    f 600 = 5 / 2 := by

  have hg := h₀ (500 : ℝ) (by norm_num) (600 / 500 : ℝ) (by norm_num)
  field_simp [eq_comm] at hg   <;> norm_num [h₁, hg]   <;> linarith