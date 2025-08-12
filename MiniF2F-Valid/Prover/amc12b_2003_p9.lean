import Mathlib
open BigOperators Real Nat Topology

theorem amc12b_2003_p9 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = a * x + b) (h₁ : f 6 - f 2 = 12) :
    f 12 - f 2 = 30 := by

  rcases lt_or_le 0 a with h | h <;> linarith [h₀ 2, h₀ 6, h₀ 12, h] <;> simp_all [sub_eq_iff_eq_add] <;> linarith