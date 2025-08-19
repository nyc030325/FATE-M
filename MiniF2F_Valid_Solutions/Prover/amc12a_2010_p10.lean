import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2010_p10 (p q : ℝ) (a : ℕ → ℝ) (h₀ : ∀ n, a (n + 2) - a (n + 1) = a (n + 1) - a n)
  (h₁ : a 1 = p) (h₂ : a 2 = 9) (h₃ : a 3 = 3 * p - q) (h₄ : a 4 = 3 * p + q) : a 2010 = 8041 := by

  have help (n : ℕ) : a n = p + (n - 1) * (9 - p)
  induction' n using Nat.twoStepInduction with n IH
  any_goals simp_all [sub_eq_iff_eq_add] <;> linarith