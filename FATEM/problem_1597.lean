import Mathlib


variable {R : Type*} [Ring R] (e : R)

-- Assume e is idempotent
theorem problem_1597 (h : e * e = e) : ∀ x : R, (x * e - e * x * e) ^ 2 = 0 := sorry
