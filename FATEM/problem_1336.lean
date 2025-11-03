import Mathlib


variable {S : Type*} [Mul S]

theorem problem_1336 (h₁: ∀ (a b : S), a * b = a ) (h₂: ∀ (a b : S),a * b = b * a) : Cardinal.mk S ≤ 1 := sorry