import Mathlib


--对幺半群G中元素a b，b = a⁻¹ ↔ (a * b * a = a ∧ a * b * b * a = 1)
theorem problem_2250 (G : Type*) [Monoid G] (a b : G) : (b * a = 1 ∧ a * b = 1) ↔ (a * b * a = a ∧ a * b ^ 2 * a = 1) := sorry
