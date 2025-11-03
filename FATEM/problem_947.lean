import Mathlib

-- We prove that in a group, every element has exactly one inverse.
theorem problem_947 {G : Type*} [Group G] {g : G} : ∃! (h : G), g * h = 1 ∧ h * g = 1 := sorry