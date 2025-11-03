import Mathlib


theorem problem_1500 (G : Type*) [Group G] (h : ∀ N : Subgroup G, N.Normal) : ∀ a b : G, ∃ j : ℤ, b * a = a ^ j * b := sorry