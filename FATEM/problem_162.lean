import Mathlib

variable {G G' : Type*} [Group G] [Group G'] (a : G)

theorem problem_162 (h : ∀ g : G, ∃ n, g = a ^ n) (f1 f2 : G →* G') (heq : f1 a = f2 a) : ∀ g : G, f1 g = f2 g := sorry
