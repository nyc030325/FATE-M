import Mathlib

theorem problem_1552 (G : Type*) [Group G] (A : Subgroup G) [A.Normal] (b : G) (hb : (orderOf b).Prime) (h4 : b ∉ A) : A ⊓ (Subgroup.zpowers b) = ⊥ := sorry
