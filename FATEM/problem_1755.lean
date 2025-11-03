import Mathlib


theorem problem_1755 {G : Type*} [Group G] {A B : Subgroup G} : (∃ C : Subgroup G , C.carrier = (A.carrier ∪ B.carrier)) ↔ A ≤ B ∨ B ≤ A := sorry
