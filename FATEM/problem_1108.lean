import Mathlib

open Classical
theorem problem_1108 {G : Type u} [Group G] [Fintype G] (H : Subgroup G) (K : Subgroup G) (h : Nat.Coprime (Fintype.card H) (Fintype.card K)) : H ⊓ K = ⊥ := sorry
