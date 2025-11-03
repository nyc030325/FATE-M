import Mathlib

/-
Prove that every subgroup of a solvable group is solvable.
-/
theorem problem_6123 {G : Type*} [Group G] [IsSolvable G] (H : Subgroup G) : IsSolvable H := sorry