import Mathlib

open Classical

variable {G : Type} [Group G] [Fintype G]

theorem problem_7438 [Group G] [Fintype G] (p : ℕ) (H K : Subgroup G)  [Fact p.Prime]
  (hH : Fintype.card H = p) (hK : Fintype.card K = p) (h : H ≠ K): H ⊓ K = (⊥: Subgroup G) := sorry
