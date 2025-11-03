import Mathlib

variable {G : Type*} [Group G]

-- The main example statement: if a group G has no non-trivial proper subgroups, then G is cyclic.
theorem problem_847 (h : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) : IsCyclic G := sorry
