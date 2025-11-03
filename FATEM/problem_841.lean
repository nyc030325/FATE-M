import Mathlib

variable {G : Type*} [Group G] [Fintype G] [hc : IsCyclic G]

/-We show that if $G$ is a cyclic group and $|G| \geq 3$, then $G$ has at least 2 generators.-/
theorem problem_841 (h : Fintype.card G ≥ 3) : ∃ g₁ g₂ : G, g₁ ≠ g₂ ∧ Subgroup.zpowers g₁ = ⊤ ∧ Subgroup.zpowers g₂ = ⊤ := sorry
