import Mathlib

--Let $G$ be a group, and $A$ is a subgroup of $G$.
variable {G : Type*} [Group G] (A : Subgroup G)

--Show that $Z(G) \leq N_{G}(A)$.
theorem problem_2880 : (Subgroup.center G) ≤ (Subgroup.normalizer A) := sorry
