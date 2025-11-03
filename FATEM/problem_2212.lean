import Mathlib

/-
Let $N$ be a normal subgroup of $G$ such that $N \cap [G, G] = \{1\}$. We need to prove that $N \leq Z(G)$.
-/
variable {G : Type*}[Group G](N : Subgroup G)[hN : N.Normal]
theorem problem_2212 (h : N ⊓ (commutator G) = ⊥) : N ≤ Subgroup.center G := sorry