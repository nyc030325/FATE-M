import Mathlib

--Prove that if a group has 4 elements, then it is either cyclic or $x^2=1\forall x\in G$.And $G$ must be abelian.
theorem problem_1110 {G : Type*} [Group G] [Fintype G] (h : Fintype.card G = 4) : CommGroup G := sorry
