import Mathlib

--10. Let $H$ be a subgroup of order 2 in $G$. Show that $N_{G}(H)=C_{G}(H)$. Deduce that if $N_{G}(H)=G$ then $H \leq Z(G)$.
theorem problem_2888 {G : Type*} [Group G](H : Subgroup G)[Fintype H](h : Fintype.card H = 2): Subgroup.normalizer H = Subgroup.centralizer H := sorry
