import Mathlib

open Classical

/-If $|G|=p^{3}$ and $|Z(G)| \geq p^{2}$, prove that $G$ is abelian.-/
theorem problem_1557 {G : Type*} {p : ℕ} [Group G] [Fintype G] (pp : p.Prime) (p3 : Fintype.card G = p ^ 3) (p2 : Fintype.card (Subgroup.center G) ≥ p ^ 2) : CommGroup G := sorry
