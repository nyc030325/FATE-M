import Mathlib


theorem problem_7485 {G : Type} [Group G] [Fintype G] [Fintype (Sylow p G)]
{p q : ℕ} [Fact p.Prime] [Fact q.Prime] (pp : Nat.Prime p) ( pq : Nat.Prime q)
(h₁ : Fintype.card G = p ^ 2 * q) (h₂ : q < p) (P : Sylow p G): P.Normal := sorry
