import Mathlib

open Classical

/-Prove that a group of order $p^{2}, p$ a prime, has a normal subgroup of order $p$.-/
theorem problem_1516 {G : Type*} {p : ℕ} [Group G] [Fintype G] (pp : p.Prime) (ord : Fintype.card G = p ^ 2) : ∃ P : Subgroup G, (P.Normal) ∧ (Fintype.card P = p) := sorry
