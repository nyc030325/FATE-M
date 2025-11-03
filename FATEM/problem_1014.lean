import Mathlib

theorem problem_1014 {G : Type*} [Group G] [Fintype G] (p : ℕ) (hp : Nat.Prime p) (h : Fintype.card G = p ^ 2) : ∀ H : Subgroup G, H < ⊤ → IsCyclic H := sorry
