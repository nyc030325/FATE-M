import Mathlib

theorem problem_40 {G : Type*} [Fintype G] [Group G] (n : ℕ) : Fintype.card (Π _ : Fin n, G) = (Fintype.card G) ^ n := sorry
