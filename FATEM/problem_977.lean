import Mathlib

theorem problem_977 {G : Type*} [Group G] [l: IsCyclic G] [Fintype G] (hG_card : Fintype.card G > 2) : ∃ a b : G, a ≠ b ∧ orderOf a = Fintype.card G ∧ orderOf b = Fintype.card G := sorry