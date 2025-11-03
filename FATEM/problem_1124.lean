import Mathlib

theorem problem_1124 {G H : Type*} [Group G] [Group H] (f : G →* H) [Fintype G] [Fintype H] (h : (Fintype.card G).Coprime (Fintype.card H)) : ∀ x : G, f x = 1 := sorry
