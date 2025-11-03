import Mathlib

theorem problem_1129{G : Type u} [Fintype G] [Group G] (hg : Odd (Fintype.card G)) : ∀ (x : G), ∃! (y : G), y ^ 2 = x := sorry