import Mathlib

theorem problem_196 {G H: Type*} [Fintype H] [Fintype G] [Group G] [Group H] (h : (Fintype.card H).gcd (Fintype.card G) = 1) (f : G →* H) : ∀ p : G , f p = 1 := sorry
