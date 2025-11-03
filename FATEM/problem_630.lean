import Mathlib

theorem problem_630 (G H : Type*) [Group G] [Group H] (c : G) (d : H) (m n : ℕ) (k1 : m > 0) (k2 : n > 0) (k5 : m.Coprime n) :
  orderOf (c, d) < (orderOf c) * (orderOf d) := sorry
