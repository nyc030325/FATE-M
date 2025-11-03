import Mathlib



theorem problem_1094 {G : Type*} [Group G] (a : G) (x : G) (k : ℕ) [Fact p.Prime] (h₀ : k ≥ 1) (h :orderOf a = p * k) (hp: x ^ p = a ):
 orderOf x = (p ^ 2) * k := sorry