import Mathlib

theorem problem_2060 {G : Type*} [Group G] (a b : G) (ha : Commute a ⁅a, b⁆) (hb : Commute b ⁅a, b⁆) : ∀ m n : ℕ, ⁅a ^ m, b ^ n⁆ = ⁅a, b⁆ ^ (m * n) := sorry
