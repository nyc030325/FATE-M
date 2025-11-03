import Mathlib

theorem problem_1569 {G : Type*} [Group G] {p : ℕ} [Fact (Nat.Prime p)] [Finite (Sylow p G)] (P : Sylow p G) :
P.normalizer.normalizer = P.normalizer := sorry
