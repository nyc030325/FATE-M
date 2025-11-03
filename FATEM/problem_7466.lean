import Mathlib

--一，证明：任意p-群G的阶为p的幂次
theorem problem_7466 {p : ℕ} {G : Type*} [h₁ : Group G] [Fact (Nat.Prime p)] [h₂ : Fintype G] (h : IsPGroup p G) : ∃ n : ℕ, Fintype.card G = p ^ n := sorry
