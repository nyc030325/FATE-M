import Mathlib


--Prove that a finite p-group G is simple if and only if ∣G∣ = p.
theorem problem_4659  {G : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact (Nat.Prime p)](h : IsPGroup p G) : IsSimpleGroup G ↔ Fintype.card G = p := sorry