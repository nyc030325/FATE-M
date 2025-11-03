import Mathlib

theorem problem_980 {G : Type*} [Group G] [Fintype G] (h : ∀ x : G, x ≠ 1 → Subgroup.zpowers x = ⊤) : (Fintype.card G).Prime ∨  Fintype.card G = 1 := sorry