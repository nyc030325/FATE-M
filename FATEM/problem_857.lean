import Mathlib

variable (p : ℕ) [Fact p.Prime]

theorem problem_857 {G : Type} [Group G] [Fintype G] (H : Subgroup G) (hGp : Fintype.card G = p) : H = ⊥ ∨ H = ⊤ := sorry
