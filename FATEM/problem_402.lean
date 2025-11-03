import Mathlib

theorem problem_402 {G : Type*} [Group G] [Fintype G] (σ : MulAut G) (h : ∀ g, σ g = g ↔ g = 1) (ids : σ ∘ σ = id) : CommGroup G := sorry
