import Mathlib

theorem problem_380 {G : Type*} [Group G] (A A₁ A₂ A₃: Subgroup G) (h₁ : A₁= Subgroup.centralizer A)
 (h₂ : A₂ = Subgroup.centralizer A₁) (h₃ : A₃ = Subgroup.centralizer A₂) : A₁ = A₃ := sorry
