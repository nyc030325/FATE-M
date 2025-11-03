import Mathlib


variable (G₁ G₂ : Type*) [Group G₁] [Group G₂] (H : Subgroup (G₁ × G₂)) (H_Normal : H.Normal) (h₁ : H ⊓ (Subgroup.prod ⊤ ⊥) = ⊥) (h₂ : H ⊓ (Subgroup.prod ⊥ ⊤) = ⊥)

theorem problem_2179 : H ≤ Subgroup.center (G₁ × G₂) := sorry
