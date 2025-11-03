import Mathlib

theorem problem_197 (G H : Type) [Group G] [Group H] (f : G →* H) :
    (∀ x y : H, x ∈ f.range ∧ y ∈ f.range -> x * y = y * x)
  ↔ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ f.ker := sorry
