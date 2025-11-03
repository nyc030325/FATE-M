import Mathlib

open scoped Pointwise

open MulOpposite

theorem problem_901 {G : Type*} [Group G] (H: Subgroup G) (prop: ∀ (h : H), ∀ (g : G), g * h * g⁻¹ ∈ H) : ∀ (g : G),  g • (H : Set G) = op g • (H : Set G) := sorry
