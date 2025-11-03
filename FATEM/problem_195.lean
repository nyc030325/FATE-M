import Mathlib

theorem problem_195 {G G' : Type*} [Group G] [Group G'] (φ : G →* G') : (∃ φ₁ : G' → G, Function.LeftInverse φ₁ φ ∧ Function.RightInverse φ₁ φ) ↔ (Function.Injective φ ∧ Function.Surjective φ) := sorry
