import Mathlib

variable {G : Type*} [Group G] [Finite G] (A B : Set G) [ha : Nonempty A] [hb : Nonempty B]

theorem problem_2067 (h : A.ncard + B.ncard > (⊤ : Set G).ncard) : (⊤ : Set G) = {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b} := sorry