import Mathlib

theorem problem_3313 {R : Type*} [Ring R] : (∀ x : R, ∀ k : ℕ, x ≠ 0 → x ^ k ≠ 0) ↔ (∀ x : R, x ^ 2 = 0 → x = 0) := sorry