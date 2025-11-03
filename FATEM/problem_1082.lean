import Mathlib

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (r : ℕ)

theorem problem_1082 {σ : Equiv.Perm α} (h1 : σ.IsCycle) (h2 : σ.support.card = r) : Equiv.Perm.sign σ = 1 ↔ Odd (r) := sorry
