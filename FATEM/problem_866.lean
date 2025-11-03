import Mathlib

theorem problem_866 (n : ℕ) (σ : Equiv.Perm (Fin n)) (odd : Equiv.Perm.sign σ = -1) : ∀ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = -1 → ∃ (π : Equiv.Perm (Fin n)), π ∈ alternatingGroup (Fin n) ∧ τ = σ * π := sorry
