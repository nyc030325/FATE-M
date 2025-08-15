import Mathlib

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
noncomputable section

theorem Herstein_exercise_3_2_21 {α : Type*} [Fintype α] {σ τ: Equiv.Perm α}
  (h1 : ∀ a : α, σ a = a ↔ τ a ≠ a) (h2 : τ ∘ σ = id) :
  σ = 1 ∧ τ = 1 := by

  suffices τ = (1 : Equiv.Perm α) by aesop
  ext x
  obtain hx | hx : σ x = x ∨ σ x ≠ x := by tauto
  · simpa [hx] using congr_fun h2 x
  have hx' := h1 x
  tauto
