import Mathlib


variable {R : Type*} [CommRing R] [IsDomain R]

theorem problem_262 (r₁ r₂ : R) : Ideal.span {r₁} = Ideal.span {r₂} ↔ ∃ u : R, IsUnit u ∧ r₁ = u * r₂ := sorry