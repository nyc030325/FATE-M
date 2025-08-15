import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_1_1_2a : ∃ a b : ℤ, a - b ≠ b - a := by

  use -1, 0
  <;> simp
