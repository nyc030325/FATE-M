import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_1_3_8 : Infinite (Equiv.Perm ℕ) := by

  inhabit ℕ
  exact Infinite.of_injective (fun n : ℕ => Equiv.swap (0:ℕ) n) (fun a b h => by  simpa using Equiv.ext_iff.1 h 0)
