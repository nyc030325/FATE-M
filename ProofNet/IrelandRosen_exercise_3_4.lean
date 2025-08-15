import Mathlib

open Real
open scoped BigOperators
noncomputable section

theorem IrelandRosen_exercise_3_4 : ¬ ∃ x y : ℤ, 3*x^2 + 2 = y^2 := by

  rintro ⟨a, b, hb⟩
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd b <;> obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := Int.even_or_odd a
  repeat' obtain ⟨n, rfl⟩ | ⟨n, rfl⟩ := Int.even_or_odd l <;> obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd k <;>
  ring_nf! at hb ⊢ <;>
  ring_nf! <;>
  omega
