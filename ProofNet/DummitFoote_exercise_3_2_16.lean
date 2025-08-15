import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_3_2_16 (p : ℕ) (hp : Nat.Prime p) (a : ℕ) :
  Nat.Coprime a p → a ^ p ≡ a [ZMOD p] := by

  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  simp [← ZMod.intCast_eq_intCast_iff]
