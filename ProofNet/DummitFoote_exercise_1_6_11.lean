import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_1_6_11 {A B : Type*} [Group A] [Group B] :
  Nonempty (A × B ≃* B × A) := by

  refine Nonempty.intro ?_
  exact
  { toFun := fun x => ⟨x.2, x.1⟩
    invFun := fun x => ⟨x.2, x.1⟩
    left_inv := fun x => rfl
    right_inv := fun x => rfl
    map_mul' := fun _ _ => by simp }
