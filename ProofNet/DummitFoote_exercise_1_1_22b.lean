import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_1_1_22b {G: Type*} [Group G] (a b : G) :
  orderOf (a * b) = orderOf (b * a) := by

  have : b * (a * b) * b⁻¹ = b * a := Eq.symm (eq_mul_inv_of_mul_eq (mul_assoc b a b))
  rw [←this]
  refine orderOf_eq_orderOf_iff.mpr ?_
  simp
