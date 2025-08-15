import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_1_1_15 {G : Type*} [Group G] (as : List G) :
  as.prod⁻¹ = (as.reverse.map (λ x => x⁻¹)).prod := by

  induction as with
| nil => simp [List.map]
| cons a as ih => simp [List.prod_cons, List.map_cons, ih, mul_inv_rev, List.prod_reverse]
