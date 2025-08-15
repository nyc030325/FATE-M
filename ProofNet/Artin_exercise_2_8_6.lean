import Mathlib

open Function Fintype Subgroup Ideal Polynomial Submodule Zsqrtd
open scoped BigOperators
noncomputable section

theorem Artin_exercise_2_8_6 {G H : Type*} [Group G] [Group H] :
  Nonempty (center (G × H) ≃* (center G) × (center H)) := by

  refine ⟨?_⟩
  have eq_1 : center (G × H) = (Subgroup.center G).prod (Subgroup.center H)
  ext ⟨x, y⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_center_iff, Prod.forall, Prod.mk_mul_mk, Prod.mk.injEq]
  constructor
  intro h
  constructor
  intro g
  exact (h g 1).1
  intro g
  exact (h 1 g).2
  intro ⟨eq_1, eq_2⟩ a b
  constructor
  exact eq_1 a
  exact eq_2 b
  rw [eq_1]
  apply Subgroup.prodEquiv
